"""Common x86-64 ELF replay and call-boundary checks for Kuno test vectors."""

import struct

from elftools.elf.elffile import ELFFile
from unicorn import Uc, UC_ARCH_X86, UC_MODE_64, UC_PROT_EXEC, UC_PROT_READ, UC_PROT_WRITE
from unicorn import x86_const as x86

TEXT, RETURN = 0x200000, 0x300000
FRAME, TAPE, BUFFER, SP = 0x2000, 0x4000, 0x6000, 0x18008
SAVED = (x86.UC_X86_REG_RBX, x86.UC_X86_REG_RBP, x86.UC_X86_REG_R12,
         x86.UC_X86_REG_R13, x86.UC_X86_REG_R14, x86.UC_X86_REG_R15)


def with_constants(elf, code, relocs):
    """Place Clang's aligned SIMD literals after .text, resolving just local
    R_X86_64_PC32 references. Keep rejecting calls and external symbols."""
    if elf["e_machine"] != "EM_X86_64" or elf["e_type"] != "ET_REL":
        raise ValueError("expected an x86-64 relocatable object")
    image = bytearray(code)
    offsets = {}
    symbols = elf.get_section(relocs["sh_link"])
    for rel in relocs.iter_relocations():
        sym = symbols.get_symbol(rel["r_info_sym"])
        index = sym["st_shndx"]
        if rel["r_info_type"] != 2 or not isinstance(index, int):
            raise ValueError("unsupported text relocation")
        section = elf.get_section(index)
        if not section.name.startswith(".rodata.cst") or section["sh_flags"] & 5:
            raise ValueError("expected a read-only constant")
        if index not in offsets:
            align = max(1, section["sh_addralign"])
            image.extend(bytes(-(TEXT + len(image)) % align))
            offsets[index] = len(image)
            image.extend(section.data())
        pos = rel["r_offset"]
        if pos + 4 > len(code) or sym["st_value"] >= section["sh_size"]:
            raise ValueError("relocation outside its section")
        # S + A - P. All three are relative to the same load address.
        struct.pack_into("<i", image, pos, offsets[index] + sym["st_value"] + rel["r_addend"] - pos)
    return bytes(image)


def read_object(obj, prefix):
    with obj.open("rb") as stream:
        elf = ELFFile(stream)
        relocs = elf.get_section_by_name(".rela.text")
        if elf.get_section_by_name(".rel.text") or (relocs and prefix != "c_"):
            raise ValueError("unresolved text relocations")
        code = elf.get_section_by_name(".text").data()
        if relocs:
            code = with_constants(elf, code, relocs)
        symbols = {s.name: TEXT + s["st_value"] for s in
                   elf.get_section_by_name(".symtab").iter_symbols() if s.name.startswith(prefix)}
    return code, symbols


def pack(buf, address, words):
    struct.pack_into(f"<{len(words)}Q", buf, address, *words)


def run(cpu, address, case, *, c_stack=False):
    mem = bytearray(b"\xa5" * 0x19000)
    pack(mem, FRAME, case["frame"])
    pack(mem, TAPE, case["tape"])
    pack(mem, SP, [RETURN])
    for i, xs in enumerate(case["buffers"]):
        pack(mem, BUFFER + 4096 * i, xs)
    cpu.mem_write(0x1000, bytes(mem[0x1000:]))
    cpu.reg_write(x86.UC_X86_REG_R10, 0xD1FF3E)
    cpu.reg_write(x86.UC_X86_REG_R11, 0xBADAB1E)
    cpu.reg_write(x86.UC_X86_REG_RSP, SP)
    cpu.reg_write(x86.UC_X86_REG_RDI, FRAME)
    cpu.reg_write(x86.UC_X86_REG_RSI, TAPE)
    cpu.reg_write(x86.UC_X86_REG_RDX, len(case["tape"]))
    for reg in SAVED:
        cpu.reg_write(reg, 0xBAD00000 + reg)
    cpu.emu_start(address, RETURN, count=20000)
    for reg, want in [(x86.UC_X86_REG_RIP, RETURN), (x86.UC_X86_REG_RSP, SP + 8),
                      (x86.UC_X86_REG_RAX, case["status"]), (x86.UC_X86_REG_RDX, case["cursor"]),
                      *((r, 0xBAD00000 + r) for r in SAVED)]:
        got = cpu.reg_read(reg)
        if got != want:
            raise ValueError(f"register {reg} returned {got}, expected {want}")
    if cpu.reg_read(x86.UC_X86_REG_EFLAGS) & 0x400:
        raise ValueError("direction flag set on return")
    actual = cpu.mem_read(0x1000, len(mem) - 0x1000)
    # Private slots and spills are unconstrained at the call boundary.
    end = FRAME + 8 * case["slots"]
    mem[FRAME:end] = actual[FRAME-0x1000:end-0x1000]
    for i in range(case["pos"] + 1, len(case["frame"]), 2):
        a = FRAME + 8 * i
        mem[a:a+8] = actual[a-0x1000:a+8-0x1000]
    for i, v in enumerate(case["fields"]):
        pack(mem, FRAME + 8 * (case["pos"] + 2 * i), [v])
    for i, xs in enumerate(case["after"]):
        pack(mem, BUFFER + 4096 * i, xs)
    # Clang's leaf functions push saved registers and use the SysV red zone.
    # Preserve the return address check and the original strict Kuno check.
    if c_stack:
        mem[SP-128:SP] = actual[SP-128-0x1000:SP-0x1000]
    if mem[0x1000:] != actual:
        raise ValueError("incorrect fields, buffers or caller memory")


def machine(code):
    cpu = Uc(UC_ARCH_X86, UC_MODE_64)
    cpu.mem_map(TEXT, (len(code) + 4095) & ~4095, UC_PROT_READ | UC_PROT_EXEC)
    cpu.mem_write(TEXT, code)
    cpu.mem_map(0x1000, 0x18000, UC_PROT_READ | UC_PROT_WRITE)
    return cpu
