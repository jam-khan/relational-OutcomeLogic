"""Measurement-only translation of the emitter's integer subset. No proof for Arm."""

import re
import sys

REG = {"%rdi": "x0", "%rsi": "x1", "%rdx": "x2", "%rax": "x3", "%rcx": "x4",
       "%r8": "x5", "%r9": "x6", "%r10": "x7", "%r11": "x9",
       "%r12": "x19", "%r13": "x20", "%r14": "x21", "%r15": "x22",
       "%rbx": "x23", "%rbp": "x24"}
BRANCH = {"jb": "b.lo", "jae": "b.hs", "je": "b.eq", "jne": "b.ne", "jmp": "b"}


def operand(s, promoted):
    indexed = re.fullmatch(r"\((%\w+),(%\w+),8\)", s)
    if indexed:
        return f"[{REG[indexed[1]]},{REG[indexed[2]]},lsl #3]"
    if s.startswith("$"):
        return f"#{int(s[1:])}"
    frame = re.fullmatch(r"(\d*)\(%rdi\)", s)
    if frame:
        offset = int(frame[1] or 0)
        return promoted.get(offset, f"[x0,#{offset}]")
    return REG[s]


def instruction(line, previous, promoted):
    op, _, args = line.partition(" ")
    if op in BRANCH and (op == "jmp" or previous.startswith("cmpq ")):
        return BRANCH[op] + " " + args
    if op in ("cmovb", "cmovae"):
        src, dst = (REG[s] for s in args.split(", "))
        cond = "lo" if op == "cmovb" else "hs"
        return f"csel {dst},{src},{dst},{cond}"
    if line == "ret":
        return "mov x0,x3\nmov x1,x2\nret"
    if line == "incq %r9":
        return "add x6,x6,#1"
    if op == "mulq" and args in REG:
        # RDX is overwritten by the high half before the low half uses its input.
        src = REG[args]
        save = ""
        if src == "x2":
            save, src = "mov x8,x2\n", "x8"
        return save + f"umulh x2,x3,{src}\nmul x3,x3,{src}"
    if line == "divq %rcx" and previous == "movq $0, %rdx":
        # The emitter guards the denominator and zeroes the high dividend.
        return "udiv x8,x3,x4\nmsub x2,x8,x4,x3\nmov x3,x8"
    if op in ("movq", "cmpq", "subq", "addq", "andq", "shrq"):
        src, dst = (operand(s, promoted) for s in args.split(", "))
        if op == "movq":
            if src.startswith("["):
                return f"ldr {dst},{src}"
            if dst.startswith("["):
                return f"str {src},{dst}"
            return f"mov {dst},{src}"
        # A folded x86 frame operand still needs a load on Arm. x8 is
        # scratch within one translation, also used for the divq quotient.
        load = ""
        if src.startswith("["):
            load, src = f"ldr x8,{src}\n", "x8"
        if op == "cmpq":
            return load + f"cmp {dst},{src}"
        name = "lsr" if op == "shrq" else op[:-1]
        return load + f"{name} {dst},{dst},{src}"
    raise ValueError(f"unhandled instruction or flag dependency: {line}")


def translate(functions, header, promote=True):
    layout = dict(re.findall(r"#define (\w+) (\d+)", header))
    body = [".text"]
    for original, lines in functions.items():
        for cache in ([False, True] if promote else [False]):
            name = original.replace("kuno_gen_", "reg_") if cache else original
            symbol = "_" + name if sys.platform == "darwin" else name
            body.extend([f".globl {symbol}", symbol + ":"])
            promoted = {}
            if cache:
                # Allocate spare caller-saved registers to spills then
                # slots. Leave all output fields and array descriptors in place.
                base = original.upper()
                slots = int(layout[base + "_SIZES"])
                end = int(layout[base + "_WORDS"])
                output = int(layout[base + "_OUTPUT"])
                cells = list(range(output + 1, end, 2)) + list(range(slots))
                first = 10 if any("%r11" in line for line in lines) else 9
                for reg, i in zip(range(first, 18), cells):
                    promoted[8*i] = f"x{reg}"
                    if i < slots:
                        body.append(f"ldr x{reg},[x0,#{8*i}]")
            previous = ""
            for line in lines:
                line = line.replace(".L" + original, "L" + name)
                body.append(line if line.endswith(":") else instruction(line, previous, promoted))
                previous = line
    return "\n".join(body) + "\n"
