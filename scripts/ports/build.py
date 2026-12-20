"""Prepare pinned production oracles without installing any system packages."""

import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / ".lake/build"
OUT = BUILD / "ports"
SRC = ROOT / "scripts/ports"
TARGET = "x86_64-unknown-linux-gnu"
DEB = "https://deb.debian.org/debian/pool/main/g/"
CRATES = "https://static.crates.io/crates/"

ARCHIVES = {
    "cxx.deb": (DEB + "gcc-14/libstdc++-14-dev_14.2.0-19_amd64.deb",
                "4b962fac5f1af0bd8b1b3f97e0f47b9d8e9a79e88802143f00ebfbd78ad87a7b"),
    "libc.deb": (DEB + "glibc/libc6-dev_2.41-12+deb13u5_amd64.deb",
                 "858f4d477cc39324f3c6582cdebcf38928fb385bb17b40518c77a7dccd296428"),
    "core.crate": (CRATES + "rand_core/rand_core-0.9.3.crate",
                   "99d9a13982dcf210057a8a78572b2217b667c3beacbf3a0d8b454f6f82837d38"),
    "rand.crate": (CRATES + "rand/rand-0.9.2.crate",
                   "6db2770f06117d490610c7488547d543617b21bfa07796d7a12f6f1bd53850d1"),
}


def run(*args, **kwargs):
    subprocess.run(args, cwd=OUT, check=True, **kwargs)


def prepare(fetch):
    tar = shutil.which("bsdtar")
    if not tar:
        raise SystemExit("Install bsdtar to unpack Debian headers.")
    (OUT / "sysroot").mkdir(exist_ok=True)
    for name, (url, digest) in ARCHIVES.items():
        path = OUT / name
        if not path.exists():
            if not fetch:
                raise SystemExit(f"Missing {path}. Run this script with --fetch first.")
            run("curl", "--fail", "--location", "--retry", "2", "-o", name, url)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{name} does not match the pinned archive")
        if name.endswith(".deb"):
            payload = subprocess.check_output([tar, "-xOf", path, "data.tar.xz"])
            run(tar, "-xf", "-", "-C", "sysroot", "./usr/include", input=payload)
        else:
            run(tar, "-xf", name)


def build(epochs, subsets):
    # Build exactly the two crates needed for the alloc-only sampler.
    rust = ["rustc", "--edition=2021", "-O"]
    run(*rust, "--crate-name", "rand_core", "--crate-type=rlib",
        "rand_core-0.9.3/src/lib.rs", "-o", "librand_core.rlib")
    run(*rust, "--crate-name", "rand", "--crate-type=rlib", "--cfg", 'feature="alloc"',
        "--extern", "rand_core=librand_core.rlib", "rand-0.9.2/src/lib.rs", "-o", "librand.rlib")
    run(*rust, "--extern", "rand=librand.rlib", "-L", "dependency=.", SRC / "weighted.rs",
        "-o", "weighted")
    cc = ["-target", TARGET, "-O3", "-Wall", "-Werror", "-ffreestanding", "-fno-stack-protector"]
    run("clang++", *cc, "-std=c++17", "-nostdinc++", "-fno-exceptions", "-fno-rtti",
        "--sysroot=" + str(OUT / "sysroot"), "-isystem", "sysroot/usr/include/c++/14",
        "-isystem", "sysroot/usr/include/x86_64-linux-gnu/c++/14",
        "-c", SRC / "gcc.cpp", "-o", "gcc.o")
    run("clang", *cc, "-std=c11", "-I", BUILD, "-c", ROOT / "clients/epoch.c", "-o", "epoch.o")
    run("clang", "-target", TARGET, "-DKUNO_TUNED", "-c", BUILD / "kuno-compiled-x64.S", "-o", "generated.o")
    linker = shutil.which("ld.lld")
    if linker:
        ld = [linker]
    else:
        sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
        host = subprocess.check_output(["rustc", "-vV"], text=True).split("host: ")[1].split()[0]
        ld = [sysroot / "lib/rustlib" / host / "bin/rust-lld", "-flavor", "gnu"]
    run(*ld, "-static", "--image-base=0x200000", "-e", "epoch_init", "epoch.o", "gcc.o",
        "generated.o", "-o", "clients.elf")
    if epochs:
        obj = BUILD / "epochs/selected.o"
        if not obj.exists():
            raise SystemExit("Run python3 bench/performance/epochs.py --check before --epochs.")
        run("clang", *cc, "-std=c11", "-I", BUILD, "-DKUNO_EPOCH_COMPARE", "-c",
            ROOT / "clients/epoch.c", "-o", "comparison.o")
        run(*ld, "-static", "--image-base=0x200000", "-e", "epoch_init", "comparison.o",
            obj, "-o", "epochs.elf")
    if subsets:
        obj = BUILD / "subsets/selected.o"
        if not obj.exists():
            raise SystemExit("Run python3 bench/performance/subsets.py --check before --subsets.")
        run(*ld, "-static", "--image-base=0x200000", "-e", "kuno_gen_floyd",
            obj, "-o", "subsets.elf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download missing pinned archives")
    parser.add_argument("--epochs", action="store_true", help="link the scheduled epoch benchmark")
    parser.add_argument("--subsets", action="store_true", help="link the scheduled subset benchmark")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    prepare(args.fetch)
    build(args.epochs, args.subsets)
    print(f"Built libstdc++, rand, and Kuno client checks in {OUT}")
