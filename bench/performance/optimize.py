#!/usr/bin/env python3
"""Choose verified Kuno lowering plans offline, or rebuild a fixed selection."""

import argparse
import csv
import gzip
import io
import json
from pathlib import Path
import platform
from statistics import geometric_mean, median
import subprocess
import sys

from runner import arm64
import schedules
from run import CC, assemble, replay, text_sizes
from paths import BUILD, HERE, ROOT, digest

CATALOG = BUILD / "kuno-plans.jsonl"
# These describe the caller's inputs. A search never crosses entry boundaries.
CONTRACTS = {
    "gcc_bound": ("BOUND", "ORIGINAL"), "cached_bound": ("BOUND", "TUNED"),
    "gcc_pair": ("PAIR", "ORIGINAL"), "mul_pair": ("PAIR", "TUNED"),
    "gcc_shuffle": ("SHUFFLE", "ORIGINAL"), "mul_shuffle": ("SHUFFLE", "TUNED"),
    "weighted": ("WEIGHTED", "ORIGINAL"), "inverse": ("WEIGHTED", "TUNED"),
    "speculative": ("SPEC", "ORIGINAL"), "spec_cdf": ("SPEC", "TUNED"),
    "spec_reuse": ("SPEC", "REUSE"),
}


TRANSFER = {entry: (entry.upper(), "ORIGINAL") for entry in (
    "debias", "disk", "ruin", "dropout", "rounding", "reservoir", "urn", "walk", "bootstrap", "systematic")}
TRANSFER_CATALOG = BUILD / "kuno-transfer-plans.jsonl"


def read_catalog(recipes=None, transfer=False):
    catalog = TRANSFER_CATALOG if transfer else CATALOG
    contracts = TRANSFER if transfer else CONTRACTS
    if not catalog.is_file():
        raise ValueError("generate the catalog with lake env lean --run tests/CompilerGate.lean")
    plans = {}
    for line in catalog.read_text().splitlines():
        p = json.loads(line)
        key = p["entry"], p["id"]
        if key in plans or p["entry"] not in contracts:
            raise ValueError(f"unexpected catalog entry {key}")
        plans[key] = p
    if set(contracts) != {e for e, p in plans if p == "baseline"}:
        raise ValueError("incomplete plan catalog")
    if recipes:
        for record in schedules.compile_recipes(recipes):
            key = record["entry"], record["id"]
            if key in plans or key[0] not in contracts or not key[1].startswith("sched_"):
                raise ValueError(f"invalid scheduled variant {key}")
            plans[key] = record
    return plans


def names(entry, plan):
    return f"kuno_gen_{entry}__{plan}"


def functions(plans, selection=None):
    result = {}
    for (entry, plan), record in plans.items():
        if selection and selection.get(entry) != plan:
            continue
        orig = "kuno_gen_" + entry
        symbol = orig if selection else names(entry, plan)
        label, *body = record["assembly"].replace(orig, symbol).splitlines()
        if label != symbol + ":" or not body:
            raise ValueError(f"malformed entry {symbol}")
        result[symbol] = body
    # Keep exported symbol order independent of the order of candidate recipes.
    if selection:
        return {"kuno_gen_" + e: result["kuno_gen_" + e] for e in (*CONTRACTS, *TRANSFER) if e in selection}
    return result


def declarations(plans):
    lines, groups = [], []
    for entry, (kind, contract) in {**CONTRACTS, **TRANSFER}.items():
        variants = []
        for e, plan in plans:
            if e != entry:
                continue
            symbol = names(e, plan)
            lines.append(f"extern Call {symbol};")
            variants.append(f'  VARIANT("{plan}", {symbol}, {contract}, {e.upper()}),')
        if variants:
            # One independent C implementation per entry, never eligible for selection.
            variants.append(f'  VARIANT("clang", c_{entry}, {contract}, {entry.upper()}),')
            lines += [f"static const Variant v_{entry}[] = {{", *variants, "};"]
            groups.append(f'  {{"{entry}", {kind}, v_{entry}, {len(variants)}}},')
    return "\n".join([*lines, "static const Group groups[] = {", *groups, "};", ""])


def measure(out, plans, image, rounds, seed, scratch, transfer):
    (out / "candidates.h").write_text(declarations(plans))
    if platform.machine() in ("arm64", "aarch64"):
        target = "ARM64 translation (experimental)"
        native = out / "candidates-arm64.S"
        native.write_text(arm64.translate(image, "", promote=False))
    elif platform.machine() == "x86_64" and sys.platform == "linux":
        target = "x86-64 Linux"
        native = out / "candidates.o"
    else:
        raise ValueError("speed search requires ARM64 or x86-64 Linux")
    print(f"Timing {len(plans)} candidates on {target}", flush=True)
    kernels = out / "kernels.o"
    source = "references/transfer.c" if transfer else "references/kernels.c"
    subprocess.run([*CC, "-fPIC", "-c", HERE / source, "-o", kernels], check=True)
    if native.suffix == ".S":
        subprocess.run(["clang", "-c", native, "-o", native.with_suffix(".o")], check=True)
    objects = [native.with_suffix(".o"), kernels]
    groups = {}
    for symbol in image:
        orig = symbol.partition("__")[0]
        groups.setdefault(orig, [orig.replace("kuno_gen_", "c_")]).append(symbol)
    replay(groups, objects, out, BUILD / ("kuno-transfer.jsonl" if transfer else "kuno-compiled.jsonl"))
    flags = ["-DKUNO_SCRATCH"] if scratch else []
    if transfer:
        flags.append("-DKUNO_TRANSFER")
    subprocess.run([*CC, "-I", out, "-DKUNO_SEARCH", *flags, HERE / "runner/measure.c", *objects,
                    "-o", out / "compare"], check=True)
    data = subprocess.check_output([out / "compare", str(2 * rounds), str(seed)])
    (out / "rounds.csv.gz").write_bytes(gzip.compress(data, mtime=0))
    times = {}
    for r in csv.DictReader(io.StringIO(data.decode())):
        key = r["entry"], r["plan"], r["workload"], int(r["round"])
        times[key] = int(r["elapsed_ns"])
    return target, times


def score(times, entry, plan, workloads, rounds):
    def ratios(start):
        return {w: median(times[entry, "baseline", w, i] / times[entry, plan, w, i]
                          for i in range(start, start + rounds)) for w in workloads}

    train, test = ratios(0), ratios(rounds)
    vs_c = [median(times[entry, plan, w, i] / times[entry, "clang", w, i]
                   for i in range(rounds, 2 * rounds)) for w in workloads]
    return dict(train=geometric_mean(train.values()), held_out=geometric_mean(test.values()),
                time_over_c=geometric_mean(vs_c), workloads=test)


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def choose(choices):
    # Break ties within 2% of the best training ratio by code size.
    best = max(v.get("train", 1) for v in choices.values())
    close = [p for p, v in choices.items() if v.get("train", 1) >= 0.98 * best]
    return min(close, key=lambda p: (choices[p]["bytes"], p != "fast"))


GENERATIONS = tuple(pool.prefix for pool in schedules.POOLS[1:])
CONTROLS = {pool.name: pool.archive for pool in schedules.POOLS[:-1]}


def excluded(control):
    """Exclude all recipes introduced after the control pool."""
    if control == "fixed":
        return "sched_"
    return GENERATIONS[list(CONTROLS.values()).index(control):]


def instructions(assembly):
    """Ignore unreferenced labels when matching new fall-through variants."""
    lines = assembly.splitlines()
    refs = {line.split()[-1] + ":" for line in lines if line.startswith("j")}
    return tuple(line for line in lines if not line.endswith(":") or line in refs)


def search(args, catalog):
    out = args.output
    entries = args.only or list(TRANSFER if args.transfer else CONTRACTS)
    allowed = {"baseline", *args.plans} if args.plans else None
    plans = {(e, p): record for (e, p), record in catalog.items()
             if e in entries and (not allowed or p in allowed)}
    unknown = set(args.plans or []) - {p for _, p in plans}
    if unknown:
        raise ValueError(f"unavailable plans: {sorted(unknown)}")
    # Keep the original control pool intact. A new tactic that emits an
    # existing body should not get a second chance to win on timing noise.
    duplicates = {}
    exclude = excluded(args.control)
    if args.control != "fixed":
        bodies = {(e, r["assembly"]): p for (e, p), r in plans.items()
                  if not p.startswith(GENERATIONS)}
        for prefix in GENERATIONS:
            # Preserve the historical candidates exactly. The new flow pass
            # can change only labels, so also screen out those duplicates.
            drop_labels = prefix in ("sched_p912_", "sched_p913_", "sched_p914_")
            if prefix == "sched_p912_":
                bodies = {(e, instructions(code)): p for (e, code), p in bodies.items()}
            for (e, p), record in list(plans.items()):
                if not p.startswith(prefix):
                    continue
                body = instructions(record["assembly"]) if drop_labels else record["assembly"]
                old = bodies.setdefault((e, body), p)
                if old != p:
                    duplicates[names(e, p)] = old
                    del plans[e, p]
    image = functions(plans)
    assemble(image, out / "candidates.S")
    sizes = dict(text_sizes(out / "candidates.o"))
    if set(sizes) != set(image):
        raise ValueError("could not read candidate symbol sizes")
    target, times = None, {}
    if args.objective == "speed":
        target, times = measure(out, plans, image, args.rounds, args.seed, args.scratch, args.transfer)
    elif args.workloads:
        raise ValueError("--workloads needs --objective speed")
    unknown = set(args.workloads or []) - {w for _, _, w, _ in times}
    if unknown:
        raise ValueError(f"unknown workloads for these entries: {sorted(unknown)}")
    scores, selection, comparison = {}, {}, {}
    for entry in entries:
        workloads = sorted({w for e, _, w, _ in times if e == entry
                            and (not args.workloads or w in args.workloads)})
        if target and not workloads:
            raise ValueError(f"no matching workload for {entry}")
        choices = {}
        for e, plan in plans:
            if e != entry:
                continue
            row = {"bytes": sizes[names(e, plan)]}
            if target:
                row.update(score(times, e, plan, workloads, args.rounds))
            choices[plan] = row
        scores[entry] = choices
        pick = choose(choices)
        if args.schedules and target:
            # The control gets the same training rounds, objective and tie break.
            old = choose({p: v for p, v in choices.items() if not p.startswith(exclude)})
            paired = {w: median(times[entry, old, w, i] / times[entry, pick, w, i]
                                for i in range(args.rounds, 2 * args.rounds)) for w in workloads}
            comparison[entry] = dict(control=old, selected=pick, workloads=paired,
                                     speedup=geometric_mean(paired.values()))
        selection[entry] = pick
        row = choices[pick]
        timing = (f', {row["held_out"]:.3f}x speedup, {row["time_over_c"]:.2f}x C time'
                  if target else "")
        print(f'{entry:14} {pick:10} {choices["baseline"]["bytes"]:4} -> {row["bytes"]:4} B{timing}')
    sources = ([TRANSFER_CATALOG, BUILD / "kuno-transfer.h", BUILD / "kuno-transfer.jsonl",
                HERE / "references/transfer.c", HERE / "references/transfer.h", HERE / "runner/transfer_work.h"] if args.transfer else
               [CATALOG, BUILD / "kuno-ports.h", HERE / "references/kernels.c", HERE / "references/kernels.h"])
    sources.extend([ROOT / "Kuno/Samplers/Programs.lean", HERE / "runner/measure.c",
                    HERE / "runner/arm64.py", HERE / "run.py", Path(__file__)])
    if args.schedules:
        sources.extend([HERE / name for name in ("schedules.py", "policies/registers.py", "policies/lowering.py", "paths.py")])
        sources.append(args.schedules)
    if comparison:
        saved = geometric_mean(v["speedup"] for v in comparison.values())
        print(f"Paired speedup over {args.control}: {saved:.3f}x")
        save(out / "comparison.json", comparison)
    save(out / "scores.json", scores)
    save(out / "run.json", {
        "seed_start": args.seed if target else None,
        "control": args.control, "objective": args.objective, "timing": target, "rounds_per_split": args.rounds if target else 0,
        "workloads": args.workloads, "plans": args.plans, "platform": platform.platform(),
        "candidates": len(plans), "entry_points": entries, "duplicates": duplicates,
        "scratch": args.scratch, "transfer": args.transfer,
        "image_sha256": digest((out / "candidates.S")),
        "compiler": subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
        "sha256": {p.name: digest(p) for p in sources}})
    return selection


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="print the plan catalog as JSON")
    mode.add_argument("--apply", type=Path, help="rebuild a saved selection without timing")
    mode.add_argument("--objective", choices=["speed", "size"], help="default: speed")
    parser.add_argument("--schedules", type=Path, help="check agent recipes in Lean and add them to the search")
    parser.add_argument("--scratch", action="store_true",
                        help="allow private scalar cells on exit and refresh arguments before every call")
    # Preserve the control IDs in published reports and saved selections.
    parser.add_argument("--control", choices=["fixed", *CONTROLS.values()], default="fixed",
                        type=lambda value: CONTROLS.get(value, value),
                        metavar="{" + ",".join(["fixed", *CONTROLS]) + "}",
                        help="compare against fixed plans or an earlier schedule pool")
    parser.add_argument("--native-x64", action="store_true", help="require an x86-64 Linux timing host")
    parser.add_argument("--transfer", action="store_true", help="use the ten-entry transfer suite")
    parser.add_argument("--only", choices=(*CONTRACTS, *TRANSFER), nargs="+", help="limit exported entries")
    parser.add_argument("--plans", nargs="+", help="limit search plans, always including baseline")
    parser.add_argument("--workloads", nargs="+", help="score only these benchmark cases")
    parser.add_argument("--seed", type=int, default=80000, help="first input seed before mixing")
    parser.add_argument("--rounds", type=int, help="paired rounds per split (default: 16)")
    parser.add_argument("--output", type=Path, default=BUILD / "plans")
    args = parser.parse_args()
    if not 0 <= args.seed <= (1 << 64) - 2000:
        parser.error("--seed must leave room for 2000 unsigned 64-bit seeds")
    if args.native_x64 and (sys.platform != "linux" or platform.machine() != "x86_64"):
        parser.error("--native-x64 requires an x86-64 Linux host")
    if args.apply:
        if any([args.only, args.plans, args.workloads, args.rounds is not None]):
            parser.error("--apply takes all choices from its JSON file")
        selection = json.loads(args.apply.read_text())
        if not isinstance(selection, dict) or not selection:
            parser.error("expected a nonempty entry-to-plan JSON object")
        if not args.schedules and any(str(p).startswith("sched_") for p in selection.values()):
            args.schedules = args.apply.with_name("selected-schedules.json")
    if args.apply and set(selection).issubset(TRANSFER):
        args.transfer = True
    if args.only and not set(args.only).issubset(TRANSFER if args.transfer else CONTRACTS):
        parser.error("--only entries must belong to the selected suite")
    catalog = read_catalog(args.schedules, args.transfer)
    if not args.scratch and any(r.get("scratch") for (e, p), r in catalog.items()
                                if not args.apply or selection.get(e) == p):
        parser.error("this recipe uses private scalar cells on exit, pass --scratch to accept that contract")
    if args.list:
        print(json.dumps([{k: v for k, v in record.items() if k != "assembly"}
                          for (e, _), record in catalog.items() if not args.only or e in args.only]))
        return
    out = args.output.resolve()
    out.mkdir(exist_ok=True, parents=True)
    if args.apply:
        for entry, plan in selection.items():
            if not isinstance(plan, str) or (entry, plan) not in catalog:
                parser.error(f"unknown entry/plan {entry}/{plan}")
    else:
        args.objective = args.objective or "speed"
        args.rounds = 16 if args.rounds is None else args.rounds
        if not 1 <= args.rounds <= 1000:
            parser.error("--rounds must be between 1 and 1000")
        selection = search(args, catalog)
    if args.schedules:
        # Keep just the winning scripts. Replay always rechecks them in Lean.
        chosen = [dict(entry=e, name=p[len("sched_"):], steps=catalog[e, p]["steps"],
                       **({"scratch": True} if catalog[e, p].get("scratch") else {}))
                  for e, p in selection.items() if p.startswith("sched_")]
        if chosen:
            save(out / "selected-schedules.json", chosen)
    assemble(functions(catalog, selection), out / "selected.S")
    save(out / "selection.json", selection)
    print(f"Built {out / 'selected.o'} ({len(selection)} x86-64 entries)")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
