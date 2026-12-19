#!/usr/bin/env python3
"""Example scheduling policies. Their only interface to Kuno is a JSON trace."""

import argparse
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
GATE = ["lake", "env", "lean", "--run", "scripts/CompilerGate.lean"]


def query(flag, arg):
    result = subprocess.run([*GATE, flag, arg], cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise ValueError((result.stderr + result.stdout).strip())
    return json.loads(result.stdout)


def inspect(entry):
    """Enumerate source paths, query indices, data dependencies and exits."""
    return query("--inspect", entry)


def compile_recipes(path):
    """Only Lean-generated programs reach the assembler."""
    return query("--schedules", Path(path).resolve())


def search(entry):
    """Reuse the same policy with any kernel containing an upper-bound search."""
    find = [["find", "bs", "search"]]
    for pair in [("lo", "hi"), ("mid", "lo"), ("mid", "hi"), ("mid", "pivot")]:
        steps = find + [["promote", "bs", role] for role in pair]
        yield dict(entry=entry, name="_".join(pair), steps=steps)
    bounds = find + [["promote", "bs", "lo"], ["promote", "bs", "hi"]]
    for action in ["peel", "unroll"]:
        yield dict(entry=entry, name=action, steps=bounds + [[action, "bs"]])
    # Make the residual loop use a different branch policy from the peeled copy.
    yield dict(entry=entry, name="residual", steps=bounds + [
        ["peel", "bs"], ["lower", "bs", "direct"]])


def shuffle(entry, paired_loop):
    steps = [["find", "pairs", "loop", str(paired_loop)], ["promote", "pairs", "guard"]]
    for slot in (1, 2, 3, 4, 6):
        yield dict(entry=entry, name=f"index_{slot}", steps=steps + [["pin", str(slot)]])
    yield dict(entry=entry, name="unroll", steps=steps + [["unroll", "pairs"]])


def examples():
    # The second outer loop in mul_shuffle follows a scalar loop with a nested retry.
    for entry in ("weighted", "spec_cdf", "spec_reuse"):
        yield from search(entry)
    yield from shuffle("gcc_shuffle", 0)
    yield from shuffle("mul_shuffle", 2)
    for entry in ("gcc_bound", "cached_bound", "gcc_pair", "mul_pair", "inverse"):
        yield dict(entry=entry, name="retry", steps=[
            ["find", "retry", "loop"], ["promote", "retry", "guard"], ["pin", "0"]])
    yield dict(entry="speculative", name="scan", steps=[
        ["find", "scan", "loop"], ["promote", "scan", "guard"], ["pin", "2"]])


def adaptive(trees):
    """Use Lean's data flow and structural matches to propose lowering combinations."""
    for entry, rows in trees.items():
        def recipe(name, steps):
            return dict(entry=entry, name="p97_" + name, steps=steps)

        loops = [r for r in rows if "loop" in r["find"]]
        global_pins = rows[0]["allocation"]
        # A fixed allocation captures reuse across short loops. Test regional
        # borrowing separately when at least one loop has a different ranking.
        common = [["guarded"], ["defaults", "compact", "compact"]]
        yield recipe("global", common + [["allocate"]])
        if any(r["allocation"] != global_pins for r in loops):
            yield recipe("regional", common + [["allocate"], ["allocate-loops"]])
        scan = next((r for r in loops if r["loads"] and "guard" in r["roles"]
                     and "search" not in r["find"]), None)
        if scan:
            key = str(scan["find"]["loop"])
            yield recipe("guard", [["find", "scan", "loop", key],
                                   ["promote", "scan", "guard"], ["allocate"], ["guarded"]])
            if scan["stores"]:
                # Pin the loop counter and an actual load index. Both can be
                # reused by the stores even when the two addresses alias.
                guard = scan["roles"]["guard"]
                indices = {i for row in rows if "load" in row["find"] for i in row["reads"]}
                for i in sorted(indices - {guard}):
                    yield recipe(f"swap_{i}", [["pin", str(guard)], ["pin", str(i)], ["guarded"]])
        for r in loops:
            if "search" not in r["find"]:
                continue
            index = str(r["find"]["search"])
            find = [["find", "bs", "search", index]]
            body = next(row for row in rows if row["path"] == r["path"] + "a")
            fuse = [["find", "body", "seq", str(body["find"]["seq"])], ["group", "body"]]
            for a, b in [("lo", "hi"), ("mid", "pivot"), ("mid", "lo")]:
                pins = [["promote", "bs", a], ["promote", "bs", b]]
                steps = find + pins + [["lower", "bs", "compact"]]
                if r["roles"]["lo"] in (r["roles"][a], r["roles"][b]):
                    yield recipe(f"compact_{index}_{a}_{b}", steps)
                yield recipe(f"select_{index}_{a}_{b}", steps + [["select"]])
                yield recipe(f"fuse_{index}_{a}_{b}", steps + fuse + [["select"]])
            yield recipe(f"borrow_{index}", find + [["allocate"], ["allocate", "bs"],
                                                     ["lower", "bs", "compact"], ["select"]])


def write_back(trees, policies):
    """Compare scalar residency with reserving one or two registers for a buffer."""
    for r in policies:
        name = r["name"].removeprefix("p97_")
        if name.startswith(("select_", "compact_", "borrow_")):
            continue
        entry = r["entry"]
        steps = r["steps"] + [["write-back"], ["propagate"]]
        yield dict(entry=entry, name="p98_" + name, steps=steps)
        # With two scalar pins, their frame cells can save R12 and R13.
        buffers = {b for row in trees[entry] if "loop" in row["find"] for b in row["loads"]}
        for buf in sorted(buffers):
            yield dict(entry=entry, name=f"p98_{name}_buf{buf}",
                       steps=steps + [["buffer", str(buf)]])

    for entry, rows in trees.items():
        def recipe(name, steps):
            return dict(entry=entry, name="p98_" + name, steps=steps)

        for loop in rows:
            if "loop" not in loop["find"] or not loop["loads"]:
                continue
            idx = loop["find"]["loop"]
            base = [["propagate"], ["defaults", "compact", "compact"]]
            if "search" in loop["find"]:
                body = next(r for r in rows if r["path"] == loop["path"] + "a")
                base += [["find", "body", "seq", str(body["find"]["seq"])],
                         ["group", "body"], ["select"]]
            guard = loop["roles"].get("guard")
            for buf in loop["loads"]:
                tag = f"loop{idx}_buf{buf}"
                steps = base + [["buffer", str(buf)]]
                yield recipe(tag, steps)
                for slot in sorted(set(loop["allocation"] + ([] if guard is None else [guard]))):
                    yield recipe(f"{tag}_s{slot}", steps + [["pin", str(slot)], ["write-back"]])


def operand_policies():
    """Vary only operand lowering on each archived 9.8 allocation."""
    earlier = ROOT / "bench/results/phase98-m4"
    choices = json.loads((earlier / "selection.json").read_text())
    recipes = {(r["entry"], "sched_" + r["name"]): r["steps"]
               for r in json.loads((earlier / "selected-schedules.json").read_text())}
    for entry, choice in choices.items():
        if choice == "fast":
            steps = []
        elif choice.startswith("slot"):
            steps = [["pin", choice.removeprefix("slot")]]
        else:
            steps = recipes[entry, choice]
        for suffix in ("+temps", "+fold", "+temps+fold"):
            lowered = [["defaults", "fast" + suffix, "fast" + suffix]]
            for step in steps:
                if step[0] == "lower":
                    lowered.append(["lower", step[1], step[2] + suffix])
                elif step[0] == "defaults":
                    lowered[0] = ["defaults", step[1] + suffix, step[2] + suffix]
                else:
                    lowered.append(step)
            yield dict(entry=entry, name="p910" + suffix.replace("+", "_"), steps=lowered)


def register_policies(trees, scratch):
    """Keep 9.10a's edits and compare wider global and regional allocations."""
    earlier = ROOT / "bench/results/phase910a-m4"
    choices = json.loads((earlier / "selection.json").read_text())
    recipes = {(r["entry"], "sched_" + r["name"]): r["steps"]
               for r in json.loads((earlier / "selected-schedules.json").read_text())}
    for entry, choice in choices.items():
        base = [] if choice == "fast" else recipes[entry, choice]
        variants = {}
        for width in (4, 6):
            variants[f"global{width}"] = [["registers", str(width)], *base, ["allocate"]]
        loops = [r for r in trees[entry] if "loop" in r["find"] and r["loads"]]
        if loops:
            variants["loops"] = variants["global6"] + [["allocate-loops"]]
            hot = [["registers", "6"], ["defaults", "compact+temps+fold", "compact+temps+fold"],
                   ["propagate"], ["allocate"], ["buffer", str(loops[-1]["loads"][0])]]
            variants["hot"] = hot
            if any("search" in r["find"] for r in loops):
                variants["select"] = hot + [["select"]]
            if any(r["stores"] for r in loops):
                # Keep the actual swap values live across the two stores.
                swaps = sorted({i for r in trees[entry] if "load" in r["find"] for i in r["writes"]})
                variants["swap"] = [hot[0], *[["pin", str(i)] for i in swaps[:2]], *hot[1:]]
        for name, steps in variants.items():
            yield dict(entry=entry, name="p910b_" + name, steps=steps)
        if scratch:
            for name, steps in {"previous": base, **variants}.items():
                yield dict(entry=entry, name="p910c_" + name, steps=steps, scratch=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect", metavar="ENTRY", help="inspect one entry instead of making recipes")
    parser.add_argument("--expanded", action="store_true", help="add dataflow-guided schedules")
    parser.add_argument("--phase98", action="store_true", help="include all earlier recipes and write-back policies")
    parser.add_argument("--phase910", action="store_true", help="include 9.8 plus paired operand policies")
    parser.add_argument("--phase910b", action="store_true", help="include allocations of up to six registers")
    parser.add_argument("--phase910c", action="store_true", help="also include private scratch-cell schedules")
    args = parser.parse_args()
    wide = args.phase910b or args.phase910c
    if args.inspect:
        result = inspect(args.inspect)
    else:
        result = list(examples())
        if args.expanded or args.phase98 or args.phase910 or wide:
            trees = inspect("all")
            previous = list(adaptive(trees))
            result.extend(previous)
            if args.phase98 or args.phase910 or wide:
                result.extend(write_back(trees, previous))
            if args.phase910 or wide:
                result.extend(operand_policies())
            if wide:
                result.extend(register_policies(trees, args.phase910c))
    print(json.dumps(result, indent=2))
