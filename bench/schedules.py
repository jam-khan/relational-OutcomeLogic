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


def loop_policies(trees):
    """Offer independent controls, then combine the passes on hot paths."""
    previous = ROOT / "bench/results/phase910bc-m4/selected-schedules.json"
    winners = {r["entry"]: r["steps"] for r in json.loads(previous.read_text())}
    for entry, rows in trees.items():
        loops = [r for r in rows if "loop" in r["find"] and r["loads"]]
        if not loops:
            continue
        loop = loops[-1]
        find = [["find", "hot", "loop", str(loop["find"]["loop"])]]
        buf = str(loop["loads"][0])
        base = winners[entry]
        stride = [[s[0], s[1] + "+stride", s[2] + "+stride"] if s[0] == "defaults" else s
                  for s in base]
        common = [["registers", "6"], ["ranges"], ["allocate"],
                  ["defaults", "compact+temps+fold+stride", "compact+temps+fold+stride"]]
        cached = [["buffer", buf]]
        late = [["delay", "hot"]]
        variants = {}
        if "search" in loop["find"]:
            # Use the same search tree with and without a register for the table.
            search = base + [["ranges"]]
            variants["ranges"] = search
            variants["ranges_ptr"] = search + cached
            variants["late_search"] = find + search + cached + late
            variants["branch"] = [s for s in search if s[0] != "select"] + cached
            variants["late_branch"] = find + variants["branch"] + late
            variants["search6"] = find + common + cached + [["select"]]
            variants["late6"] = variants["search6"] + late
        elif loop["stores"]:
            swaps = sorted({i for r in rows if "load" in r["find"] for i in r["writes"]})
            indices = sorted({i for r in rows if "load" in r["find"] for i in r["reads"]})
            pins = [["pin", str(i)] for i in (indices + swaps)[:6]]
            variants["stride"] = stride
            variants["swaps"] = common + pins + cached
            variants["late"] = find + variants["swaps"] + late
            if loop["unswitch"] or loop["hoist"]:
                motion = find + [["licm", "hot"]]
                variants["licm"] = motion + base
                variants["licm_stride"] = motion + stride
                variants["licm_swaps"] = motion + variants["swaps"]
                variants["late_nonempty"] = motion + [["nonempty", "hot"]] + variants["swaps"] + late
        elif len(loop["loads"]) == 2:
            peer = str(loop["loads"][1])
            pointers = [["buffers", buf, peer]]
            version = find + [["version", "hot", peer]]
            variants["two_ptr"] = [s for s in base if s[0] != "buffer"] + pointers
            variants["stride"] = stride
            variants["version"] = version + base + [["ranges"]]
            variants["scan"] = version + common + pointers
            variants["scan_one"] = version + common + cached
            variants["late"] = find + common + pointers + late
            variants["late_scan"] = variants["scan"] + late
            variants["late_one"] = variants["scan_one"] + late
            variants["late_nonempty"] = variants["scan"] + [["nonempty", "hot"]] + late
        for key, steps in variants.items():
            for scratch in (False, True):
                name = "p911_" + key + ("_scratch" if scratch else "")
                yield dict(entry=entry, name=name, steps=steps, scratch=scratch)


def lower(steps, suffix):
    result = []
    if not any(cmd[0] == "defaults" for cmd in steps):
        steps = [["defaults", "fast", "fast"], *steps]
    for cmd in steps:
        first = {"defaults": 1, "lower": 2}.get(cmd[0], len(cmd))
        result.append(cmd[:first] + [mode + suffix for mode in cmd[first:]])
    return result


def instruction_policies(trees, recipes):
    """Ablate individual instruction choices on the previous winners, then
    vary loop allocations to make the new instructions available."""
    earlier = ROOT / "bench/results/phase911-m4"
    choices = json.loads((earlier / "selection.json").read_text())
    known = {(r["entry"], "sched_" + r["name"]): r["steps"] for r in recipes}

    all_passes = "+dest+inplace+flow+reuse"
    for entry, choice in choices.items():
        if choice.startswith("slot"):
            base = [["pin", choice.removeprefix("slot")]]
        elif choice in ("fast", "direct"):
            base = [["defaults", choice, choice]]
        else:
            base = known[entry, choice]
        variants = {"dest": lower(base, "+dest"), "all": lower(base, all_passes)}
        loops = [r for r in trees[entry] if "loop" in r["find"] and r["loads"]]
        if not loops:
            mode = "fast+temps+fold" + all_passes
            variants["scalar"] = [["registers", "4"], ["allocate"], ["defaults", mode, mode]]
        elif "search" in loops[-1]["find"]:
            for width in ("4", "6"):
                wide = [["registers", width] if s[0] == "registers" else s for s in base]
                wide = lower(wide, all_passes)
                variants["search" + width] = wide
                variants["table" + width] = wide + [["buffer", str(loops[-1]["loads"][0])]]
        elif loops[-1]["stores"]:
            variants["inplace"] = lower(base, "+inplace")
            variants["flow"] = lower(base, "+flow")
            for key in ("swaps", "licm_swaps", "late"):
                if steps := known.get((entry, "sched_p911_" + key)):
                    variants[key] = lower(steps, all_passes)
        elif len(loops[-1]["loads"]) == 2:
            limit = [["limit", str(loops[-1]["loads"][0])]]
            for flag in ("inplace", "flow", "reuse"):
                variants[flag] = lower(base, "+" + flag)
            variants["limit"] = base + limit
            variants["cached"] = variants["all"] + limit
            variants["cached_moves"] = variants["dest"] + limit
            variants["early"] = [s for s in variants["cached"] if s[0] != "delay"]
        for key, steps in variants.items():
            for scratch in (False, True):
                name = "p912_" + key + ("_scratch" if scratch else "")
                yield dict(entry=entry, name=name, steps=steps, scratch=scratch)


def allocation_policies(trees, recipes):
    """Give each pass the same starting allocation. Also try budgets around
    the peak live count, since two-result instructions can need an extra cell."""
    earlier = ROOT / "bench/results/phase912-m4"
    choices = json.loads((earlier / "selection.json").read_text())
    known = {(r["entry"], "sched_" + r["name"]): r["steps"] for r in recipes}
    for entry, choice in choices.items():
        if choice in ("fast", "direct"):
            base = [["defaults", choice, choice]]
        elif choice.startswith("slot"):
            base = [["pin", choice.removeprefix("slot")]]
        else:
            base = known[entry, choice]
        both = lower(base, "+pressure+pipeline")
        for key, steps in [("pressure", lower(base, "+pressure")),
                           ("pipeline", lower(base, "+pipeline")), ("both", both)]:
            yield dict(entry=entry, name="p913_" + key, steps=steps)
        variants = {
            "base": base, "pressure": lower(base, "+pressure"),
            "pipeline": lower(base, "+pipeline"), "both": both,
            "coalesce": base + [["coalesce"]],
            "split": base + [["split"]],
            "trim": base + [["split"], ["trim"]],
            "global": both + [["coalesce"], ["trim"]],
            "all": both + [["split"], ["trim"]],
        }
        peak = max(row["liveCount"] for row in trees[entry])
        budget = [cmd for cmd in both if cmd[0] not in ("pin", "promote", "registers", "allocate")]
        pins = [cmd for cmd in base if cmd[0] in ("pin", "promote")][:2]
        for width in range(max(2, peak - 1), min(6, peak + 1) + 1):
            setup = [["registers", str(width)], ["allocate"]]
            mode = lower(budget, "+temps+fold+dest+inplace+stride+flow+reuse")
            mode = [["+".join(dict.fromkeys(arg.split("+"))) for arg in cmd] for cmd in mode]
            variants[f"live{width}"] = setup + mode + [["split"], ["trim"]]
            if trees[entry][0]["stores"]:
                variants[f"hot{width}"] = setup + pins + mode + [
                    ["coalesce"], ["trim"]]
        for key, steps in variants.items():
            yield dict(entry=entry, name="p913_" + key + "_scratch", steps=steps, scratch=True)


def sampler_policies(recipes):
    """Keep the 9.13 allocation fixed for each ablation. Separately revisit
    register budgets as fused reads and fewer checks change register pressure."""
    earlier = ROOT / "bench/results/phase913-m4"
    choices = json.loads((earlier / "selection.json").read_text())
    known = {(r["entry"], "sched_" + r["name"]): r["steps"] for r in recipes}
    for entry, choice in choices.items():
        base = [["defaults", "fast", "fast"]] if choice == "fast" else known[entry, choice]
        paired = base + [["paired"]]
        variants = {
            "base": base, "ranges": base + [["ranges"]],
            "samples": base + [["samples"]], "paired": paired,
            "safe": lower(paired, "+safe"), "draw": lower(base, "+draw"),
            "all": lower(paired, "+safe+draw"),
        }
        for key, steps in variants.items():
            yield dict(entry=entry, name="p914_" + key + "_scratch", steps=steps, scratch=True)
        for key in ("paired", "draw", "all"):
            full = [s for s in variants[key] if s[0] not in ("split", "coalesce", "trim")]
            yield dict(entry=entry, name="p914_" + key, steps=full)
        if entry.startswith("spec"):
            continue  # No tape reads in these entry points.
        for (kernel, name), steps in known.items():
            if kernel == entry and name.startswith(("sched_p913_live", "sched_p913_hot")):
                yield dict(entry=entry, name=name.replace("sched_p913_", "p914_"),
                           steps=lower(steps, "+safe+draw") + [["paired"]], scratch=True)


def transfer_policies(trees):
    """Same policy for every new entry. Vary only the register budget,
    exit contract and the existence of buffers as reported by Lean."""
    mode = "fast+temps+fold+stride+dest+inplace+flow+reuse+pressure+pipeline"
    for entry, rows in trees.items():
        buffers = sorted(set(rows[0]["loads"] + rows[0]["stores"]))
        cache = [["buffers", *map(str, buffers)]] if len(buffers) == 2 else (
            [["buffer", str(buffers[0])]] if buffers else [])
        for width in (0, 2, 4, 6):
            alloc = [["registers", str(width)], ["allocate"]] if width else []
            variants = [("", alloc + (cache if width else []))]
            if width and cache:
                variants.append(("_plain", alloc))
            for suffix, steps in variants:
                for scratch in (False, True):
                    setup = steps + ([["split"], ["trim"]] if scratch else [])
                    tag = f"r{width}{suffix}" + ("_scratch" if scratch else "")
                    for phase, option, extra in [("p913", "ranges", ""), ("p914", "paired", "+safe+draw")]:
                        script = setup + [[option], ["defaults", mode + extra, mode + extra]]
                        yield dict(entry=entry, name=phase + "_" + tag, steps=script, scratch=scratch)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect", metavar="ENTRY", help="inspect one entry instead of making recipes")
    parser.add_argument("--expanded", action="store_true", help="add dataflow-guided schedules")
    parser.add_argument("--phase98", action="store_true", help="include all earlier recipes and write-back policies")
    parser.add_argument("--phase910", action="store_true", help="include 9.8 plus paired operand policies")
    parser.add_argument("--phase910b", action="store_true", help="include allocations of up to six registers")
    parser.add_argument("--phase910c", action="store_true", help="also include private scratch-cell schedules")
    parser.add_argument("--phase911", action="store_true", help="include loop optimizations and controls")
    parser.add_argument("--phase912", action="store_true", help="include instruction selection and controls")
    parser.add_argument("--phase913", action="store_true", help="include live-range and scheduling policies")
    parser.add_argument("--phase914", action="store_true", help="include sampler ranges and fused draws")
    parser.add_argument("--transfer", action="store_true", help="paired policies on ten new workloads")
    args = parser.parse_args()
    allocate = args.phase913 or args.phase914
    select = args.phase912 or allocate
    loops = args.phase911 or select
    wide = args.phase910b or args.phase910c or loops
    if args.inspect:
        result = inspect(args.inspect)
    elif args.transfer:
        result = list(transfer_policies(inspect("transfer")))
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
                result.extend(register_policies(trees, args.phase910c or loops))
            if loops:
                result.extend(loop_policies(trees))
            if select:
                result.extend(instruction_policies(trees, result))
            if allocate:
                result.extend(allocation_policies(trees, result))
            if args.phase914:
                result.extend(sampler_policies(result))
    print(json.dumps(result, indent=2))
