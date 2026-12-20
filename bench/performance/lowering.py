"""Extend verified schedules with loop, instruction and allocation variants."""

import json

from paths import RESULTS


def baseline(archive, recipes):
    choices = json.loads((RESULTS / archive / "selection.json").read_text())
    return choices, {(r["entry"], "sched_" + r["name"]): r["steps"] for r in recipes}


def loop_policies(trees):
    """Offer independent controls, then combine the passes on hot paths."""
    previous = RESULTS / "phase910bc-m4/selected-schedules.json"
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
    choices, known = baseline("phase911-m4", recipes)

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
    choices, known = baseline("phase912-m4", recipes)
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
    choices, known = baseline("phase913-m4", recipes)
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
