#!/usr/bin/env python3
"""Check that the public imports cover the source tree and keep the proof layers separate."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^(?:(?:public|meta) )?import (.*)$", re.MULTILINE)


def check_structure():
    files = [ROOT / "Kuno.lean", *(ROOT / "Kuno").rglob("*.lean")]
    graph = {}
    errors = []
    for path in files:
        module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        graph[module] = [name for line in IMPORT.findall(path.read_text())
                         for name in line.split("--", 1)[0].split()]

    # A standalone word program needs no probability theory. Lowering and
    # scheduling may use the same certificates without importing each other.
    limits = {
        "Kuno.Core": ("Kuno.Core",),
        "Kuno.Word": ("Kuno.Core", "Kuno.Word"),
        "Kuno.Compiler": ("Kuno.Word.Execution", "Kuno.Word.Syntax", "Kuno.Compiler"),
        "Kuno.Sampling.Syntax": ("Kuno.Word.Syntax",),
        "Kuno.Sampling.Notation": ("Kuno.Sampling.Syntax",),
        "Kuno.Sampling.Semantics": ("Kuno.Sampling.Syntax", "Kuno.Word.Distributions"),
        "Kuno.Sampling.Logic.Refinement": ("Kuno.Sampling.Semantics",),
        "Kuno.Sampling.Logic.Context": ("Kuno.Sampling.Logic.Refinement",),
        "Kuno.Sampling.Logic.Loops": ("Kuno.Sampling.Logic.Context",),
        "Kuno.Sampling.Logic.Cost": ("Kuno.Sampling.Logic.Loops", "Kuno.Core.Retry"),
        "Kuno.Sampling.Rules.Draws": ("Kuno.Word.Contracts", "Kuno.Word.Recycling"),
        "Kuno.Sampling.Rules.Fusion": ("Kuno.Sampling.Logic.Cost", "Kuno.Sampling.Rules.Draws"),
        "Kuno.Sampling.Rules.Caching": ("Kuno.Sampling.Rules.Fusion",),
        "Kuno.Sampling.Rules.Rewrites": ("Kuno.Sampling.Logic.Context", "Kuno.Sampling.Rules.Draws"),
        "Kuno.Sampling.Lowering": ("Kuno.Sampling.Logic.Cost", "Kuno.Word.Contracts"),
        "Kuno.Scheduling.Sampler": ("Kuno.Sampling.Rules",),
        "Kuno.Scheduling.Recipe": ("Kuno.Sampling.Lowering", "Kuno.Scheduling.Sampler",
                                   "Kuno.Scheduling.Word"),
        "Kuno.Applications": ("Kuno.Samplers",),
    }

    def belongs(name, layers):
        return any(name == root or name.startswith(root + ".") for root in layers)

    for module, dependencies in graph.items():
        for dep in dependencies:
            if dep.startswith(("ProofStudy", "CompilerTests")):
                errors.append(f"{module} imports test code from {dep}")
            if dep.partition(".")[0] != "Kuno":
                continue
            if dep not in graph:
                errors.append(f"{module} imports missing source {dep}")
            for layer, allowed in limits.items():
                if belongs(module, (layer,)) and not belongs(dep, allowed):
                    errors.append(f"{module} imports a higher layer via {dep}")

    def reachable(root):
        seen = set()
        todo = [root]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            todo.extend(graph.get(name, []))
        return seen

    for module in sorted(graph.keys() - reachable("Kuno")):
        errors.append(f"{module} omitted from the root build and axiom checks")
    # Check transitive imports too. These interfaces serve independent clients.
    backend = ("Kuno.Compiler", "Kuno.X64", "Kraken")
    studies = ("Kuno.Samplers", "Kuno.Examples", "Kuno.Applications")
    complete = "Kuno.Word.Completeness"
    source = (*backend, *studies, complete, "Kuno.Sampling.Notation")
    excluded = {
        "Kuno.Core.Calculus": ("Kuno.Core.Probability", "Kuno.Core.Retry"),
        "Kuno.Word.Distributions": backend,
        "Kuno.Word.Contracts": (*backend, "Kuno.Word.Logic", complete),
        "Kuno.Word.Logic": (*backend, complete),
        complete: backend,
        "Kuno.Sampling.Notation": (*backend, "Kuno.Core", "Kuno.Word.Execution"),
        "Kuno.Sampling.Semantics": source,
        "Kuno.Sampling.Logic.Cost": source,
        "Kuno.Sampling.Lowering": (*source, "Kuno.Scheduling"),
        "Kuno.Sampling.Rules.Rewrites": (*source, "Kuno.Sampling.Rules.Fusion"),
        "Kuno.Scheduling.Sampler": (*source, "Kuno.Sampling.Lowering"),
        "Kuno.Scheduling.Word": (*studies, complete),
        "Kuno.Scheduling.Recipe": (*studies, "Kuno.Sampling.Notation", complete),
        "Kuno.Sampling": (*studies, complete),
        "Kuno.Examples.Draws": (*backend, "Kuno.Samplers", "Kuno.Applications", complete),
        "Kuno.Examples.DependentPairs": (*backend, "Kuno.Applications", complete),
        "Kuno.Examples.Loops": (*backend, "Kuno.Applications", complete),
        "Kuno.Compiler.Correctness": ("Kuno.Core", *studies, "Kuno.Word.Logic"),
        "Kuno.Samplers": ("Kuno.Applications", "Kuno.Examples", complete),
        "Kuno.Samplers.Programs": (*backend, "Kuno.Core"),
        "Kuno.X64.Kernels": ("Kuno.Compiler", "Kuno.Core"),
    }
    for root, forbidden in excluded.items():
        if root not in graph:
            errors.append(f"missing entry point {root}")
        for name in sorted(reachable(root)):
            if belongs(name, forbidden):
                errors.append(f"{root} loads {name}")
    if not errors:
        print(f"structure gate: {len(graph)} Kuno modules reachable, layers checked")
    return errors


if __name__ == "__main__":
    failures = check_structure()
    for message in failures:
        print(message, file=sys.stderr)
    sys.exit(bool(failures))
