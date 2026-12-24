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

    # The language and per-tape compiler must work without any case study.
    limits = {
        "Kuno.Core": ("Kuno.Core",),
        "Kuno.Lang": ("Kuno.Core", "Kuno.Lang"),
        "Kuno.Sampling.Syntax": ("Kuno.Lang.Syntax",),
        "Kuno.Sampling.Notation": ("Kuno.Sampling.Syntax",),
        "Kuno.Sampling.Semantics": ("Kuno.Sampling.Syntax", "Kuno.Lang.Distributions"),
        "Kuno.Sampling.Refinement": ("Kuno.Sampling.Semantics",),
        "Kuno.Sampling.Context": ("Kuno.Sampling.Refinement",),
        "Kuno.Sampling.Loops": ("Kuno.Sampling.Context",),
        "Kuno.Sampling.Rules": ("Kuno.Rewrite", "Kuno.Samplers.Recycling"),
        "Kuno.Sampling.Cost": ("Kuno.Sampling.Loops", "Kuno.Core.Retry"),
        "Kuno.Sampling.Cache": ("Kuno.Sampling.Fusion",),
        "Kuno.Sampling.Fusion": ("Kuno.Sampling.Rules", "Kuno.Sampling.Cost"),
        "Kuno.Sampling.Transforms": ("Kuno.Sampling.Fusion",),
        "Kuno.Sampling.Schedule": ("Kuno.Sampling.Cache", "Kuno.Sampling.Transforms",
                                   "Kuno.Sampling.Lowering"),
        "Kuno.Sampling.Compilation": ("Kuno.Sampling.Schedule", "Kuno.Schedule"),
        "Kuno.Sampling.Digits": ("Kuno.Sampling.Examples",),
        "Kuno.Sampling.Lowering": ("Kuno.Sampling.Cost", "Kuno.Samplers.Programs", "Kuno.Rewrite"),
        "Kuno.Compiler": ("Kuno.Lang", "Kuno.Compiler"),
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
    excluded = {
        "Kuno.Core.Calculus": ("Kuno.Core.Probability", "Kuno.Core.Retry"),
        "Kuno.Lang.Distributions": backend,
        "Kuno.Sampling.Notation": (*backend, "Kuno.Core", "Kuno.Lang.Execution"),
        "Kuno.Sampling.Semantics": (*backend, "Kuno.Samplers", "Kuno.Sampling.Notation"),
        "Kuno.Sampling.Refinement": (*backend, "Kuno.Samplers", "Kuno.Sampling.Notation",
                                     "Kuno.Completeness"),
        "Kuno.Sampling.Context": (*backend, "Kuno.Samplers", "Kuno.Sampling.Notation"),
        "Kuno.Sampling.Loops": (*backend, "Kuno.Samplers", "Kuno.Sampling.Notation",
                                "Kuno.Completeness"),
        "Kuno.Sampling.Cost": (*backend, "Kuno.Samplers", "Kuno.Sampling.Notation",
                               "Kuno.Completeness"),
        "Kuno.Sampling.Cache": (*backend, "Kuno.Sampling.Examples", "Kuno.Sampling.Lowering",
                                "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Sampling.Fusion": (*backend, "Kuno.Sampling.Notation", "Kuno.Sampling.Lowering",
                                "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Sampling.Lowering": (*backend, "Kuno.Sampling.Notation", "Kuno.Applications"),
        "Kuno.Sampling.Transforms": (*backend, "Kuno.Sampling.Notation", "Kuno.Sampling.Lowering",
                                     "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Sampling.Schedule": (*backend, "Kuno.Sampling.Examples", "Kuno.Sampling.Notation",
                                   "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Sampling.Compilation": ("Kuno.Sampling.Notation", "Kuno.Sampling.Examples",
                                      "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Sampling.Examples": (*backend, "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Sampling.Digits": (*backend, "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Rewrite": (*backend, "Kuno.Logic", "Kuno.Completeness"),
        "Kuno.Logic": (*backend, "Kuno.Completeness"),
        "Kuno.Completeness": backend,
        "Kuno.Compiler": ("Kuno.Core", "Kuno.Samplers", "Kuno.Logic"),
        # Rewrite rules use the arithmetic of bounded draws. The concrete
        # program catalog, applications and completeness proof are independent.
        "Kuno.Schedule": ("Kuno.Samplers.Programs", "Kuno.Applications", "Kuno.Completeness"),
        "Kuno.Samplers": ("Kuno.Applications", "Kuno.Completeness"),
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
