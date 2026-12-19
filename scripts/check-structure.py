#!/usr/bin/env python3
"""Check source imports, layer boundaries, and coverage by the root Lean module."""

from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parent.parent
PREFIX = "RelationalOutcomeLogic"
LIBRARIES = (PREFIX, "Kuno")
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+([^\n]+)", re.MULTILINE)


def check_structure() -> list[str]:
    sources = [path for lib in LIBRARIES
               for path in [ROOT / f"{lib}.lean", *(ROOT / lib).rglob("*.lean")]]
    modules = {".".join(p.relative_to(ROOT).with_suffix("").parts): p for p in sources}
    graph: dict[str, list[str]] = {}
    errors: list[str] = []

    for module, path in sorted(modules.items()):
        # Imports in this repository are single-line commands in the source header.
        imports = IMPORT.findall(path.read_text())
        dependencies = [name for line in imports for name in line.split("--", 1)[0].split()
                        if name.partition(".")[0] in LIBRARIES]
        graph[module] = dependencies
        root, _, rest = module.partition(".")
        layer = rest.partition(".")[0] or None
        if layer == "Bridges":
            errors.append(f"{module}: the Bridges layer was removed. Use the model or Subsumption.")
        for dependency in dependencies:
            if dependency not in modules:
                errors.append(f"{module}: imported source does not exist: {dependency}")
                continue
            dep_root, _, dep_rest = dependency.partition(".")
            if root == PREFIX and dep_root != PREFIX:
                errors.append(f"{module}: pRelOL depends on application {dependency}")
            if dep_root != PREFIX:
                continue
            target = dep_rest.partition(".")[0] or None
            if layer and layer != "Examples" and target in {None, "Examples"}:
                errors.append(f"{module}: library code imports example {dependency}")
            if layer == "Algebra" and target != "Algebra":
                errors.append(f"{module}: algebra depends on higher layer {dependency}")
            if layer == "Generic" and target not in {"Algebra", "Generic"}:
                errors.append(f"{module}: generic logic depends on concrete layer {dependency}")
            if layer in {"Set", "Prob"} and target not in {"Algebra", "Generic", layer}:
                errors.append(f"{module}: model layer depends on {dependency}")

    visited: set[str] = set()
    active: list[str] = []

    def visit(module: str) -> None:
        if module in active:
            cycle = active[active.index(module):] + [module]
            errors.append("import cycle: " + " -> ".join(cycle))
            return
        if module in visited or module not in graph:
            return
        visited.add(module)
        active.append(module)
        for dependency in graph[module]:
            visit(dependency)
        active.pop()

    # A library module reached only through a case study would be invisible
    # to users of the library-only import.
    visit(PREFIX + ".Logic")
    for module in sorted(modules.keys() - visited):
        if module.startswith(PREFIX + ".") and module.split(".")[1] != "Examples":
            errors.append(f"{module}: missing from {PREFIX}.Logic")
    visited.clear()
    for lib in LIBRARIES:
        visit(lib)
    missing = sorted(modules.keys() - visited)
    for module in missing:
        errors.append(f"{module}: not imported by the root; build and axiom gate would miss it")
    for module in missing:
        visit(module)

    if not errors:
        print(f"structure gate: {len(modules)} modules, all sources present and reachable; layers checked")
    return errors


if __name__ == "__main__":
    problems = check_structure()
    for problem in problems:
        print("FAIL: " + problem, file=sys.stderr)
    sys.exit(bool(problems))
