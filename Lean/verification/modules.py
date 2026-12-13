"""Inspect the project's six import closures. No Mathlib sources are read."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("ADCP", "Power", "General", "Mixed", "Supplement", "Covering")
RULES = {
    "ADCP": ("ADCP",),
    "Power": ("Power", "ADCP.Foundation", "ADCP.Binary", "ADCP.Packing"),
    "General": ("General", "ADCP.Foundation", "ADCP.Packing", "Power.Foundation"),
    "Mixed": ("Mixed", "ADCP.Foundation", "ADCP.Packing", "Power.Foundation",
              "General.Actions", "General.Geometry", "General.Counting", "General.Matching",
              "General.Probability", "General.Primary", "General.Backup", "General.Policy")
}
RULES["Supplement"] = ("Supplement",) + RULES["Mixed"]
RULES["Covering"] = ("Covering",) + RULES["Mixed"]


def analyze(root=ROOT):
    modules = {lib: root / (lib + ".lean") for lib in LIBS}
    modules.update({p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p
                    for lib in LIBS for p in (root / lib).rglob("*.lean")})
    imports = {}
    for mod, p in sorted(modules.items()):
        names = re.findall(r"^import +([\w.]+)", p.read_text(), re.M)
        imports[mod] = {n for n in names if n.split(".")[0] in LIBS}
        if not imports[mod] <= modules.keys():
            raise ValueError(f"Unknown import in {mod}: {imports[mod] - modules.keys()}")
    closures = {}

    def walk(mod, parents):
        if mod in parents:
            raise ValueError(f"Cycle at {mod}")
        if mod not in closures:
            deps = {mod}
            for child in sorted(imports[mod]):
                deps.update(walk(child, parents | {mod}))
            closures[mod] = deps
        return closures[mod]

    covered = set()
    for lib in LIBS:
        deps = walk(lib, set())
        covered.update(deps)
        bad = sorted(n for n in deps if not any(n == p or n.startswith(p + ".") for p in RULES[lib]))
        if bad:
            raise ValueError(f"Unexpected imports under {lib}: {bad}")
        print(f"{lib}: {len(deps)} modules including entry point")
    if covered != set(modules):
        raise ValueError(f"Unreachable modules: {sorted(set(modules)-covered)}")
    print(f"{len(covered)} library modules, {sum(map(len, imports.values()))} local imports.")
    return modules, imports, closures


if __name__ == "__main__":
    analyze()
