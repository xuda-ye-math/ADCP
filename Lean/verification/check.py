"""Check all theorems in the ACPD, Power, General, Mixed, Supplement and Covering libraries with the pinned Lean toolchain.
Run with Python 3.10+ and Lake. --clean uses a temporary build directory,
sharing only the dependencies in .lake/packages. It leaves existing builds intact.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

sys.dont_write_bytecode = True
from snapshot import dependencies, sources

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("ACPD", "Power", "General", "Mixed", "Supplement", "Covering")
AUDITS = {"Audit": 12, "PowerAudit": 13, "GeneralAudit": 11,
          "MixedAudit": 16, "ExtremalAudit": 16, "SurplusAudit": 9,
          "ConnectedAudit": 13, "SupplementAudit": 20, "ExamplesAudit": 25,
          "CoveringAudit": 16}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
P = argparse.ArgumentParser(description=__doc__)
P.add_argument("--clean", action="store_true", help="build the project in an empty workspace")
P.add_argument("--quick", action="store_true", help="skip the two kernel replay runs")
P.add_argument("--logs", type=Path, help="new directory for captured command output")
args = P.parse_args()
if args.logs:
    args.logs.mkdir(parents=True, exist_ok=False)
    original = sources(ROOT, LIBS)
    versions = dependencies(ROOT)
    (args.logs / "inputs.sha256").write_text(original, encoding="utf-8")
    (args.logs / "dependencies.log").write_text(versions, encoding="utf-8")


def run(project: Path, name: str, *command: str, threads=4, display=True) -> str:
    print("+", " ".join(command), flush=True)
    proc = subprocess.run(command, cwd=project, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,
                          env={**os.environ, "LEAN_NUM_THREADS": str(threads), "NO_COLOR": "1"})
    if display or proc.returncode:
        print(proc.stdout, end="", flush=True)
    if args.logs:
        (args.logs / (name + ".log")).write_text(proc.stdout, encoding="utf-8")
    proc.check_returncode()
    return proc.stdout


def check(project: Path) -> None:
    if args.logs and sources(project, LIBS) != original:
        raise SystemExit("The verification copy differs from the recorded source files")
    run(project, "lean", "lean", "--version")
    run(project, "lake", "lake", "--version")
    run(project, "modules", sys.executable, "verification/modules.py")
    expected = set(LIBS)
    for lib in LIBS:
        expected.update(str(p.relative_to(project).with_suffix("")).replace(os.sep, ".")
                        for p in (project / lib).rglob("*.lean"))
    output = run(project, "build", "lake", "--wfail", "--no-cache", "build")
    if args.clean:
        built = set(re.findall(r"Built ((?:" + "|".join(LIBS) + r")[.\w]*)\s", output))
        if built != expected:
            raise SystemExit(f"Build module mismatch: {sorted(built ^ expected)}")
    print(f"Project libraries: {len(expected)} modules", flush=True)
    statements = set()
    for name, count in AUDITS.items():
        audit = run(project, name, "lake", "env", "lean", "-DwarningAsError=true",
                    f"verification/{name}.lean")
        reports = re.findall(r"'(ACPD[.\w]*)' depends on axioms: \[([^\]]+)\]", audit)
        if len(reports) != count or any(set(s.split(", ")) != ALLOWED for _, s in reports):
            raise SystemExit(f"Unexpected axiom report in {name}")
        statements.update(n for n, _ in reports)
    if len(statements) != sum(AUDITS.values()):
        raise SystemExit("Root names are not distinct")
    probes = sorted((project / "verification/independent").glob("*.lean"))
    count = 0
    for f in probes:
        output = run(project, f.stem, "lake", "env", "lean", "-DwarningAsError=true",
                     str(f.relative_to(project)), display=False)
        reports = re.findall(r"depends on axioms: \[([^\]]+)\]", output)
        requested = len(re.findall(r"^#print axioms ", f.read_text(encoding="utf-8"), re.M))
        if len(reports) != requested or any(set(s.split(", ")) != ALLOWED for s in reports):
            raise SystemExit(f"Unexpected independent axiom report in {f.name}")
        count += len(reports)
    print(f"{len(statements)} public results, {len(probes)} independent checks, "
          f"{count} additional axiom reports passed.", flush=True)
    if args.quick:
        return
    run(project, "Replay-compile", "lake", "env", "lean", "-DwarningAsError=true",
        "verification/Replay.lean")
    output = run(project, "Replay", "lake", "env", "lean", "--run", "verification/Replay.lean")
    verified = set(re.findall(r"^Verified (ACPD[.\w]*)$", output, re.M))
    if "Fresh kernel replay passed." not in output or verified != statements:
        raise SystemExit("Incomplete dependency replay")
    output = run(project, "leanchecker", "lake", "env", "leanchecker", "-v", *LIBS,
                 threads=2, display=False)
    replayed = {line.strip().split()[-1] for line in output.splitlines()
                if line.startswith("replaying ")}
    if replayed != expected:
        raise SystemExit(f"Kernel replay module mismatch: {sorted(replayed ^ expected)}")
    print(f"leanchecker passed for all {len(expected)} modules.", flush=True)


if args.clean:
    packages = ROOT / ".lake" / "packages"
    if not (packages / "mathlib").exists():
        raise SystemExit("Run lake exe cache get in the Lean directory first.")
    with tempfile.TemporaryDirectory(prefix="acpd-verify-") as tmp:
        out = Path(tmp)
        for name in ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]:
            shutil.copy2(ROOT / name, out / name)
        for name in LIBS:
            shutil.copy2(ROOT / (name + ".lean"), out / (name + ".lean"))
            shutil.copytree(ROOT / name, out / name)
        shutil.copytree(ROOT / "verification", out / "verification",
                        ignore=shutil.ignore_patterns("logs", "__pycache__"))
        (out / ".lake").mkdir()
        (out / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
        check(out)
else:
    check(ROOT)

if args.logs:
    if sources(ROOT, LIBS) != original or dependencies(ROOT) != versions:
        raise SystemExit("Input files or dependency versions changed during verification")
    print("Source hashes and package revision reports agree before and after.", flush=True)

