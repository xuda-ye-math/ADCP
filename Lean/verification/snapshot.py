"""Record the files used for a clean verification and the local package versions."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess


def sources(root: Path, libs: tuple[str, ...]) -> str:
    files = [root / f for f in ("lakefile.toml", "lean-toolchain", "lake-manifest.json")]
    for name in sorted(libs):
        files.extend(sorted((root / name).rglob("*.lean")))
        files.append(root / (name + ".lean"))
    tests = root / "verification"
    files.extend(sorted(tests.rglob("*.lean")))
    files.extend(sorted(tests.glob("*.py")))
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root).as_posix()}\n"
                   for p in files)


def dependencies(root: Path) -> str:
    """Report what was observed separately from what the manifest requests."""
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    report = []
    for p in manifest["packages"]:
        name, rev = p["name"], p["rev"]
        where = root / manifest["packagesDir"] / name
        if (where / ".git").exists() and shutil.which("git"):
            def git(*args):
                return subprocess.check_output(["git", "-C", str(where), *args],
                                               text=True).strip()
            actual = git("rev-parse", "HEAD")
            state = "modified" if git("status", "--porcelain") else "clean"
            report.append(f"{name} {actual} {state} " +
                          ("pinned" if actual == rev else f"expected {rev}"))
        else:
            report.append(f"{name} {rev} manifest only")
    return "\n".join(report) + "\n"
