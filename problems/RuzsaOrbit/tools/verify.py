"""Rebuild in a private directory against pinned Mathlib, then audit proof dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "lean"
OUT = ROOT / ".build" / "lib" / "lean"
LEAN_REV = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
report = []


def say(text):
    print(text, flush=True)
    report.append(text)


def run(cmd, cwd=ROOT, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, flush=True)
        raise SystemExit(p.returncode)
    return p.stdout.strip()


def environment(check=True):
    packages = json.loads((SRC / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    if {p["name"]: p["rev"] for p in packages}.get("mathlib") != MATHLIB_REV:
        raise RuntimeError("Unexpected Mathlib pin")
    project = Path(os.getenv("RUZSA_PROJECT", SRC)).resolve()
    if "RUZSA_PROJECT" not in os.environ and not (SRC / ".lake/packages/mathlib").is_dir():
        project = SRC
    bin_name = "lean.exe" if os.name == "nt" else "lean"
    exe = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin" / bin_name
    tool = os.getenv("RUZSA_LEAN") or (str(exe) if exe.is_file() else shutil.which("lean"))
    if not tool:
        raise RuntimeError("Lean 4.36.0 not found. Set RUZSA_LEAN.")
    if check:
        version = run([tool, "--version"], cwd=SRC)
        if "version 4.36.0," not in version or LEAN_REV not in version:
            raise RuntimeError("Wrong Lean toolchain: " + version)
        say(version)
    libs = []
    for pkg in packages:
        directory = project / ".lake/packages" / pkg["name"]
        path = directory / ".lake/build/lib/lean"
        if not directory.is_dir():
            raise RuntimeError(f"Missing {directory}. Set RUZSA_PROJECT or provision via Lake.")
        if check and run(["git", "-C", str(directory), "rev-parse", "HEAD"]) != pkg["rev"]:
            raise RuntimeError(f"Unexpected {pkg['name']} revision")
        if path.is_dir():
            libs.append(path)
    if check:
        say(f"Mathlib {MATHLIB_REV}. Checked all {len(packages)} manifest revisions.")
    OUT.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [OUT, *libs])
    return [tool, "-j2"], env


def compile_file(name, cmd, env, dev=False):
    path = SRC / name
    source = path.read_text(encoding="utf-8")
    out = (OUT / name).with_suffix(".olean")
    if not dev:
        if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b", source):
            raise RuntimeError(f"Unexpected placeholder or trust extension in {name}")
        say(f"{name}  sha256 {hashlib.sha256(path.read_bytes()).hexdigest()}")
    out.parent.mkdir(parents=True, exist_ok=True)
    result = run(cmd + ["-o", str(out), name], cwd=SRC, env=env)
    if result:
        say(result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--lean-only", action="store_true")
    parser.add_argument("--dev", nargs="+", metavar="FILE", help="incremental compilation, no audit")
    args = parser.parse_args()
    if args.record and (args.dev or args.lean_only):
        parser.error("record only after all checks")
    cmd, env = environment(not args.dev)
    if args.dev:
        for name in args.dev:
            compile_file(name, cmd, env, True)
        return
    if not args.lean_only:
        say("Python " + sys.version.split()[0])
        say(run([sys.executable, "-B", "-X", "utf8", "tools/check.py"]))
        say(run([sys.executable, "-B", "-X", "utf8", "tools/check_linear.py"]))
    cmd.append("-DwarningAsError=true")
    modules = ["Core", "Affine", "Reflection", "Support", "Counting", "Prime",
               "Curves", "Carry", "Growth",
               "Mask", "MaskColour", "MaskBudget", "Fragments", "FragmentCost", "MaskRounds",
               "Active", "Component", "LocalPower", "Cancellation", "Teams", "Displacements",
               "Linear", "PrimeLogs", "DivisorMass", "TotientLog"]
    files = {f"RuzsaOrbit/{name}.lean" for name in modules} | {"RuzsaOrbit.lean", "Audit.lean"}
    present = {path.relative_to(SRC).as_posix() for path in SRC.glob("*.lean")}
    present.update(path.relative_to(SRC).as_posix() for path in (SRC/"RuzsaOrbit").rglob("*.lean"))
    if present != files:
        raise RuntimeError(f"Check the module list: {sorted(present ^ files)}")
    for module in modules:
        compile_file(f"RuzsaOrbit/{module}.lean", cmd, env)
    compile_file("RuzsaOrbit.lean", cmd, env)
    audit = compile_file("Audit.lean", cmd, env)
    expected = re.findall(r"^#print axioms (\S+)", (SRC / "Audit.lean").read_text(encoding="utf-8"), re.M)
    seen = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", audit)
    if not expected or len(set(expected)) != len(expected) or sorted(seen) != sorted(expected):
        raise RuntimeError("Incomplete audit or unexpected output")
    for names in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", audit):
        if set(names.replace("\n", "").replace(" ", "").split(",")) - {"propext", "Quot.sound", "Classical.choice"}:
            raise RuntimeError(f"Unexpected axioms: {names}")
    if "sorryAx" in audit or "ofReduceBool" in audit:
        raise RuntimeError("Unexpected axiom in audit")
    say(f"PASS. Rebuilt all modules with warnings as errors and audited {len(expected)} declarations.")
    if args.record:
        (ROOT / "verification" / "full.txt").write_text("\n".join(report) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
