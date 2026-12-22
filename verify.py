"""Build in a new directory and audit every project module (Python 3.10+)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ENV = os.environ.copy()
ENV["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + ENV.get("PATH", "")
ENV.setdefault("LEAN_NUM_THREADS", "2")
ENV["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
ENV.pop("LEAN_PATH", None)
ENV.pop("LEAN_SRC_PATH", None)
i = int(ENV.get("GIT_CONFIG_COUNT", "0"))
ENV["GIT_CONFIG_COUNT"] = str(i + 1)
ENV[f"GIT_CONFIG_KEY_{i}"] = "core.longpaths"
ENV[f"GIT_CONFIG_VALUE_{i}"] = "true"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = {"C1." + n for n in (
    "radius", "isotropic_steering", "Control.both_conditions_needed", "Control.mixed_defect",
    "Frame.small_maximum_law", "scalar_lemma", "BL.gaussian_tight", "gaussian_duplicate_control",
    "paper", "gaussian_stability", "steering_threshold", "activation", "steering_activation",
    "gain", "error", "tests", "moment", "scalar", "uniform_moment_formula",
    "from_estimates", "windows", "uniform_fourth", "reduction", "Necessity.necessary", "threshold_of_stability",
    "Frame.split_value", "Frame.D_zero", "Frame.R_zero",
    "qubit_obstruction", "TwoCopies.activation")}
BANNED = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|"
                    r"ofReduceBool|ofReduceNat|extern)\b")


def run(folder, *cmd, capture=False):
    if not capture:
        print("+", *cmd[:8], "..." if len(cmd) > 8 else "", flush=True)
    proc = subprocess.run(cmd, cwd=folder, env=ENV, encoding="utf-8", errors="replace",
                          stdout=subprocess.PIPE if capture else None)
    if proc.returncode:
        if capture:
            print(proc.stdout)
        raise SystemExit(f"Command failed ({proc.returncode}): {cmd[0]}")
    return proc.stdout


def copy_sources(work):
    basic = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    mods = sorted((ROOT / "C1").rglob("*.lean"))
    libs = {str(f.relative_to(ROOT).with_suffix("")).replace(os.sep, ".") for f in mods}
    imports = (ROOT / "C1.lean").read_text(encoding="utf-8").splitlines()
    if {"import " + lib for lib in libs} != set(imports):
        raise SystemExit("C1.lean must import every project module")
    names = basic + ["C1.lean", "Audit.lean"] + [str(f.relative_to(ROOT)) for f in mods]
    lines = 0
    digest = hashlib.sha256()
    for name in names:
        dst = work / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, dst)
        data = dst.read_bytes()
        digest.update(Path(name).as_posix().encode() + b"\0" + hashlib.sha256(data).digest())
        if dst.suffix == ".lean":
            s = data.decode("utf-8")
            lines += len(s.splitlines())
            if m := BANNED.search(s):
                raise SystemExit(f"Review {m.group()} in {name}")
    print(f"Scanned {len(mods)+2} Lean files, {lines} lines. Tree SHA256 {digest.hexdigest()}")
    return len(mods) + 1


def check(folder, pkg):
    if run(folder, "git", "rev-parse", "HEAD", capture=True).strip() != pkg["rev"]:
        raise SystemExit(f"Wrong revision at {folder}")
    if run(folder, "git", "remote", "get-url", "origin", capture=True).strip() != pkg["url"]:
        raise SystemExit(f"Wrong origin at {folder}")
    run(folder, "git", "diff", "--quiet", "HEAD", "--")
    print(pkg["name"], pkg["rev"], flush=True)


def prepare(work, source):
    deps = work / ".lake" / "packages"
    deps.mkdir(parents=True)
    lock = json.loads((work / "lake-manifest.json").read_text(encoding="utf-8"))
    for p in lock["packages"]:
        dest = deps / p["name"]
        if source:
            src = (source / p["name"]).resolve(strict=True)
            check(src, p)
            if os.name == "nt":
                import _winapi
                _winapi.CreateJunction(str(src), str(dest))
            else:
                dest.symlink_to(src, target_is_directory=True)
        else:
            dest.mkdir()
            run(dest, "git", "init", "-q")
            run(dest, "git", "remote", "add", "origin", p["url"])
            run(dest, "git", "fetch", "--depth=1", "--no-tags", "origin", p["rev"])
            run(dest, "git", "checkout", "-q", "--detach", "FETCH_HEAD")
            check(dest, p)
    return lock["packages"]


def audit(work, num_modules):
    report = run(work, "lake", "env", "lean", "Audit.lean", capture=True)
    (work / "audit.txt").write_text(report, encoding="utf-8")
    print(report, flush=True)
    expected = set(re.findall(r"^#print axioms (\S+)",
                   (work / "Audit.lean").read_text(encoding="utf-8"), re.M))
    actual = {}
    for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
        actual[name] = {a.strip() for a in axioms.split(",") if a.strip()}
    if not MAIN <= expected or actual.keys() != expected:
        raise SystemExit(f"Incomplete audit: {(MAIN | expected) ^ actual.keys()}")
    for name, axs in actual.items():
        if not axs <= ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}: {axs - ALLOWED}")
    if f"Project audit passed, modules={num_modules}," not in report:
        raise SystemExit("Incomplete project coverage")
    print(f"Checked {len(actual)} named axiom reports and all {num_modules} modules.")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parent", type=Path, help="Parent of a new temporary directory")
    parser.add_argument("--packages", type=Path, help="Reuse trusted, pinned dependency builds")
    parser.add_argument("--skip-cache", action="store_true", help="Do not fetch Mathlib binaries")
    parser.add_argument("--replay", action="store_true", help="Also run leanchecker --fresh C1")
    parser.add_argument("--serial", action="store_true", help="Pre-build one module at a time")
    parser.add_argument("--batch", type=int, default=2, help="Maximum simultaneous project targets, 0 for unrestricted Lake")
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix="c1-", dir=args.parent)).resolve()
    print("Build directory", work, flush=True)
    start = time.monotonic()
    n = copy_sources(work)
    run(work, "lean", "--version")
    run(work, "lake", "--version")
    packages = prepare(work, args.packages)
    if not args.packages and not args.skip_cache:
        run(work, "lake", "exe", "cache", "get")
    t = time.monotonic()
    batch = 1 if args.serial else args.batch
    if batch > 0:
        from graphlib import TopologicalSorter
        graph = TopologicalSorter()
        for f in sorted((work / "C1").glob("*.lean")):
            imports = re.findall(r"^import (C1[.]\w+)", f.read_text(encoding="utf-8"), re.M)
            graph.add("C1." + f.stem, *imports)
        order = list(graph.static_order())
        for i in range(0, len(order), batch):
            run(work, "lake", "--log-level=error", "build",
                *["+" + mod + ":olean" for mod in order[i:i+batch]])
    run(work, "lake", "--log-level=error", "build")
    print(f"lake build: {time.monotonic()-t:.1f}s", flush=True)
    if (work / "lake-manifest.json").read_bytes() != (ROOT / "lake-manifest.json").read_bytes():
        raise SystemExit("Lock file changed")
    for p in packages:
        check(work / ".lake" / "packages" / p["name"], p)
    audit(work, n)
    if args.replay:
        t = time.monotonic()
        run(work, "lake", "env", "leanchecker", "-v", "--fresh", "C1")
        print(f"Full replay: {time.monotonic()-t:.1f}s", flush=True)
    print(f"PASS ({time.monotonic()-start:.1f}s). Build left in {work}")


if __name__ == "__main__":
    main()

