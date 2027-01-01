#!/usr/bin/env python3
"""Verify the original R3 library with Lake, Lean and Python's standard library."""

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / ".lake/build/lib/lean"
PACKAGES = ROOT / ".lake/packages"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ENV = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN",
            "LAKE_PACKAGES_DIR", "LAKE_CONFIG", "LAKE_OVERRIDE_LEAN"):
    ENV.pop(key, None)


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL  " + message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as fp:
        for block in iter(lambda: fp.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def inputs():
    entries = {}
    for line in (ROOT / "inputs.sha256").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        p = ROOT / name
        require(p.is_file() and p.resolve() == p and p.is_relative_to(ROOT)
                and ".." not in p.parts, "Missing or linked input " + name)
        require(sha(p) == digest, "Input changed " + name)
        entries[name] = digest
    files = [ROOT / "CoulombR3.lean", *sorted((ROOT / "CoulombR3").rglob("*.lean"))]
    modules = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p
               for p in files}
    expected = {p.relative_to(ROOT).as_posix() for p in files}
    require(expected == {p for p in entries if p.startswith("CoulombR3") and p.endswith(".lean")},
            "Unlisted or missing project sources")
    reached, todo = set(), ["CoulombR3"]
    while todo:
        n = todo.pop()
        if n in reached:
            continue
        require(n in modules, "Missing module " + n)
        reached.add(n)
        for dep in re.findall(r"(?m)^[ \t]*(?:(?:public|private) )?import\s+([.\w]+)",
                              modules[n].read_text(encoding="utf-8")):
            require(dep.split(".")[0] in ("CoulombR3", "Mathlib"), "Unexpected import " + dep)
            if dep.startswith("CoulombR3."):
                todo.append(dep)
    require(reached == set(modules), "Unreachable local modules " + str(set(modules) - reached))
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    require(manifest["name"] == "CoulombR3" and manifest["packagesDir"] == ".lake/packages",
            "Unexpected project name or package directory")
    for p in manifest["packages"]:
        require(p["type"] == "git" and p["url"].startswith("https://github.com/")
                and re.fullmatch("[0-9a-f]{40}", p["rev"]), "Unpinned dependency " + p["name"])
    print(f"Checked {len(entries)} release files, {len(modules)} reachable Lean sources.", flush=True)
    return modules, manifest["packages"]


def capture(*args):
    return subprocess.check_output(args, cwd=ROOT, env=ENV, text=True,
                                   encoding="utf-8", errors="replace").strip()


def run(out, name, *args):
    log = out / (name + ".log")
    print(f"[{name}] {' '.join(args)}  ->  {log.relative_to(ROOT)}", flush=True)
    with log.open("wb") as f:
        proc = subprocess.run(args, cwd=ROOT, env=ENV, stdout=f, stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf-8", errors="replace")
    if proc.returncode:
        print(text[-4800:], file=sys.stderr)
        raise SystemExit(f"FAIL  {name} exited with code {proc.returncode}")
    return text


def check_paths(packages, out):
    prefix = Path(capture("lean", "--print-prefix")).resolve()
    script = 'import os,json;print(json.dumps(os.environ.get("LEAN_PATH","").split(os.pathsep)))'
    raw = capture("lake", "env", sys.executable, "-c", script)
    paths = [Path(p).resolve() for p in json.loads(raw) if p]
    allowed = {LIB, prefix / "lib/lean"}
    revisions = {}
    for p in packages:
        folder = PACKAGES / p["name"]
        require(folder.is_dir() and folder.resolve() == folder, "External package path " + p["name"])
        require(not (folder / ".git/objects/info/alternates").exists(),
                "Git alternates in " + p["name"])
        rev = capture("git", "-C", str(folder), "rev-parse", "HEAD")
        require(rev == p["rev"], "Wrong commit for " + p["name"])
        revisions[p["name"]] = rev
        allowed.add(folder / ".lake/build/lib/lean")
    require(LIB in paths and set(paths) <= allowed, "Unexpected Lean search path " + str(paths))
    labels = [p.relative_to(ROOT).as_posix() if p.is_relative_to(ROOT) else "<toolchain>/lib/lean"
              for p in paths]
    (out / "dependencies.json").write_text(
        json.dumps({"LEAN_PATH": labels, "revisions": revisions}, indent=2) + "\n", encoding="utf-8")
    print(f"Checked {len(revisions)} commits and {len(labels)} Lean search directories.", flush=True)


def check_axioms(text, name):
    matches = re.findall(re.escape(name) + r".*?\[([^\]]*)\]", text)
    require(len(matches) == 1 and {s.strip() for s in matches[0].split(",")} == ALLOWED,
            "Unexpected axiom set for " + name)
    require("sorryAx" not in text, "Proof placeholder found")


def verify():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true",
                        help="require an unpacked project without .lake, delete nothing")
    parser.add_argument("--skip-cache", action="store_true",
                        help="omit the Mathlib cache step (already fetched or compiling dependencies)")
    parser.add_argument("--sources-only", action="store_true",
                        help="check the release file hashes and local imports without invoking Lean")
    args = parser.parse_args()
    os.chdir(ROOT)
    start = time.monotonic()
    if args.fresh:
        require(not os.path.lexists(ROOT / ".lake"), "--fresh needs a directory without .lake")
    modules, packages = inputs()
    if args.sources_only:
        return
    stamp = dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out = ROOT / "verification" / stamp
    out.mkdir(parents=True)
    version = capture("lean", "--version")
    lake = capture("lake", "--version")
    print(version, lake, sep="\n", flush=True)
    if not args.skip_cache:
        run(out, "cache", "lake", "--no-ansi", "exe", "cache", "get")
    check_paths(packages, out)
    prior = sorted(LIB.rglob("CoulombR3*.olean")) + sorted((LIB / "CoulombR3").rglob("*.olean"))
    require(not args.fresh or not prior, "Prebuilt local modules appeared before the build")
    print(f"Project oleans before build: {len(set(prior))}", flush=True)
    build = run(out, "build", "lake", "--no-ansi", "--no-cache", "--log-level=error", "build", "CoulombR3")
    artifacts = {p.relative_to(LIB).with_suffix("").as_posix().replace("/", "."): p
                 for p in LIB.rglob("*.olean")
                 if p.relative_to(LIB).parts[0] in ("CoulombR3.olean", "CoulombR3")}
    require(set(artifacts) == set(modules), "Built modules and sources differ")
    for n, p in artifacts.items():
        require(p.is_file() and p.stat().st_size > 0 and p.resolve() == p, "Missing or linked " + n)
    print(f"Built all {len(artifacts)} project modules.", flush=True)
    audit = run(out, "axioms", "lake", "env", "lean", "audit/AuditCoulombOnly.lean")
    main = run(out, "main", "lake", "env", "lean", "audit/AuditMain.lean")
    statement = run(out, "statement", "lake", "env", "lean", "audit/CheckStatement.lean")
    check_axioms(audit, "Axioms:")
    check_axioms(main, "'CoulombR3.mean_field_limit' depends on axioms:")
    check_axioms(statement, "'ManuscriptCheck.main' depends on axioms:")
    actual = set(re.findall(r"(?m)^MODULE ([\w.]+)$", main))
    require(actual == set(modules), "The root environment does not match the source tree")
    count = re.search(r"CoulombR3: (\d+) declarations", audit)
    require(count and int(count[1]) > 0, "No project declarations audited")
    replay = run(out, "replay", "lake", "env", "lean", "--run", "audit/ReplayCoulomb.lean")
    checked = re.search(r"Kernel replay passed for (\d+) declarations, including CoulombR3.mean_field_limit", replay)
    skip = re.search(r"Skipped by kernel replay (\d+), theorems among them 0, dependencies of main 0", main)
    require(checked and skip and int(checked[1]) + int(skip[1]) == int(count[1]),
            "Kernel replay counts or exclusions are inconsistent")
    inputs()
    summary = {
        "status": "PASS", "lean": version, "lake": lake,
        "fresh": args.fresh, "prior_local_oleans": len(set(prior)),
        "source_modules": len(modules), "imported_modules": len(actual),
        "built_modules": len(artifacts), "build_result": build.strip().splitlines()[-1:] or ["exit 0"],
        "audited_declarations": int(count[1]), "axioms": sorted(ALLOWED),
        "checked_theorems": ["CoulombR3.mean_field_limit", "ManuscriptCheck.main"],
        "kernel_replay": int(checked[1]), "skipped_execution_helpers": int(skip[1]),
        "skipped_theorems": 0, "skipped_main_dependencies": 0,
        "input_manifest_sha256": sha(ROOT / "inputs.sha256"),
        "elapsed_seconds": round(time.monotonic() - start, 1)
    }
    result = json.dumps(summary, indent=2, ensure_ascii=False)
    (out / "summary.json").write_text(result + "\n", encoding="utf-8")
    print(result)


if __name__ == "__main__":
    verify()
