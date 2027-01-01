#!/usr/bin/env python3
"""Run a fresh project build and the nine Lean audits without overwriting existing results."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time
import datetime
import json
import shlex
sys.dont_write_bytecode = True
from check_r12 import ROOT, AUDITS, RUNTIME, LIBS, check, txt, hashes, scan, targets, dependencies
from results_r12 import OUTPUT, verify_logs

BUILD = ["lake", "--no-cache", "--log-level=info", "build", "CoulombR12"]


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def command(root, directory, cmd, output, threads):
    t = time.monotonic()
    start = utc()
    print(start, " ".join(cmd), flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS=str(threads))
    with (directory/output).open("xb") as log:
        status = subprocess.run(cmd, cwd=root, stdout=log, stderr=subprocess.STDOUT, env=env)
    end = utc()
    elapsed = time.monotonic() - t
    with (directory/"commands.tsv").open("a", encoding="utf-8") as f:
        f.write("\t".join([start, end, "%.1f" % elapsed, str(status.returncode), str(threads),
                           shlex.join(cmd), output]) + "\n")
    if status.returncode:
        print("\n".join(txt(directory/output).splitlines()[-12:]), file=sys.stderr)
        raise SystemExit("Command failed. See " + str(directory/output))
    print(end, output, "exit 0", flush=True)


def run_audits(root, directory, threads=3):
    for key in AUDITS:
        cmd = ["lake", "env", "lean"] + (["--run"] if key in RUNTIME else []) + ["audit/"+key+".lean"]
        command(root, directory, cmd, OUTPUT[key], threads)


def check_objects(root, modules):
    location = root/".lake/build/lib/lean"
    actual = {p.relative_to(location).as_posix()[:-6].replace("/", ".")
              for p in location.rglob("*.olean") if p.relative_to(location).parts[0].split(".")[0] in LIBS}
    check(actual == modules, "Project olean set differs. Missing %s, unexpected %s" %
          (sorted(modules-actual)[:3], sorted(actual-modules)[:3]))
    print("Verified compiled module set", len(actual))


def compare(info, reference):
    # Lake's global job count can depend on platform and third-party caches.
    for key in info:
        if key not in ("jobs", "warnings"):
            check(info[key] == reference[key], "Replay counts differ in " + key)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="verify files and imports offline")
    parser.add_argument("--output", type=Path, default=ROOT/"verification"/"R12")
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    check(args.threads > 0, "Use a positive thread count")
    binding = hashes(ROOT/"r12-inputs.sha256", ROOT)
    imports, identifiers, _ = scan(ROOT)
    modules = set(imports)
    check({m.replace(".", "/") + ".lean" for m in modules} ==
          {p for p in binding if p.startswith("CoulombR") and p.endswith(".lean")},
          "Import graph differs from the source manifest")
    reviewed = txt(ROOT/"audit/admit-identifiers.tsv").splitlines()[1:]
    check(identifiers == [r.split("\t", 1)[1] for r in reviewed], "Unreviewed admit identifier")
    names = targets(ROOT)
    print("Checked", len(binding), "files,", len(modules), "reachable modules,",
          len(names), "theorem names.", flush=True)
    if args.sources_only:
        return
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "LAKE_CACHE_DIR"]:
        check(not os.environ.get(key), "Run in a shell without an override for " + key)
    check(not (ROOT/".lake/build").exists(),
          "Run verify_r12.py in a fresh clone. Existing project build will not be removed.")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    (out/"commands.tsv").write_text("start_utc\tend_utc\tseconds\texit\tthreads\tcommand\tlog\n",
                                    encoding="utf-8")
    command(ROOT, out, ["lake", "env", "lean", "--version"], "Toolchain.log", args.threads)
    check("version 4.37.0-rc2," in txt(out/"Toolchain.log"), "Unexpected toolchain")
    check(not (ROOT/".lake/build").exists(), "Unexpected prebuilt project")
    dependencies(ROOT)
    hashes(ROOT/"r12-inputs.sha256", ROOT)
    command(ROOT, out, BUILD, "Build.log", args.threads)
    check_objects(ROOT, modules)
    run_audits(ROOT, out, min(3, args.threads))
    dependencies(ROOT)
    hashes(ROOT/"r12-inputs.sha256", ROOT)
    info = verify_logs(ROOT, out, modules, names)
    compare(info, json.loads(txt(ROOT/"evidence/summary.json")))
    (out/"summary.json").write_text(json.dumps(info, ensure_ascii=False, indent=2)+"\n",encoding="utf-8")
    print("PASS: clean build, nine Lean audits and cross-checks.", out)


if __name__ == "__main__":
    main()
