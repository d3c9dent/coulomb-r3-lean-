#!/usr/bin/env python3
"""Check Git release files and Lean imports. Python 3.9+."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
LIBS = {"CoulombR3": 1807, "CoulombR12": 4097}
BUILD_AUDITS = ("Axioms", "Theorem", "Index", "Coverage", "DependencyReplay", "AllTheorems", "Replay")
AUDITS = BUILD_AUDITS + ("ReplayAll", "CompareImports")
RUNTIME = ("DependencyReplay", "AllTheorems", "Replay", "ReplayAll", "CompareImports")
REQUIRED = {"CoulombR12." + n for n in (
    "paper_statement", "theorem_A", "mean_field_limit", "C11.realize",
    "Statement.conditions_iff", "Statement.weighted_eq", "Statement.singleton",
    "weighted_of_rates", "Rates.normalizedWeighted", "Rates.proposition_rates")}
CODE_WORDS = re.compile(r"\b(?:sorry|admit|axiom|axioms|native_decide|unsafe|partial|extern|"
                        r"implemented_by|sorryAx|ofReduceBool|ofReduceNat|mkSorry|mkSyntheticSorry)\b")
COMMENTS = re.compile(r'/-|-/|--|"(?:\\.|[^"\\])*"')
IMPORT = re.compile(r"^import ([A-Za-z0-9_.]+) *$")


def check(b, message):
    if not b:
        raise ValueError(message)


def txt(p):
    return p.read_text(encoding="utf-8")


def digest(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for data in iter(lambda: f.read(1048576), b""):
            h.update(data)
    return h.hexdigest()


def hashes(path, root):
    items = {}
    for line in txt(path).splitlines():
        h, sep, name = line.partition("  ")
        p = Path(name)
        check(sep and re.fullmatch("[a-f0-9]{64}", h) and name not in items
              and not p.is_absolute() and ".." not in p.parts, "Invalid SHA256SUMS entry " + name)
        check(not (root/p).is_symlink() and digest(root/p) == h, "SHA-256 mismatch: " + name)
        items[name] = h
    check(items, "Empty checksum list")
    return items


def code(s):
    """Remove line comments, nested /- ... -/ comments and strings, preserving line numbers."""
    depth = 0
    for i, line in enumerate(s.splitlines(), 1):
        out = []
        pos = 0
        while pos < len(line):
            if depth:
                a, b = line.find("/-", pos), line.find("-/", pos)
                if a == b == -1:
                    pos = len(line)
                elif b < 0 or 0 <= a < b:
                    depth += 1
                    pos = a + 2
                else:
                    depth -= 1
                    pos = b + 2
                continue
            m = COMMENTS.search(line, pos)
            if not m:
                out.append(line[pos:])
                break
            out.append(line[pos:m.start()])
            out.append(" ")
            if m[0] == "--":
                break
            if m[0] == "/-":
                depth += 1
            check(m[0] != "-/", "Unpaired block comment")
            pos = m.end()
        yield i, "".join(out).strip()
    check(depth == 0, "Unclosed block comment")


def files(root, lib):
    return [root/(lib + ".lean")] + sorted((root/lib).rglob("*.lean"))


def scan(root):
    imports, uses, lines = {}, [], Counter()
    for lib, count in LIBS.items():
        src = files(root, lib)
        check(len(src) == count, "Unexpected module count " + lib)
        for p in src:
            f = p.relative_to(root).as_posix()
            check(not p.is_symlink(), "Unexpected symlink " + f)
            module = f[:-5].replace("/", ".")
            im = []
            s = txt(p)
            lines[lib] += s.count("\n") + int(not s.endswith("\n"))
            for i, ln in code(s):
                if not ln:
                    continue
                if re.search(r"\bimport\b", ln):
                    m = IMPORT.fullmatch(ln)
                    check(m, "Unexpected import syntax at %s:%d" % (f, i))
                    dep = m[1]
                    if dep.split(".")[0] != "Mathlib":
                        im.append(dep)
                for w in CODE_WORDS.findall(ln):
                    check(w == "admit", "Unexpected code token %s at %s:%d" % (w, f, i))
                    uses.append("%s\t%d\t%s" % (f, i, ln))
            imports[module] = im
    seen, todo = set(), ["CoulombR12"]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        check(m in imports, "Unexpected module " + m)
        seen.add(m)
        todo.extend(imports[m])
    check(seen == set(imports), "Unreachable files: " + str(sorted(imports.keys() - seen)[:10]))
    return imports, sorted(uses), dict(lines)


def dependencies(root):
    data = json.loads(txt(root/"lake-manifest.json"))
    check(len(data["packages"]) == 9, "Unexpected dependency set")
    for ent in data["packages"]:
        path = root/data["packagesDir"]/ent["name"]
        def git(*args):
            return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()
        check(git("rev-parse", "HEAD") == ent["rev"], "Wrong revision " + ent["name"])
        git("diff", "--quiet", "HEAD", "--")
        extra = git("ls-files", "--others", "--exclude-standard").splitlines()
        check(not any(s.endswith(".lean") for s in extra), "Extra Lean files " + ent["name"])
        print(ent["name"], ent["rev"], "verified, tracked tree clean")


def targets(root):
    rows = txt(root/"audit/Targets.txt").splitlines()
    check(rows == sorted(set(rows)) and all(rows), "Invalid target list")
    names = set(rows)
    check(len(names) == 5314 and REQUIRED <= names, "Target list differs")
    return names
