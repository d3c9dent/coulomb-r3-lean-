"""Cross-check Lean output, dependency graphs, manuscript theorem types and kernel replay logs."""
from pathlib import Path
from collections import Counter
import sys
import re
sys.dont_write_bytecode = True
from check_r12 import txt, check, REQUIRED, LIBS, AUDITS

STD = {"propext", "Classical.choice", "Quot.sound"}
MAIN = "CoulombR12.paper_statement"
NORM = "CoulombR12.Rates.normalizedWeighted"
RATE = "CoulombR12.weighted_of_rates"
TYPES = "Coverage.txt"
INDEX = "Index.tsv"
OUTPUT = {a: INDEX if a == "Index" else TYPES if a == "Coverage" else a + ".log" for a in AUDITS}


def read_index(p):
    data = {}
    with p.open(encoding="utf-8") as f:
        check(f.readline().strip().split("\t") ==
              ["declaration","kind","module","start","end","status","dependencies"],
              "Unexpected index header")
        for line in f:
            name, kind, mod, begin, end, status, dep = line.rstrip("\r\n").split("\t")
            check(name not in data and kind not in ("axiom", "quotient"), "Unexpected declaration " + name)
            check(status == "checked" or kind == "definition" and (
                status == "partial" and name.endswith("._unsafe_rec") or
                status == "unsafe" and name.endswith(".ctorIdx._impl")), "Unexpected auxiliary " + name)
            data[name] = (kind, mod, int(begin), int(end), status, dep.split())
    missing = {d for info in data.values() for d in info[-1] if d not in data}
    check(not missing, "Unresolved project edges " + str(list(missing)[:4]))
    return data


def closure(index, roots):
    todo, reached = list(roots), set()
    while todo:
        n = todo.pop()
        if n in reached:
            continue
        info = index[n]
        check(info[4] == "checked", "Unsafe/partial theorem dependency " + n)
        reached.add(n)
        todo.extend(info[-1])
    return reached


def coverage(p):
    text = txt(p)
    matches = list(re.finditer(r"^@@ ([^\n]+)$", text, flags=re.M))
    check(matches and matches[0].start() == 0, "Missing coverage records")
    result = {}
    for a, b in zip(matches, matches[1:]):
        name, mod, lo, hi = a[1].split()
        t = text[a.end():b.start()].strip()
        check(t and name not in result, "Invalid type " + name)
        result[name] = (mod, int(lo), int(hi), t)
    check(text[matches[-1].start():].strip() == "@@ Total %d project theorem types" % len(result),
          "Incomplete type output")
    return result


def verify_types(root, logs, index, names):
    types = coverage(logs/TYPES)
    check(set(types) == names, "Coverage table differs from Targets.txt")
    source = {}
    for name, (mod, a, b, t) in types.items():
        check(index[name][:5] == ("theorem",mod,a,b,"checked"), "Type/source mismatch " + name)
        if mod not in source:
            source[mod] = txt(root/(mod.replace(".", "/") + ".lean")).splitlines()
        check(0 < a <= b <= len(source[mod]), "Invalid source range " + name)
        check(not re.search(r"\bsorryAx\b|\?m\.\d+", t), "Invalid type rendering " + name)
    check(types[NORM][3] == "CoulombR12.Rates.NormalizedWeighted", "Auxiliary result not closed")
    weighted = " ".join(types[RATE][3].split())
    check(weighted == (
        "∀ {T : ℝ} (I : CoulombR12.C11.Datum) (P : CoulombR12.Density T), P.f 0 = I.p → 0 < T → "
        "∀ (W : CoulombR12.Returns.Weights), CoulombR12.Returns.Hypotheses W P → CoulombR12.Units.Result I P"),
        "Unexpected weighted_of_rates type")
    check(NORM in index[RATE][-1] and "CoulombR12.Rates.proposition_rates" in index[NORM][-1]
          and "CoulombR12.theorem_A" in index[MAIN][-1], "Unexpected proof chain")
    for token in ["NormalizedWeighted", "RatesOn", "Returns.Hypotheses", "WeightsExist",
                  "OriginalControl", "Conclusions", "FlowData", "Units.Result"]:
        check(token not in types[MAIN][3], "Unexpanded main type " + token)
    # Regression tests for the paper's threshold order and the simultaneous probe event.
    for tag in ("Detail.proposition_bulk","Detail.uniform_bulk"):
        t = " ".join(types["CoulombR12."+tag][3].split())
        check("∃ N₀, ∀ (N : ℕ), N₀ ≤ N → ∀ (A₀ : ℝ), 0 < A₀ → A₀ ≤ 1" in t, tag+" threshold order")
    for tag in ("BulkDetails.proposition_bulk","ForceWindow.proposition_bulk_windows"):
        t = " ".join(types["CoulombR12."+tag][3].split())
        check(t.index("∀ᶠ (N : ℕ) in Filter.atTop") < t.index("∃ E, MeasurableSet E")
              < t.index("∀ (A₀ : ℝ), 0 < A₀ → A₀ ≤ 1"), tag+" event order")
    raw = txt(logs/"Theorem.log")
    proofs = {m[1]:set(m[2].split(", ")) for m in re.finditer(
        r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",raw,re.M)}
    requested = re.findall(r"^#print axioms (\S+)",txt(root/"audit/Theorem.lean"),re.M)
    for n in requested:
        full = n if n.startswith("CoulombR") else "CoulombR12." + n
        check(full in proofs and proofs[full] <= STD, "Missing or unknown axioms " + full)
    check(len(proofs) == len(requested) and proofs[MAIN] == STD and proofs[RATE] == STD
          and proofs[NORM] == STD, "Axiom output incomplete")
    check("@Rates.normalizedWeighted : Rates.NormalizedWeighted" in raw, "Missing #check result")
    return len(proofs)


def check_imports(root, logs, index):
    rows = txt(logs/"CompareImports.log").splitlines()
    check(rows[0] == "declaration\tmanuscript_owner\tlibrary_owner\tcomparison", "Bad import receipt")
    owners, variants = {}, set()
    for row in rows[1:-1]:
        name, solo, full, result = row.split("\t")
        check(name not in owners and index[name][1] == full, "Owner mismatch " + name)
        if result == "twoCheckedProofs":
            check((solo, full)==("CoulombR3.Section2.Remainder","CoulombR3.Section2.Paths")
                  and index[name][0]=="theorem","Unexpected duplicate source")
            variants.add(name)
        else:
            check(result=="identical","Unconfirmed declaration " + name)
        owners[name] = solo
    check(variants=={"CoulombR3.Section2.eventually_const_mul_rpow_le"}, "Unexpected proof variants")
    check(set(owners) == closure(index, [MAIN]), "Different main theorem dependencies")
    ms = set(owners.values())
    lib = {index[n][1] for n in owners}
    base, todo = set(), ["CoulombR12.Manuscript"]
    while todo:
        m = todo.pop()
        if m in base:
            continue
        base.add(m)
        todo.extend(re.findall(r"^import (CoulombR[0-9a-zA-Z_.]+) *$",
                               txt(root/(m.replace(".", "/") + ".lean")),re.M))
    check(ms <= base, "An isolated owner is outside the manuscript import tree")
    th = sum(index[n][0]=="theorem" for n in owners)
    changed = {n for n,s in owners.items() if s != index[n][1]}
    check(rows[-1] == ("COMPARED declarations=%d theorems=%d manuscriptModules=%d libraryModules=%d "
          "ownerChanges=%d typeChanges=0 bodyChanges=1 variantsRechecked=2") %
          (len(owners), th, len(ms), len(lib), len(changed)), "Incomplete kernel comparison")
    check(all(n.endswith((".eq_1",".congr_simp")) for n in changed-variants),
          "Unexpected change of ownership")
    stats = dict(manuscript_modules=len(ms), library_modules=len(lib), owner_changes=len(changed),
                 type_changes=0, body_changes=1, variants_rechecked=2, variant_names=sorted(variants),
                 only_in_library=sorted(lib-ms), only_in_manuscript=sorted(ms-lib))
    return owners, stats


def verify_closure(log, index, roots, main, owner_map=None):
    seen = closure(index, roots)
    count = len(seen)
    thms = sum(index[n][0] == "theorem" for n in seen)
    if owner_map is not None:
        check(set(owner_map)==seen, "Missing owner in dependency closure")
    def owner(n):
        return owner_map[n] if owner_map is not None else index[n][1]
    mods = len({owner(n) for n in seen})
    revised = sum(owner(n).split(".")[0] == "CoulombR12" for n in seen)
    text = txt(log)
    name = MAIN if main else "all %d project theorems" % len(roots)
    tail = MAIN if main else "every imported project theorem"
    check(text.startswith("Dependency closure of " + name + "\n"), "Wrong kernel replay root")
    for line in ("%d declarations, %d theorems, %d project modules." % (count, thms, mods),
                 "R12 %d, R3 %d, partial 0, unsafe 0, project axioms 0." % (revised, count-revised),
                 "Kernel replay passed for the full proof closure of " + tail + ".",
                 "All %d declaration types and bodies agree. Skipped 0." % count):
        check(line in text.splitlines(), "Closure differs from index: " + line)
    check(REQUIRED == set(re.findall(r"^Uses (\S+)$", text, re.M)) <= seen, "Dependency chain differs")
    if not main:
        check(thms == len(roots), "Theorem count differs")
    return dict(declarations=count, theorems=thms, modules=mods, r12=revised, r3=count-revised,
                skipped=0, unsafe=0, partial=0, project_axioms=0)


def full_replay(log, index, thms, status, excluded):
    rows = txt(log).splitlines()
    n = len(excluded)
    check(n == 51 and status["partial"] == 47 and status["unsafe"] == 4,
          "Unexpected compiler companion set")
    check(rows[:2] == [
        "INVENTORY total=%d ordinary=%d helpers=%d incomingNonselfEdges=0" %
          (len(index),status["checked"],n),
        "WITHOUT_HELPERS matched=%d theorems=%d helpersPresent=0" % (status["checked"],len(thms))],
          "Cannot verify replay without compiler helpers")
    check(len(rows) == n + 4, "Unexpected full replay record count")
    restored = set()
    for row in rows[2:-2]:
        tag, name, form, *flags = row.split("\t")
        check(tag == "RESTORED" and name in excluded and name not in restored,
              "Unexpected restored entry " + name)
        expected = "mutualDefnDecl" if index[name][4] == "partial" else "defnDecl"
        check(form == expected and flags == ["exact","typeExpected","declTypeMismatch",
                                            "safeParentAccepted","helperRejected"],
              "Missing kernel control " + name)
        parent = index[name.rsplit(".",1)[0]]
        check(parent[0]=="definition" and parent[4]=="checked", "No checked parent " + name)
        restored.add(name)
    check(restored == excluded, "Missing restored entries")
    check(not any(d in excluded and d!=k for k,v in index.items() for d in v[-1]),
          "Non-self reference to a compiler helper")
    check(rows[-2] == ("CONTROLS badTypes=%d badBodies=%d badSafeReferences=%d "
          "goodSafeReferences=%d wrongRecursiveForm=%d") % (n,n,n,n,status["partial"]),
          "Incorrect negative controls")
    check(rows[-1] == ("FULL_REPLAY_OK declarations=%d partial=%d unsafe=%d skipped=0 "
          "theorems=%d main=%s") % (len(index),status["partial"],status["unsafe"],len(thms),MAIN),
          "Incomplete whole-library replay")


def verify_logs(root, logs, modules, names, verbose=True):
    lake = txt(logs/"Build.log")
    done = re.search(r"Build completed successfully \((\d+) jobs\)\.", lake)
    check(done, "No successful Lake completion")
    built = re.findall(r"\bBuilt (CoulombR(?:12|3)(?:\.[^\s]+)*)\s", lake)
    check(len(built) == len(modules) and set(built) == modules,
          "Clean build does not cover every module exactly once")
    check(not re.search(r"^error:|^warning: CoulombR12|declaration uses .sorry.", lake, re.M),
          "Build contains errors, R12 warnings or a hole")
    base_warn = len(re.findall(r"^warning: CoulombR3/", lake, re.M))
    for n in AUDITS:
        t = txt(logs/OUTPUT[n])
        check(t.strip() and not re.search(r"^error:|^warning:|^.*\.lean:\d+:\d+: (?:error|warning):|"
                                          r"^uncaught exception:|\bsorryAx\b", t, re.M),
              "Lean diagnostic in " + n)
    index = read_index(logs/INDEX)
    check(all(v[1] in modules for v in index.values()), "Unknown module in index")
    import_only = modules - {v[1] for v in index.values()}
    check(import_only == {"CoulombR3", "CoulombR12", "CoulombR3.Section2.Rank"},
          "Unaccounted source module")
    for m in import_only:
        lines = txt(root/(m.replace(".","/")+".lean")).splitlines()
        check(all(not s or s.startswith("import ") for s in lines), "Nonempty unindexed module " + m)
    thms = {n for n,v in index.items() if v[0]=="theorem"}
    check(names <= thms, "Non-theorem in targets")
    status = Counter(v[4] for v in index.values())
    decl = Counter(v[1].split(".")[0] for v in index.values())
    thcounts = Counter(index[n][1].split(".")[0] for n in thms)
    read = re.fullmatch(r"R12 declarations (\d+)\. Imported R3 declarations (\d+)\. Axioms \[([^\]]+)\]",
                        txt(logs/"Axioms.log").strip())
    check(read and (int(read[1]),int(read[2])) == (decl["CoulombR12"],decl["CoulombR3"])
          and set(read[3].split(", ")) == STD, "Unexpected axiom closure")
    nprints = verify_types(root, logs, index, names)
    owners, stats = check_imports(root, logs, index)
    main = verify_closure(logs/"DependencyReplay.log", index, {MAIN}, True, owners)
    all_thm = verify_closure(logs/"AllTheorems.log", index, thms, False)
    full = txt(logs/"Replay.log")
    excluded = {n for n,v in index.items() if v[4] != "checked"}
    aux = re.findall(r"^Compiler auxiliary excluded by Lean\.Replay: (\S+) / (\S+), "
                     r"partial (true|false), unsafe (true|false)$",full,re.M)
    check(len(aux) == len(excluded) and {a[1] for a in aux} == excluded, "Auxiliary list mismatch")
    for m,n,p,u in aux:
        info = index[n]
        check(m == info[1] and (p=="true") == (info[4]=="partial")
              and (u=="true") == (info[4]=="unsafe"), "Different auxiliary " + n)
    replayed = re.findall(r"^Replayed (\S+)$", full, re.M)
    check(len(replayed) == len(names) and set(replayed)==names, "Missing replayed theorem")
    for line in ("Imported project declarations %d, R12 %d, R3 %d." %
                 (len(index),decl["CoulombR12"],decl["CoulombR3"]),
                 "Compiler auxiliaries: partial %d, unsafe %d. Project axioms 0." %
                 (status["partial"],status["unsafe"]),
                 "Replayed every indexed target (%d)." % len(names),
                 "All %d project theorem types and proofs agree after replay." % len(thms),
                 "Kernel replay passed for %d imported project declarations." % status["checked"]):
        check(line in full.splitlines(), "Incomplete full replay: " + line)
    full_replay(logs/"ReplayAll.log", index, thms, status, excluded)
    info = dict(modules=LIBS, jobs=int(done[1]), warnings={"CoulombR3":base_warn,"CoulombR12":0},
                declarations=len(index), declaration_counts=dict(decl), theorems=len(thms),
                theorem_counts=dict(thcounts), replayed=len(index), standard_replay=status["checked"],
                skipped=0, restored=len(excluded),
                auxiliaries={"unsafe":status["unsafe"],"partial":status["partial"]},
                targets=len(names), printed_axiom_checks=nprints, axioms=sorted(STD),
                project_axioms=0, main=main, all_theorems=all_thm, import_comparison=stats)
    if verbose:
        print("Clean build", len(modules), "modules. Project declarations",len(index),
              "theorems",len(thms),"replayed",len(index),"including compiler auxiliaries",len(aux),"skipped 0")
        print("Main theorem dependency closure", main)
        print("Compared manuscript vs full import",stats)
        print("All project theorems dependency closure",all_thm)
        print("Kernel-checked manuscript targets",len(names),"axioms",sorted(STD))
    return info
