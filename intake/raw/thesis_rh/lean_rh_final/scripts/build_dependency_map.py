#!/usr/bin/env python3
"""build_dependency_map.py — import-graph dependency map of lean_rh_final.
Scans every active local Lean library plus its root entry module; classifies imports; counts lines, theorems,
code-position sorries (crude regex, comments stripped), axiom declarations, RH-concluding theorems;
computes transitive import cones of the named closes/doors; writes JSON + Markdown + DOT.
Usage: python3 scripts/build_dependency_map.py [DATE]
"""
import os, re, sys, json, datetime
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATE = sys.argv[1] if len(sys.argv) > 1 else datetime.date.today().isoformat()
TREES = [
    "RiemannHypothesis", "ClassicalRH", "RHClose", "SpherePacking",
    "PrimeNumberTheoremAnd", "Architect",
]
ROOT_MODULES = [f"{tree}.lean" for tree in TREES]
SKIP_DIRS = {".lake", "verification", "lean_clean", "__pycache__"}

def modname(path):
    rel = os.path.relpath(path, ROOT)[:-5]
    return rel.replace(os.sep, ".")

def strip_comments(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        out.append(src[i]); i += 1
    return "".join(out)

mods = {}
for tree in TREES:
    for dp, dns, fs in os.walk(os.path.join(ROOT, tree)):
        dns[:] = [d for d in dns if d not in SKIP_DIRS and not d.startswith(".")]
        for f in fs:
            if not f.endswith(".lean"): continue
            p = os.path.join(dp, f)
            src = open(p, encoding="utf-8", errors="replace").read()
            code = strip_comments(src)
            imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", src, re.M)
            mods[modname(p)] = dict(
                path=os.path.relpath(p, ROOT), lines=src.count("\n") + 1, imports=sorted(set(imports)),
                theorems=len(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s", code, re.M)),
                defs=len(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+|protected\s+)?(?:def|structure|abbrev)\s", code, re.M)),
                sorries=len(re.findall(r"(^\s*sorry\s*$)|(:=\s*sorry\b)|(\bby\s+sorry\b)|(\bexact\s+sorry\b)", code, re.M)),
                axioms=re.findall(r"^\s*axiom\s+([A-Za-z0-9_'.]+)", code, re.M),
                rh_theorems=re.findall(r"^\s*theorem\s+([A-Za-z0-9_'.]+)[^\n]*?(?::\s*RiemannHypothesis\s*:=|→\s*RiemannHypothesis\s*:=|↔\s*RiemannHypothesis\s*:=|RiemannHypothesis\s*↔)", code, re.M),
            )

for f in ROOT_MODULES:
    p = os.path.join(ROOT, f)
    if not os.path.isfile(p):
        continue
    src = open(p, encoding="utf-8", errors="replace").read()
    code = strip_comments(src)
    imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)", src, re.M)
    mods[modname(p)] = dict(
        path=os.path.relpath(p, ROOT), lines=src.count("\n") + 1,
        imports=sorted(set(imports)),
        theorems=len(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:theorem|lemma)\s", code, re.M)),
        defs=len(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:private\s+|protected\s+)?(?:def|structure|abbrev)\s", code, re.M)),
        sorries=len(re.findall(r"(^\s*sorry\s*$)|(:=\s*sorry\b)|(\bby\s+sorry\b)|(\bexact\s+sorry\b)", code, re.M)),
        axioms=re.findall(r"^\s*axiom\s+([A-Za-z0-9_'.]+)", code, re.M),
        rh_theorems=re.findall(r"^\s*theorem\s+([A-Za-z0-9_'.]+)[^\n]*?(?::\s*RiemannHypothesis\s*:=|→\s*RiemannHypothesis\s*:=|↔\s*RiemannHypothesis\s*:=|RiemannHypothesis\s*↔)", code, re.M),
    )

def classify(imp):
    if imp in mods: return "internal"
    if imp.startswith("Mathlib"): return "mathlib"
    if imp.startswith("SpherePacking"): return "corpus"
    if imp.startswith("PrimeNumberTheoremAnd"): return "pnt"
    return "other"

importers = {m: [] for m in mods}
for m, d in mods.items():
    d["imports_by_class"] = {}
    for imp in d["imports"]:
        c = classify(imp); d["imports_by_class"][c] = d["imports_by_class"].get(c, 0) + 1
        if c == "internal": importers[imp].append(m)
for m in mods: mods[m]["importers"] = sorted(importers[m])

def cone(m, seen=None):
    seen = seen if seen is not None else set()
    for imp in mods[m]["imports"]:
        if imp in mods and imp not in seen:
            seen.add(imp); cone(imp, seen)
    return seen

CONES = {
 "RHClose": "RHClose",
 "Closed": "RiemannHypothesis.Closed", "TheSwing": "RiemannHypothesis.TheSwing",
 "TheClose": "RiemannHypothesis.TheClose", "Kappa": "RiemannHypothesis.KappaNoncollapsing",
 "LeeYangBridge": "RiemannHypothesis.LeeYangBridge", "PolyaTransform": "RiemannHypothesis.PolyaTransform",
 "PairCorrKey": "RiemannHypothesis.PairCorrelationKey", "PrimonGas": "RiemannHypothesis.PrimonGasLeeYang",
 "ThetaLeeYang": "RiemannHypothesis.ThetaLeeYang", "BrandtTower": "RiemannHypothesis.BrandtTowerWitness",
 "FiniteBorn": "RiemannHypothesis.FiniteBornPositivity", "Retirement": "RiemannHypothesis.Retirement",
 "ClassicalRH.WeilFromPhysics": "ClassicalRH.WeilFromPhysics", "ClassicalRH.GeometricRH": "ClassicalRH.GeometricRH",
 "Confluence.Transport": "ClassicalRH.Confluence.Transport",
}
cones = {k: (cone(v) | {v}) for k, v in CONES.items() if v in mods}
for m in mods:
    mods[m]["in_cones"] = sorted(k for k, s in cones.items() if m in s)
roots = sorted(m for m in mods if not mods[m]["importers"])
orphans = sorted(m for m in mods if not mods[m]["in_cones"])
summary = dict(
    date=DATE, n_modules=len(mods), total_lines=sum(d["lines"] for d in mods.values()),
    by_tree={t: dict(files=sum(1 for m in mods if m == t or m.startswith(t + ".")), lines=sum(d["lines"] for m, d in mods.items() if m == t or m.startswith(t + ".")))
             for t in ["RHClose", "RiemannHypothesis", "ClassicalRH.Confluence", "ClassicalRH.LeeYang", "ClassicalRH", "SpherePacking", "PrimeNumberTheoremAnd", "Architect"]},
    total_theorems=sum(d["theorems"] for d in mods.values()),
    sorry_census={m: d["sorries"] for m, d in sorted(mods.items()) if d["sorries"]},
    axiom_census={m: d["axioms"] for m, d in sorted(mods.items()) if d["axioms"]},
    rh_theorems={m: d["rh_theorems"] for m, d in sorted(mods.items()) if d["rh_theorems"]},
    cone_sizes={k: len(s) for k, s in cones.items()},
    cone_sorry_files={k: sorted(m for m in s if mods[m]["sorries"]) for k, s in cones.items()},
    cone_axiom_files={k: sorted(m for m in s if mods[m]["axioms"]) for k, s in cones.items()},
    roots=roots, orphans_no_cone=orphans,
)
json.dump(dict(summary=summary, cones={k: sorted(s) for k, s in cones.items()}, modules=mods),
          open(os.path.join(ROOT, f"DEPENDENCY_MAP_{DATE}.json"), "w"), indent=1)

# Markdown
L = [f"# DEPENDENCY MAP — {DATE} (generated by scripts/build_dependency_map.py; import graph only, no build)", ""]
L += [f"Modules: {summary['n_modules']} · lines: {summary['total_lines']} · theorems (regex): {summary['total_theorems']}",
      "Sorry counts are code-position regexes with comments stripped (approximate). Cone membership = transitive import closure; a file in a cone is NOT necessarily on any proof term (see the axiom prints in CLOSE_RECONCILIATION).", ""]
L += ["## Trees", "", "| tree | files | lines |", "|---|---|---|"]
for t, v in summary["by_tree"].items(): L.append(f"| {t} | {v['files']} | {v['lines']} |")
L += ["", "## Cones (transitive imports of the named closes/doors)", "", "| cone | modules | files with sorries in cone | files declaring axioms in cone |", "|---|---|---|---|"]
for k in cones:
    L.append(f"| {k} | {summary['cone_sizes'][k]} | {', '.join(x.split('.')[-1] for x in summary['cone_sorry_files'][k]) or '—'} | {', '.join(x.split('.')[-1] for x in summary['cone_axiom_files'][k]) or '—'} |")
L += ["", "## Axiom declarations", "", "| module | axioms |", "|---|---|"]
for m, a in summary["axiom_census"].items(): L.append(f"| {m} | {', '.join(a)} |")
L += ["", "## Sorry census (code positions)", "", "| module | sorries |", "|---|---|"]
for m, n in summary["sorry_census"].items(): L.append(f"| {m} | {n} |")
L += ["", "## Theorems concluding RiemannHypothesis (or ↔)", "", "| module | theorems |", "|---|---|"]
for m, a in summary["rh_theorems"].items(): L.append(f"| {m} | {', '.join(a)} |")
L += ["", f"## Roots (imported by nothing): {len(roots)}", "", ", ".join(roots), ""]
L += [f"## Modules in NO named cone: {len(orphans)}", "", ", ".join(orphans), ""]
L += ["## Per-module table", "", "| module | lines | thm | imports (int/mathlib/corpus/pnt) | importers | sorries | axioms | cones |", "|---|---|---|---|---|---|---|---|"]
for m, d in sorted(mods.items()):
    c = d["imports_by_class"]
    L.append(f"| {m} | {d['lines']} | {d['theorems']} | {c.get('internal',0)}/{c.get('mathlib',0)}/{c.get('corpus',0)}/{c.get('pnt',0)} | {len(d['importers'])} | {d['sorries'] or ''} | {len(d['axioms']) or ''} | {', '.join(d['in_cones'])} |")
open(os.path.join(ROOT, f"DEPENDENCY_MAP_{DATE}.md"), "w").write("\n".join(L) + "\n")

# DOT (internal edges only)
D = ["digraph deps {", "  rankdir=LR; node [shape=box, fontsize=9];"]
for m, d in mods.items():
    color = "#ffb3b3" if d["sorries"] else ("#ffe0a0" if d["axioms"] else ("#d0e8ff" if "Closed" in d["in_cones"] else ("#e8e8e8" if d["in_cones"] else "#ffffff")))
    D.append(f'  "{m}" [style=filled, fillcolor="{color}"];')
for m, d in mods.items():
    for imp in d["imports"]:
        if imp in mods: D.append(f'  "{imp}" -> "{m}";')
D.append("}")
open(os.path.join(ROOT, f"dependency_graph_{DATE}.dot"), "w").write("\n".join(D) + "\n")
print(json.dumps({k: v for k, v in summary.items() if k not in ("roots", "orphans_no_cone", "rh_theorems")}, indent=1))
print("roots:", len(roots), "| orphans (no cone):", len(orphans))
