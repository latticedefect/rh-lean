#!/usr/bin/env python3
"""Build FINAL_DEPENDENCY_MAP.json for lean_rh_final (schema mirrors 428's map).

Scans lean_rh_final/RiemannHypothesis{,.lean} imports; classifies edges
(internal / corpus=SpherePacking / mathlib / other); computes the ROOT PATH
(transitive imports of RiemannHypothesis.Close, where riemann_hypothesis
lives) vs modules wired in the umbrella but off the root's path; records
per-module lines, sorry tokens, and direct corpus welds.
"""
import json, os, re, sys

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FINAL = os.path.join(BASE, "lean_rh_final")
SRC = os.path.join(FINAL, "RiemannHypothesis")

mods = {}
def scan(path, name):
    txt = open(path).read()
    imps = re.findall(r"^import\s+([\w.]+)", txt, re.M)
    lines = txt.count("\n") + 1
    sorries = len(re.findall(r"^\s*sorry\b|:=\s*by\s+sorry\b|\bsorry\s*$", txt, re.M))
    mods[name] = {"lines": lines, "imports": imps, "sorries": sorries}

for f in sorted(os.listdir(SRC)):
    if f.endswith(".lean"):
        scan(os.path.join(SRC, f), "RiemannHypothesis." + f[:-5])
scan(os.path.join(FINAL, "RiemannHypothesis.lean"), "RiemannHypothesis")

def classify(i):
    if i.startswith("RiemannHypothesis"): return "internal"
    if i.startswith("SpherePacking"): return "corpus"
    if i.startswith("Mathlib"): return "mathlib"
    return "other"

graph, corpus_edges, edge_counts = {}, {}, {"internal":0,"corpus":0,"mathlib":0,"other":0}
for name, d in mods.items():
    graph[name] = [i for i in d["imports"] if classify(i) == "internal"]
    ce = [i for i in d["imports"] if classify(i) == "corpus"]
    if ce: corpus_edges[name] = ce
    for i in d["imports"]: edge_counts[classify(i)] += 1

def closure(start):
    seen, stack = set(), [start]
    while stack:
        cur = stack.pop()
        for nxt in graph.get(cur, []):
            if nxt in mods and nxt not in seen:
                seen.add(nxt); stack.append(nxt)
    return seen

ROOT = "RiemannHypothesis.Close"
root_path = sorted(closure(ROOT) | {ROOT})
umbrella = sorted(set(graph.get("RiemannHypothesis", [])))
off_path = sorted(set(umbrella) - set(root_path))

out = {
    "schema": 1, "root": ROOT,
    "n_modules": len(mods) - 1,
    "total_lines": sum(d["lines"] for n, d in mods.items() if n != "RiemannHypothesis"),
    "edge_classes": edge_counts,
    "root_path": root_path,
    "wired_off_root_path": off_path,
    "corpus_edges": corpus_edges,
    "modules": {n: {"lines": d["lines"], "sorries": d["sorries"],
                    "internal_imports": graph[n]} for n, d in sorted(mods.items())},
}
dst = os.path.join(FINAL, "FINAL_DEPENDENCY_MAP.json")
json.dump(out, open(dst, "w"), indent=1)
print("wrote", dst)
print("modules:", out["n_modules"], " lines:", out["total_lines"])
print("edges:", edge_counts)
print()
print("ROOT PATH (what riemann_hypothesis stands on), %d modules:" % len(root_path))
for n in root_path:
    d = mods[n]
    print("  %-38s %5d ll  %s%s" % (n.replace("RiemannHypothesis.",""), d["lines"],
        "sorry x%d" % d["sorries"] if d["sorries"] else "clean",
        "  corpus:" + ",".join(x.split(".")[-1] for x in corpus_edges.get(n, [])) if n in corpus_edges else ""))
print()
print("WIRED BUT OFF THE ROOT PATH, %d modules:" % len(off_path))
for n in off_path:
    d = mods[n]
    print("  %-38s %5d ll  %s%s" % (n.replace("RiemannHypothesis.",""), d["lines"],
        "sorry x%d" % d["sorries"] if d["sorries"] else "clean",
        "  corpus:" + ",".join(x.split(".")[-1] for x in corpus_edges.get(n, [])) if n in corpus_edges else ""))
