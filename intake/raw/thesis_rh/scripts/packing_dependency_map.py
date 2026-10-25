#!/usr/bin/env python3
"""Dependency map v2 — SpherePacking package + our ClassicalRH tree.

Rigor upgrades over v1:
  * comment-stripped parsing (line comments -- and block comments /- -/
    removed before scanning), so no false edges from commented imports;
  * BOTH trees mapped: the vendored SpherePacking package AND
    lean_rh_v428/ClassicalRH, with cross-edges (ours -> theirs) visible;
  * every edge classified: internal / cross / mathlib / lean-core / other;
  * dangling detection (imports that LOOK internal but resolve nowhere);
  * cycle check (Lean forbids import cycles; any hit = a scanner bug);
  * package root module (SpherePacking.lean) included (missed by v1).
Writes lean_rh_v428/PACKING_DEPENDENCY_MAP.json (schema v2) and prints
a validation summary. Usage: python3 scripts/packing_dependency_map.py
"""
import json
import os
import re
import sys
from collections import defaultdict

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREE = os.path.join(BASE, "lean_rh_v428")
PKG_ROOT = os.path.join(TREE, ".lake", "packages", "SpherePacking")
ROOTS = [
    ("SpherePacking", os.path.join(PKG_ROOT, "SpherePacking"), "package"),
    ("SpherePacking", os.path.join(PKG_ROOT, "SpherePacking.lean"), "package"),
    ("ClassicalRH", os.path.join(TREE, "ClassicalRH"), "ours"),
    ("ClassicalRH", os.path.join(TREE, "ClassicalRH.lean"), "ours"),
]
OUT = os.path.join(TREE, "PACKING_DEPENDENCY_MAP.json")

IMP = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.À-￿]+)")
LINE_COMMENT = re.compile(r"--.*$")


def strip_comments(text):
    # remove nested block comments /- ... -/, then line comments
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "\n".join(LINE_COMMENT.sub("", ln) for ln in
                     "".join(out).splitlines())


def module_name(path, root_dir, root_name):
    if path == root_dir:  # single-file root module
        return root_name
    rel = os.path.relpath(path, os.path.dirname(root_dir))
    return rel[:-5].replace(os.sep, ".")


graph, lines_per, tree_of = {}, {}, {}
for root_name, root_path, tag in ROOTS:
    files = []
    if os.path.isfile(root_path):
        files = [root_path]
        base_dir = root_path
    elif os.path.isdir(root_path):
        for r, _d, fs in os.walk(root_path):
            files += [os.path.join(r, f) for f in fs if f.endswith(".lean")]
        base_dir = root_path
    for path in files:
        if os.path.isfile(root_path):
            mod = root_name
        else:
            rel = os.path.relpath(path, os.path.dirname(base_dir))
            mod = rel[:-5].replace(os.sep, ".")
        with open(path, encoding="utf-8", errors="ignore") as f:
            raw = f.read()
        text = strip_comments(raw)
        lines_per[mod] = raw.count("\n") + 1
        imps = []
        for ln in text.splitlines():
            m = IMP.match(ln)
            if m:
                imps.append(m.group(1))
        graph[mod] = sorted(set(imps))
        tree_of[mod] = tag


def classify(target, source):
    if target in graph:
        if tree_of[target] != tree_of.get(source):
            return "cross"
        return "internal"
    if target.startswith("Mathlib"):
        return "mathlib"
    if target.startswith(("Lean", "Init", "Std", "Batteries", "Aesop",
                          "Qq", "Plausible", "ProofWidgets", "ImportGraph",
                          "LeanSearchClient")):
        return "lean-core-or-dep"
    if target.startswith(("SpherePacking", "ClassicalRH")):
        return "DANGLING-INTERNAL"
    return "other"


edges_class = defaultdict(int)
dangling = []
rev = defaultdict(list)
for mod, imps in graph.items():
    for i in imps:
        c = classify(i, mod)
        edges_class[c] += 1
        if c == "DANGLING-INTERNAL":
            dangling.append((mod, i))
        if i in graph:
            rev[i].append(mod)

# cycle check (DFS with colors)
WHITE, GRAY, BLACK = 0, 1, 2
color = {m: WHITE for m in graph}
cycles = []


def dfs(u, stack):
    color[u] = GRAY
    for v in graph[u]:
        if v not in graph:
            continue
        if color[v] == GRAY:
            cycles.append(stack + [v])
        elif color[v] == WHITE:
            dfs(v, stack + [v])
    color[u] = BLACK


sys.setrecursionlimit(20000)
for m in graph:
    if color[m] == WHITE:
        dfs(m, [m])

subtree = defaultdict(lambda: {"files": 0, "lines": 0})
for mod, nl in lines_per.items():
    parts = mod.split(".")
    key = ".".join(parts[:2]) if len(parts) > 1 else parts[0]
    subtree[key]["files"] += 1
    subtree[key]["lines"] += nl

cross_edges = sorted((m, i) for m, imps in graph.items() for i in imps
                     if i in graph and tree_of[i] != tree_of[m])

payload = {
    "schema": 2,
    "n_modules": len(graph),
    "total_lines": sum(lines_per.values()),
    "trees": {t: sum(1 for m in graph if tree_of[m] == t)
              for t in ("package", "ours")},
    "edge_classes": dict(edges_class),
    "cross_edges_ours_to_package": [e for e in cross_edges
                                    if tree_of[e[0]] == "ours"],
    "dangling_internal": dangling,
    "cycles": cycles,
    "subtrees": {k: dict(v) for k, v in sorted(subtree.items())},
    "graph": graph,
    "reverse": {k: sorted(v) for k, v in sorted(rev.items())},
    "tree_of": tree_of,
}
with open(OUT, "w") as f:
    json.dump(payload, f, indent=1)

print("modules: %d (package %d, ours %d)  lines: %d"
      % (len(graph), payload["trees"]["package"], payload["trees"]["ours"],
         payload["total_lines"]))
print("edges:", dict(edges_class))
print("dangling internal imports: %d %s"
      % (len(dangling), dangling[:5]))
print("cycles: %d" % len(cycles))
print("ours->package cross edges: %d"
      % len(payload["cross_edges_ours_to_package"]))
for e in payload["cross_edges_ours_to_package"][:10]:
    print("   ", e[0], "->", e[1])
print("saved -> %s" % os.path.relpath(OUT, BASE))
