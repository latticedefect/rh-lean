#!/usr/bin/env python3
"""Query the SpherePacking dependency map (PACKING_DEPENDENCY_MAP.json).

Usage:
  query_dependency_map.py imports <Module>     # what Module imports
  query_dependency_map.py importers <Module>   # what imports Module
  query_dependency_map.py find <substring>     # modules whose name matches
  query_dependency_map.py upstream <Module>    # transitive imports (in-package)
  query_dependency_map.py downstream <Module>  # transitive importers
Module names may be any unique substring (e.g. "R2AdjointFixed").
"""
import json
import os
import sys

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MAP = os.path.join(BASE, "lean_rh_v428", "PACKING_DEPENDENCY_MAP.json")

with open(MAP) as f:
    m = json.load(f)
graph = m["graph"]
rev = m["reverse"]


def resolve(name):
    hits = [k for k in graph if name in k]
    if len(hits) == 1:
        return hits[0]
    exact = [k for k in hits if k.endswith("." + name) or k == name]
    if len(exact) == 1:
        return exact[0]
    print("ambiguous (%d): %s" % (len(hits), hits[:10]))
    sys.exit(1)


def closure(start, adj):
    seen, stack = set(), [start]
    while stack:
        cur = stack.pop()
        for nxt in adj.get(cur, []):
            if nxt in graph and nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return sorted(seen)


cmd, arg = sys.argv[1], sys.argv[2]
if cmd == "find":
    for k in sorted(graph):
        if arg.lower() in k.lower():
            print(k)
elif cmd == "imports":
    mod = resolve(arg)
    print(mod, "imports:")
    for i in graph[mod]:
        print("  ", i, "" if i in graph else "(external)")
elif cmd == "importers":
    mod = resolve(arg)
    print(mod, "imported by:")
    for i in rev.get(mod, []):
        print("  ", i)
elif cmd == "upstream":
    mod = resolve(arg)
    up = closure(mod, graph)
    print("%s: %d in-package upstream modules" % (mod, len(up)))
    for i in up:
        print("  ", i)
elif cmd == "downstream":
    mod = resolve(arg)
    down = closure(mod, rev)
    print("%s: %d downstream modules" % (mod, len(down)))
    for i in down:
        print("  ", i)
