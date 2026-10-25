#!/usr/bin/env python3
"""Render the complete declaration-level RHClose dependency graph from TSV."""

from __future__ import annotations

import collections
import csv
import json
import pathlib
import sys


def esc(value: str) -> str:
    return value.replace("\\", "\\\\").replace('"', '\\"')


tsv = pathlib.Path(sys.argv[1])
stem = pathlib.Path(sys.argv[2])
rows = {}
with tsv.open(encoding="utf-8") as handle:
    for row in csv.DictReader(handle, delimiter="\t"):
        rows[row["name"]] = row

names = set(rows)
proof_edges = set()
type_edges = set()
for name, row in rows.items():
    for dep in filter(None, row["proofDeps"].split(";")):
        if dep in names and dep != name:
            proof_edges.add((name, dep))
    for dep in filter(None, row["typeDeps"].split(";")):
        if dep in names and dep != name:
            type_edges.add((name, dep))

terminals = sorted(
    n for n, row in rows.items()
    if row["isRHTerminal"] == "true" and row["kind"] == "theorem"
)


def closure(root: str, edges: set[tuple[str, str]]) -> set[str]:
    children = collections.defaultdict(list)
    for source, target in edges:
        children[source].append(target)
    seen = set()
    stack = [root]
    while stack:
        node = stack.pop()
        if node in seen:
            continue
        seen.add(node)
        stack.extend(children[node])
    return seen


proof_closures = {root: closure(root, proof_edges) for root in terminals}
all_edges = proof_edges | type_edges
terminal_cone = set().union(*(closure(root, all_edges) for root in terminals)) if terminals else set()

payload = {
    "declarations": rows,
    "proofEdges": sorted(proof_edges),
    "typeEdges": sorted(type_edges),
    "rhTerminals": terminals,
    "terminalProofClosures": {k: sorted(v) for k, v in proof_closures.items()},
}
stem.with_suffix(".json").write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")


def write_dot(path: pathlib.Path, selected: set[str], include_type: bool) -> None:
    lines = ["digraph RHCloseDeclarations {", "  rankdir=LR;", "  graph [overlap=false, splines=true];", "  node [shape=box, fontsize=7];"]
    for name in sorted(selected):
        row = rows[name]
        if name in terminals:
            color = "#ffb3b3"
        elif row["usesSorry"] == "true":
            color = "#ffd6a5"
        elif row["kind"] == "theorem":
            color = "#d9edf7"
        elif row["kind"] in {"structure", "inductive"}:
            color = "#e8d7ff"
        else:
            color = "#f2f2f2"
        label = name.removeprefix("RHClose.")
        lines.append(f'  "{esc(name)}" [label="{esc(label)}", style=filled, fillcolor="{color}"];')
    for source, target in sorted(proof_edges):
        if source in selected and target in selected:
            lines.append(f'  "{esc(source)}" -> "{esc(target)}" [color="#202020"];')
    if include_type:
        for source, target in sorted(type_edges - proof_edges):
            if source in selected and target in selected:
                lines.append(f'  "{esc(source)}" -> "{esc(target)}" [color="#4f81bd", style=dashed];')
    lines.append("}")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


write_dot(stem.with_name(stem.name + "_all").with_suffix(".dot"), names, True)
write_dot(stem.with_name(stem.name + "_rh_terminal_cone").with_suffix(".dot"), terminal_cone, True)

module_counts = collections.Counter(row["module"] for row in rows.values())
used_by_any_terminal = set().union(*proof_closures.values()) if proof_closures else set()
orphaned = names - used_by_any_terminal

md = [
    "# RHClose complete declaration dependency graph",
    "",
    "This graph comes from Lean's elaborated environment, not source-text import guesses.",
    "Solid edges are proof/body dependencies; dashed blue edges are type dependencies.",
    "",
    f"- Declarations: {len(names)}",
    f"- Proof/body edges: {len(proof_edges)}",
    f"- Type edges: {len(type_edges)}",
    f"- Theorems whose types mention `RiemannHypothesis`: {len(terminals)}",
    f"- Declarations on at least one such theorem's proof-body closure: {len(used_by_any_terminal)}",
    f"- Declarations outside every such proof-body closure: {len(orphaned)}",
    "",
    "## RH terminal theorems",
    "",
    "| theorem | module | proof-body closure | uses sorry directly |",
    "|---|---|---:|---|",
]
for root in terminals:
    row = rows[root]
    md.append(f"| `{root}` | `{row['module']}` | {len(proof_closures[root])} | {row['usesSorry']} |")
md += ["", "## Largest modules by declarations", "", "| module | declarations |", "|---|---:|"]
for module, count in module_counts.most_common(40):
    md.append(f"| `{module}` | {count} |")
md += [
    "",
    "## Generated artifacts",
    "",
    f"- `{stem.with_suffix('.json').name}`: exact declaration inventory and edges",
    f"- `{stem.name}_all.dot`: complete declaration graph",
    f"- `{stem.name}_rh_terminal_cone.dot`: all RH-terminal type/proof cones",
]
stem.with_suffix(".md").write_text("\n".join(md) + "\n", encoding="utf-8")

print(json.dumps({
    "declarations": len(names),
    "proof_edges": len(proof_edges),
    "type_edges": len(type_edges),
    "rh_terminals": len(terminals),
    "on_any_terminal_proof_closure": len(used_by_any_terminal),
    "outside_all_terminal_proof_closures": len(orphaned),
}, indent=2))
