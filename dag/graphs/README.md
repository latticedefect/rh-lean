# dag/graphs — rendered dependency graphs

Generated pictures, each from a named source; regenerate rather than edit.

| file | what | generated from |
|---|---|---|
| `dag.dot` / `dag.svg` | the repository's own DAG as it stands on main (sealed nodes, open leaves) | `scripts/dag-dot.py` over the `Theorems/` and `Solutions/` files and the `sealed/*` tags; rerun after every unit, then `dot -Tsvg dag/graphs/dag.dot -o dag/graphs/dag.svg` |
| `brandt_bridge_modules.dot` / `.svg` | module-level dependency graph of `intake/raw/brandt_bridge` (32 modules, 812 declarations), coloured by planned unit | Stage 1 (`scripts/extract_decl_graph.lean`) over the built source, 2026-10-25 |
| `unit2_brandt_forward.dot` / `.svg` | declaration-level subgraph reachable from the unit 2 endpoint `brandt_rows_zeroFree_iff` | the same Stage 1 graph |
| `connections.dot` / `.svg` / `connections.md` | the connections between the pieces (LIVE_PROOF.md §7.14's 47 rows plus the 2026-10-25 receipts), typed: proved / measured / derivation / negative / sorry; restatements hatched; sealed objects outlined; the one missing edge thick red | `scripts/connections-dot.py`, hand-typed from §7.14 on 2026-10-26; redraw when §7.14 or §8 changes |

The blueprint's own dependency graph of frozen nodes is built by `scripts/blueprint.sh` into `blueprint/web/dep_graph_document.html`.
