"""
14_brandt_graph_bridges_loops_cycle_rank.sage — 2026-07-10

Undirected graph structure of B_2(167) as a multigraph: self-loops,
multi-edges, bridges, 2-edge-connected blocks, cycle ranks.

Convention: support multigraph on the 15 vertices, undirected edge (i,j)
with multiplicity max(B[i,j], B[j,i]) for i < j; diagonal entries counted
as loops with their Brandt weight. Simple support graph = same edges with
multiplicity 1. Bridges of the multigraph = bridges of the simple support
graph whose multiplicity is 1.

Output: _out/14_brandt_graph_bridges_loops_cycle_rank.{txt,json}
"""
import json, os

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()

row_sums = [int(sum(B.row(i))) for i in range(n)]
diagonal = [int(B[i, i]) for i in range(n)]
loop_vertices = {i: d for i, d in enumerate(diagonal) if d > 0}

mult = {}
for i in range(n):
    for j in range(i + 1, n):
        m = int(max(B[i, j], B[j, i]))
        if m > 0:
            mult[(i, j)] = m

Gs = Graph(list(mult.keys()))
simple_bridges = [tuple(sorted(e)) for e in Gs.bridges(labels=False)]
multi_bridges = [e for e in simple_bridges if mult[e] == 1]

E_support = len(mult)
E_mult = sum(mult.values())
n_loops = sum(diagonal)

cycle_rank_support = int(E_support - n + 1)
cycle_rank_mult = int(E_mult - n + 1)
cycle_rank_mult_loops = int(cycle_rank_mult + n_loops)

# neighborhoods of the bridge endpoints
bridge_neighborhoods = {}
for e in multi_bridges:
    for v in e:
        bridge_neighborhoods[int(v)] = {
            "row": [int(x) for x in B.row(v)],
            "col": [int(B[i, v]) for i in range(n)],
        }

# block after deleting each multigraph-bridge pendant side:
# here remove vertex 12 and its bridge, re-run bridge check on the rest
mult_block = {e: m for e, m in mult.items() if 12 not in e}
Gb = Graph(list(mult_block.keys()))
block_bridges = [tuple(sorted(e)) for e in Gb.bridges(labels=False)
                 if mult_block[tuple(sorted(e))] == 1]

lines = []
lines.append("B_2(167) undirected multigraph structure")
lines.append("vertices                 : %d" % n)
lines.append("row sums                 : %s" % sorted(set(row_sums)))
lines.append("diagonal (loops)         : %s" % diagonal)
lines.append("loop vertices {v: w}     : %s" % loop_vertices)
lines.append("loop weight sum          : %d" % n_loops)
lines.append("support edges            : %d" % E_support)
lines.append("edges with multiplicity  : %d" % E_mult)
lines.append("multi-edges {(i,j): m}   : %s" % {e: m for e, m in mult.items() if m > 1})
lines.append("connected                : %s" % Gs.is_connected())
lines.append("simple-graph bridges     : %s" % simple_bridges)
lines.append("multigraph bridges       : %s" % multi_bridges)
lines.append("row 9                    : %s" % [int(x) for x in B.row(9)])
lines.append("row 12                   : %s" % [int(x) for x in B.row(12)])
lines.append("block minus v12: V=%d E(mult)=%d bridges=%s"
             % (Gb.order(), sum(mult_block.values()), block_bridges))
lines.append("cycle rank (support)     : E-V+1 = %d" % cycle_rank_support)
lines.append("cycle rank (mult)        : E-V+1 = %d" % cycle_rank_mult)
lines.append("cycle rank (mult+loops)  : %d" % cycle_rank_mult_loops)

out = "\n".join(lines)
print(out)

outdir = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(outdir, exist_ok=True)
base = os.path.join(outdir, "14_brandt_graph_bridges_loops_cycle_rank")
with open(base + ".txt", "w") as f:
    f.write(out + "\n")
with open(base + ".json", "w") as f:
    json.dump({
        "vertices": int(n),
        "row_sums": row_sums,
        "diagonal": diagonal,
        "loop_vertices": {str(k): v for k, v in loop_vertices.items()},
        "loop_weight_sum": n_loops,
        "support_edges": E_support,
        "edges_with_multiplicity": E_mult,
        "multi_edges": {"%d,%d" % e: m for e, m in mult.items() if m > 1},
        "connected": bool(Gs.is_connected()),
        "simple_graph_bridges": [list(map(int, e)) for e in simple_bridges],
        "multigraph_bridges": [list(map(int, e)) for e in multi_bridges],
        "bridge_neighborhoods": bridge_neighborhoods,
        "block_minus_v12": {
            "vertices": int(Gb.order()),
            "edges_with_multiplicity": int(sum(mult_block.values())),
            "multigraph_bridges": [list(map(int, e)) for e in block_bridges],
        },
        "cycle_rank_support": cycle_rank_support,
        "cycle_rank_mult": cycle_rank_mult,
        "cycle_rank_mult_plus_loops": cycle_rank_mult_loops,
    }, f, indent=2)
