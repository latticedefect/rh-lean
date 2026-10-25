# 131_non_leaf_sheds.sage  (2026-09-05)
# The second shedding mechanism: at 15 primes the exact-map surgery sheds vertices that are not leaves of the simple 2-isogeny graph.
# For each such vertex: degree in the simple graph, its CM discriminants (receipt 123c fingerprint), whether it is adjacent to a shed
# leaf, whether its CM order is a conductor-2/3 order over a shed leaf's ring (D = f^2 D0, D0 in {-3,-4,-7}), and whether the shed set
# is a connected pendant block (leaf + partners) attached to the core by one edge.  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
ident = {}
for l in open(os.path.join(OUT, "123c_cm_identification_of_exact_shed.jsonl")):
    r = json.loads(l)["row"]; ident[int(r["p"])] = r
fx = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; fx[int(r["p"])] = r
def fundamental(D):
    D = ZZ(D); K = QuadraticField(D); D0 = K.discriminant(); f = ZZ(sqrt(D // D0)); return int(D0), int(f)
tot = 0; explained = 0; rows = []
print("%5s %4s %4s %-14s %-22s %s" % ("p", "v", "deg", "CM D (D0,f)", "adjacent shed leaf?", "note"))
for p in sorted(fx):
    r = fx[p]; nn = r["dim"]; S = sorted(int(v) for v in r["shed"])
    if not S or nn < 3: continue
    B = BrandtModule(p).hecke_matrix(2)
    nbrs = {v: sorted(set(k for k in range(nn) if k != v and (B[v,k] > 0 or B[k,v] > 0))) for v in range(nn)}
    leaves = [v for v in range(nn) if len(nbrs[v]) == 1]; shed_leaves = [v for v in S if v in leaves]
    Dv = {int(x[0]): [int(D) for D in x[3]] for x in ident[p]["shed_ident"]} if p in ident else {}
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    Ssub = G.subgraph(S); n_comp = len(Ssub.connected_components()); cut = sum(1 for e in G.edges(labels=False) if (e[0] in S) != (e[1] in S))
    for v in S:
        if v in leaves: continue
        tot += 1; Ds = Dv.get(v, []); adj_leaf = [u for u in nbrs[v] if u in shed_leaves]
        conds = [(fundamental(D)) for D in Ds]; partner = any(f > 1 and D0 in (-3, -4, -7) for D0, f in conds)
        partner_adj = any(f > 1 and D0 in (-3, -4, -7) and any(D0 in Dv.get(u, []) for u in adj_leaf) for D0, f in conds)
        note = "conductor-%s order over a shed %s leaf, adjacent" % (",".join(str(f) for D0, f in conds if f > 1), [D0 for D0, f in conds if f > 1]) if partner_adj else ("conductor order, not adjacent to its leaf" if partner else "")
        explained += partner_adj
        rows.append(dict(p=int(p), v=int(v), deg=len(nbrs[v]), D=Ds, conductors=conds, adj_shed_leaf=adj_leaf, partner_adjacent=bool(partner_adj), shed_components=n_comp, cut_edges=cut))
        print("%5d %4d %4d %-14s %-22s %s   [shed set: %d component(s), %d cut edge(s)]" % (p, v, len(nbrs[v]), Ds, adj_leaf, note, n_comp, cut))
print("\nnon-leaf shed vertices: %d ; explained as conductor-2/3 partner adjacent to its shed leaf: %d" % (tot, explained))
print("shed sets forming ONE pendant block with ONE cut edge:", sorted(set(r["p"] for r in rows if r["shed_components"] == 1 and r["cut_edges"] == 1)))
json.dump(rows, open(os.path.join(OUT, "131_non_leaf_sheds.json"), "w"), indent=1, default=int)
