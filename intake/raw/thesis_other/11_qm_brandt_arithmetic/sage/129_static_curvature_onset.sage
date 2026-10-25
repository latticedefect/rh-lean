# 129_static_curvature_onset.sage  (2026-09-05)
# Is the flow's curvature onset at p = 107 (receipt 128b) already a STATIC property of the isogeny graph?  For every prime 5 <= p < 200:
# exact Ollivier curvatures (PPL) of all edges at the Brandt weights and at uniform weights; the number of negative edges, the most
# negative value, the min over the 2-core edges, and the girth of the simple graph.  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
def kappa_exact(W, i, j, dist, nn):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    mu_i = [QQ(W[i,k])/deg_i for k in range(nn)]; mu_j = [QQ(W[j,k])/deg_j for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='PPL'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve(); return 1 - QQ(pr.get_objective_value())/dist[(i,j)]
fx = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; fx[int(r["p"])] = r
print("%5s %3s %6s %8s %9s %9s %6s %9s" % ("p", "H", "edges", "n_neg", "min_k", "min_uni", "girth", "kappa*"))
res = {}
for p in prime_range(5, 200):
    B = BrandtModule(p).hecke_matrix(2); nn = B.nrows()
    if nn < 3: continue
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    if not G.is_connected(): continue
    edges = sorted(G.edges(labels=False)); dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
    Wq = Matrix(QQ, B); Wu = copy(Wq)
    for i in range(nn):
        for j in range(nn):
            if i != j and (B[i,j] > 0 or B[j,i] > 0): Wu[i,j] = 1
    ks = [kappa_exact(Wq, i, j, dist, nn) for (i, j) in edges]; ku = [kappa_exact(Wu, i, j, dist, nn) for (i, j) in edges]
    g = G.girth(); kst = fx[p]["kappa_min"] if p in fx and fx[p]["kappa_min"] is not None else float('nan')
    nneg = sum(1 for k in ks if k < 0)
    print("%5d %3d %6d %8d %9s %9s %6s %9.4f" % (p, nn, len(edges), nneg, min(ks), min(ku), g, kst))
    res[int(p)] = dict(H=int(nn), edges=len(edges), n_neg=nneg, min_kappa=str(min(ks)), min_uniform=str(min(ku)), girth=int(g) if g != Infinity else None, kappa_star=float(kst))
first_neg = min(p for p in res if res[p]["n_neg"] > 0)
first_curved_fixed = min(p for p in res if res[p]["kappa_star"] < -1e-3)
print("\nfirst prime with a negatively curved edge at the Brandt weights: %d ; first prime with a negatively curved fixed point: %d" % (first_neg, first_curved_fixed))
print("primes with negative edges but a flat fixed point:", [p for p in res if res[p]["n_neg"] > 0 and abs(res[p]["kappa_star"]) < 1e-3])
json.dump(dict(per_prime=res, first_negative_edge=first_neg, first_curved_fixed_point=first_curved_fixed), open(os.path.join(OUT, "129_static_curvature_onset.json"), "w"), indent=1, default=str)
