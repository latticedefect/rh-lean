# 128_shed_equals_leaves.sage  (2026-09-05)
# Swing C: is the exact-map surgery (receipts 123/123b) the pruning of the LEAVES of the simple 2-isogeny graph of B_2(p)?
# For each prime: leaves L = vertices with exactly one distinct off-diagonal neighbour; shed S from 123/123b.  Report S ⊆ L,
# L ⊆ S, |L|, |S|, and the exceptions.  Also Lemma L check: for every loop-free leaf v with neighbour u, the exact Ollivier
# curvature of the bridge at the Brandt weights equals mu_u(u) = B[u,u]/rowsum(u) (PPL exact).  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
rows = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; rows[int(r["p"])] = r
def kappa_exact(B, i, j, dist, nn):
    deg_i = sum(B[i,k] for k in range(nn)); deg_j = sum(B[j,k] for k in range(nn))
    mu_i = [QQ(B[i,k])/deg_i for k in range(nn)]; mu_j = [QQ(B[j,k])/deg_j for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='PPL'); f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve(); return 1 - QQ(pr.get_objective_value())
res = {}; nS_in_L = 0; nL_in_S = 0; n_eq = 0; n_tot = 0; lemma_ok = 0; lemma_n = 0; exc = []
print("%5s %3s %-18s %-18s %5s %5s %s" % ("p", "H", "shed", "leaves", "S⊆L", "L⊆S", "note"))
for p in sorted(rows):
    r = rows[p]; nn = r["dim"]
    if nn < 3: continue
    B = BrandtModule(p).hecke_matrix(2)
    nbrs = {v: sorted(set(k for k in range(nn) if k != v and (B[v,k] > 0 or B[k,v] > 0))) for v in range(nn)}
    L = sorted(v for v in range(nn) if len(nbrs[v]) == 1); S = sorted(int(v) for v in r["shed"])
    sl = set(S) <= set(L); ls = set(L) <= set(S); n_tot += 1; nS_in_L += sl; nL_in_S += ls; n_eq += (set(S) == set(L))
    note = ""
    if not sl: note += "shed non-leaf %s " % sorted(set(S) - set(L))
    if not ls: note += "leaf kept %s " % sorted(set(L) - set(S))
    if note: exc.append((p, note))
    # Lemma L at the Brandt weights for loop-free leaves
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    if G.is_connected():
        dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
        for v in L:
            if B[v,v] == 0:
                u = nbrs[v][0]; k = kappa_exact(B, u, v, dist, nn); pred = QQ(B[u,u])/sum(B[u,t] for t in range(nn))
                lemma_n += 1; lemma_ok += (k == pred)
    print("%5d %3d %-18s %-18s %5s %5s %s" % (p, nn, S, L, sl, ls, note))
    res[p] = dict(dim=nn, shed=S, leaves=L, shed_in_leaves=bool(sl), leaves_in_shed=bool(ls))
print("\nprimes: %d ; shed ⊆ leaves at %d ; leaves ⊆ shed at %d ; shed = leaves at %d" % (n_tot, nS_in_L, nL_in_S, n_eq))
print("Lemma L (loop-free leaf: bridge kappa = mu_u(u), exact PPL): %d / %d" % (lemma_ok, lemma_n))
print("exceptions:", exc)
json.dump(dict(per_prime={str(k): v for k, v in res.items()}, n=n_tot, shed_in_leaves=nS_in_L, leaves_in_shed=nL_in_S, equal=n_eq, lemmaL=[lemma_ok, lemma_n], exceptions=exc),
          open(os.path.join(OUT, "128_shed_equals_leaves.json"), "w"), indent=1, default=int)
