# 122_exact_curvatures_and_fixed_point_lemmas.sage  (2026-09-05)
# Toward a proof of the attractor property of the Ollivier-Ricci surgery on B_2(167) (receipts 94, 121, 121b).
#   Lemma A (fixed points): W is a fixed point of the normalised flow  w_e <- s * w_e (1 - dt kappa_e)  iff kappa_e is constant
#            on all edges with w_e > 0.   (Algebra: s(1 - dt kappa_e) = 1 for every live e.)
#   Lemma B (ratio): if kappa_e >= k0 > 0 and kappa_f <= 0 for all steps, then (w_e/w_f)_n <= (1 - dt k0)^n (w_e/w_f)_0 -> 0.
#   Theorem C (exact, computer-assisted): the Ollivier curvatures of all edges at (a) Brandt weights, (b) uniform weights,
#            (c) self-loops removed, computed with an EXACT rational LP (solver PPL) on the unweighted graph distance.
# Also: numerical check of Lemma A on the flow's terminal weights (GLPK floats): curvature spread on the live edges.
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out"); os.makedirs(OUT, exist_ok=True)
B = BrandtModule(167).hecke_matrix(2); nn = B.nrows()
G = Graph(nn)
for i in range(nn):
    for j in range(i+1, nn):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
edges_list = sorted(G.edges(labels=False))
dist = {(i,j): (G.distance(i,j) if i != j else 0) for i in range(nn) for j in range(nn)}
DEAD = [(0,1), (2,11), (7,8), (9,12)]

def kappa_exact(W, i, j):
    deg_i = sum(W[i,k] for k in range(nn)); deg_j = sum(W[j,k] for k in range(nn))
    mu_i = [QQ(W[i,k])/QQ(deg_i) for k in range(nn)]; mu_j = [QQ(W[j,k])/QQ(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='PPL')
    f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b]*dist[(a,b)] for a in range(nn) for b in range(nn) if mu_i[a] > 0 and mu_j[b] > 0))
    for a in range(nn):
        if mu_i[a] > 0: pr.add_constraint(sum(f[a,b] for b in range(nn) if mu_j[b] > 0) == mu_i[a])
    for b in range(nn):
        if mu_j[b] > 0: pr.add_constraint(sum(f[a,b] for a in range(nn) if mu_i[a] > 0) == mu_j[b])
    pr.solve()
    return 1 - QQ(pr.get_objective_value())/dist[(i,j)]

weightings = {}
weightings["brandt"] = copy(Matrix(QQ, B))
Wu = copy(Matrix(QQ, B))
for i in range(nn):
    for j in range(nn):
        if i != j and (B[i,j] > 0 or B[j,i] > 0): Wu[i,j] = 1
weightings["uniform"] = Wu
Wn = copy(Matrix(QQ, B))
for i in range(nn): Wn[i,i] = 0
weightings["no_selfloops"] = Wn
rec = {"edges": [list(e) for e in edges_list], "dead": [list(e) for e in DEAD], "curvatures": {}}
for name, W in weightings.items():
    ks = {e: kappa_exact(W, e[0], e[1]) for e in edges_list}
    rec["curvatures"][name] = {"%d-%d" % e: str(ks[e]) for e in edges_list}
    pos = [e for e in edges_list if ks[e] > 0]; zero = [e for e in edges_list if ks[e] == 0]; neg = [e for e in edges_list if ks[e] < 0]
    srt = sorted(edges_list, key=lambda e: -ks[e])
    print("=== weighting: %s ===" % name)
    print("  sorted by curvature (exact rationals):")
    for e in srt: print("    %-8s kappa = %-8s %s" % (e, ks[e], "DEAD" if e in DEAD else ""))
    print("  kappa > 0:", pos, "; = 0:", zero, "; < 0: %d edges" % len(neg))
    print("  dead edges are exactly the kappa > 0 edges:", set(pos) == set(DEAD), "; dead edges are the top-4 by curvature:", set(srt[:4]) == set(DEAD))
    print("  max kappa among survivors:", max(ks[e] for e in edges_list if e not in DEAD), "; min kappa among dead:", min(ks[e] for e in DEAD))
    rec["curvatures"][name + "_summary"] = {"positive": [list(e) for e in pos], "zero": [list(e) for e in zero], "n_negative": len(neg),
        "dead_eq_positive": bool(set(pos) == set(DEAD)), "dead_top4": bool(set(srt[:4]) == set(DEAD)),
        "max_survivor": str(max(ks[e] for e in edges_list if e not in DEAD)), "min_dead": str(min(ks[e] for e in DEAD))}
# Lemma A numerical check on the terminal weights of the baseline flow (GLPK floats, same flow as 94/121)
def ollivier_curvature(W_mat, i, j, dist_cache):
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0: return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn)); deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]
    pr = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = pr.new_variable(real=True, nonnegative=True)
    pr.set_objective(sum(f[a,b] * dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn): pr.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn): pr.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        pr.solve(); return 1.0 - pr.get_objective_value() / d_ij
    except Exception:
        return 0.0
# graph automorphisms: can (7,8) be moved to (7,13) or (8,13)?
A = G.automorphism_group(); print("\n=== graph automorphism group of B_2(167)'s 2-isogeny graph: order", A.order(), "===")
orb_78 = set(tuple(sorted((g(7+1)-1, g(8+1)-1))) for g in A) if A.order() > 1 else {(7,8)}
print("  orbit of edge (7,8) under Aut:", sorted(orb_78), "; contains (7,13):", (7,13) in orb_78, "; contains (8,13):", (8,13) in orb_78)
print("  vertex degrees (no loops) 7,8,13:", [G.degree(v) for v in (7,8,13)], "; neighbours:", {v: sorted(G.neighbors(v)) for v in (7,8,13)})
rec["aut_order"] = int(A.order()); rec["orbit_78"] = [list(e) for e in sorted(orb_78)]
TRACK = {}
def flow_terminal(W0, dt=0.05, max_steps=1500, recompute_every=50):
    W = Matrix(RDF, W0)
    kappas = {e: ollivier_curvature(W, e[0], e[1], dist) for e in edges_list}
    for step in range(1, max_steps + 1):
        tb = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            factor = max(1e-10, 1.0 - dt*kap); W[ii,jj] *= factor; W[jj,ii] *= factor
        ta = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        if ta > 1e-15:
            s = tb/ta
            for ii in range(nn):
                for jj in range(nn): W[ii,jj] *= s
        if step % recompute_every == 0:
            kappas = {e: ollivier_curvature(W, e[0], e[1], dist) for e in edges_list if W[e[0],e[1]] > 1e-15}
            mw = max(W[a,b] for (a,b) in edges_list)
            TRACK[step] = {("%d-%d" % e): (round(kappas.get(e, float('nan')), 4), float(W[e[0],e[1]]/mw)) for e in edges_list}
    return W, kappas
Wt, kt = flow_terminal(Matrix(RDF, B))
live = [e for e in edges_list if Wt[e[0],e[1]] > 1e-6*max(Wt[a,b] for (a,b) in edges_list)]
kl = [kt[e] for e in live if e in kt]
print("\n=== Lemma A check on the terminal weights (baseline flow, 1500 steps) ===")
print("  live edges:", len(live), "; curvature on live edges: min %.6f  max %.6f  spread %.2e  mean %.6f" % (min(kl), max(kl), max(kl)-min(kl), sum(kl)/len(kl)))
print("  curvature on dead edges at termination:", {("%d-%d" % e): round(kt.get(e, float('nan')), 4) for e in DEAD})
rec["lemmaA_terminal"] = {"n_live": len(live), "kappa_min": min(kl), "kappa_max": max(kl), "kappa_mean": sum(kl)/len(kl),
                          "dead_kappa": {("%d-%d" % e): kt.get(e, None) for e in DEAD}}
print("\n=== curvature / relative-weight trajectories (every 50 steps) for the dead edges, the triangle partners, and two core edges ===")
watch = ["0-1", "2-11", "7-8", "9-12", "7-13", "8-13", "1-2", "3-4"]
print("%6s | " % "step" + " | ".join("%-14s" % w for w in watch))
for st in sorted(TRACK):
    if st in (50, 100, 150, 200, 300, 400, 500, 700, 1000, 1500):
        print("%6d | " % st + " | ".join("%6.3f %7.1e" % TRACK[st][w] for w in watch))
rec["track"] = {str(k): v for k, v in TRACK.items()}
with open(os.path.join(OUT, "122_exact_curvatures_and_fixed_point_lemmas.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)
