# 125_field_equation_probe_at_fixed_point.sage  (2026-09-05)
# Script 33's local field-equation probe (R(v) = sum of incident Ollivier kappa; G(v) = R(v) - <R>/2; T(v) = sum_{cuspidal}
# (3 - lambda_k)|psi_k(v)|^2 from S = D^-1/2 B D^1/2 with the monodromy weights) rerun at the EXACT FIXED POINT of the flow
# (receipt 124: weights of the 12-vertex core, self-loops and dead edges 0, kappa_e = kappa* on every live edge).
#   (0) replication of script 33 on the Brandt weights (must give its Pearson G vs T = -0.26);
#   (1) at the fixed point, with T = script-33's T restricted to the core (matter of B_2(167));
#   (2) at the fixed point, with T* from the fixed-point weighted operator itself (Perron mode excluded, mass = lambda_max - lambda_k);
#   also the weighted scalar R_w(v) = sum kappa_e w_e, and the mean T by degree class (R is two-valued at the fixed point).  Data only.
import json, os, sys
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
M = BrandtModule(167); B = M.hecke_matrix(2); N = B.nrows(); wts = [float(w) for w in M.monodromy_weights()]
Bm = np.array([[float(B[i, j]) for j in range(N)] for i in range(N)])
Dh = np.diag([w**0.5 for w in wts]); Dhi = np.diag([w**-0.5 for w in wts]); S = Dhi @ Bm @ Dh; S = 0.5*(S + S.T)
evals, evecs = np.linalg.eigh(S); eis = int(np.argmin(np.abs(evals - 3.0)))
T33 = np.zeros(N)
for k in range(N):
    if k != eis: T33 += (3.0 - evals[k]) * evecs[:, k]**2
def pearson(x, y): return float(np.corrcoef(np.array(x, float), np.array(y, float))[0, 1])
def bfs(A, src):
    n = A.shape[0]; d = [-1]*n; d[src] = 0; q = [src]; h = 0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(n):
            if A[u, v] > 0 and d[v] == -1: d[v] = d[u] + 1; q.append(v)
    return d
def kappas(A):
    n = A.shape[0]; edges = [(i, j) for i in range(n) for j in range(i+1, n) if A[i, j] > 0 or A[j, i] > 0]
    dm = [bfs(A, s) for s in range(n)]
    Aeq = np.zeros((2*n, n*n))
    for i in range(n):
        for j in range(n): Aeq[i, i*n+j] = 1.0; Aeq[n+j, i*n+j] = 1.0
    cost = np.array([float(dm[i][j]) for i in range(n) for j in range(n)]); kap = {}
    for (u, v) in edges:
        beq = np.concatenate([A[u]/A[u].sum(), A[v]/A[v].sum()])
        r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)]*(n*n), method='highs'); kap[(u, v)] = 1.0 - r.fun
    return edges, kap
def scalars(A, kap, edges):
    n = A.shape[0]; R = np.zeros(n); Rw = np.zeros(n)
    for (u, v) in edges: R[u] += kap[(u, v)]; R[v] += kap[(u, v)]; Rw[u] += kap[(u, v)]*A[u, v]; Rw[v] += kap[(u, v)]*A[u, v]
    return R, R - 0.5*R.mean(), Rw, Rw - 0.5*Rw.mean()
rec = {}
# (0) replication on Brandt weights
edges0, kap0 = kappas(Bm); R0, G0, Rw0, Gw0 = scalars(Bm, kap0, edges0)
print("(0) script 33 replicated on the Brandt weights: Pearson R vs T = %+.4f ; G vs T = %+.4f  (script 33 reported G vs T = -0.26)" % (pearson(R0, T33), pearson(G0, T33)))
rec["brandt"] = {"R_vs_T": pearson(R0, T33), "G_vs_T": pearson(G0, T33)}
# fixed point
fx = json.load(open(os.path.join(OUT, "124_exact_kappa_star_algebraic.json")))
core = sorted(set(int(x) for e in fx["weights"] for x in e.split("-"))); idx = {v: k for k, v in enumerate(core)}; n = len(core)
Wc = np.zeros((n, n))
for e, w in fx["weights"].items():
    a, b = (int(x) for x in e.split("-")); Wc[idx[a], idx[b]] = float(w); Wc[idx[b], idx[a]] = float(w)
edges1, kap1 = kappas(Wc); R1, G1, Rw1, Gw1 = scalars(Wc, kap1, edges1)
kl = list(kap1.values()); print("(1) fixed point: kappa on live edges in [%.6f, %.6f] (kappa* = %s)" % (min(kl), max(kl), fx["kappa_star"][:12]))
deg = {v: int((Wc[idx[v]] > 0).sum()) for v in core}
Tc = np.array([T33[v] for v in core])
print("    core vertices %s ; degrees %s" % (core, [deg[v] for v in core]))
print("    T33 restricted to core: Pearson R vs T = %+.4f ; G vs T = %+.4f ; R_w vs T = %+.4f ; G_w vs T = %+.4f" % (pearson(R1, Tc), pearson(G1, Tc), pearson(Rw1, Tc), pearson(Gw1, Tc)))
m2 = np.mean([T33[v] for v in core if deg[v] == 2]); m3 = np.mean([T33[v] for v in core if deg[v] == 3])
print("    mean T33 on degree-2 vertices %.4f, degree-3 vertices %.4f  (R = kappa* deg: R more negative on degree 3)" % (m2, m3))
rec["fixed_T33"] = {"R_vs_T": pearson(R1, Tc), "G_vs_T": pearson(G1, Tc), "Rw_vs_T": pearson(Rw1, Tc), "meanT_deg2": float(m2), "meanT_deg3": float(m3)}
# (2) matter from the fixed-point operator itself
d1 = Wc.sum(axis=1); Sf = np.diag(d1**-0.5) @ Wc @ np.diag(d1**-0.5); ev1, vc1 = np.linalg.eigh(Sf); pf = int(np.argmax(ev1))
Tstar = np.zeros(n)
for k in range(n):
    if k != pf: Tstar += (ev1[pf] - ev1[k]) * vc1[:, k]**2
Sf2 = Wc; ev2, vc2 = np.linalg.eigh(Sf2); pf2 = int(np.argmax(ev2)); Tstar2 = np.zeros(n)
for k in range(n):
    if k != pf2: Tstar2 += (ev2[pf2] - ev2[k]) * vc2[:, k]**2
print("(2) T* from the fixed-point operator (normalised D^-1/2 W D^-1/2): Pearson R vs T* = %+.4f ; G vs T* = %+.4f ; R_w vs T* = %+.4f" % (pearson(R1, Tstar), pearson(G1, Tstar), pearson(Rw1, Tstar)))
print("    T* from the raw weighted adjacency W*:                  Pearson R vs T* = %+.4f ; G vs T* = %+.4f ; R_w vs T* = %+.4f" % (pearson(R1, Tstar2), pearson(G1, Tstar2), pearson(Rw1, Tstar2)))
print("    mean T*(norm) on degree-2 %.4f, degree-3 %.4f ; T*(raw) on degree-2 %.4f, degree-3 %.4f" % (
      np.mean([Tstar[idx[v]] for v in core if deg[v] == 2]), np.mean([Tstar[idx[v]] for v in core if deg[v] == 3]),
      np.mean([Tstar2[idx[v]] for v in core if deg[v] == 2]), np.mean([Tstar2[idx[v]] for v in core if deg[v] == 3])))
rec["fixed_Tstar"] = {"norm": {"R_vs_T": pearson(R1, Tstar), "G_vs_T": pearson(G1, Tstar), "Rw_vs_T": pearson(Rw1, Tstar)}, "raw": {"R_vs_T": pearson(R1, Tstar2), "G_vs_T": pearson(G1, Tstar2), "Rw_vs_T": pearson(Rw1, Tstar2)}}
print("\n   v  deg |    R(v)   |   R_w(v)  |  T33(v) |  T*norm | T*raw")
for v in core:
    k = idx[v]; print("  %2d   %d  | %+8.4f | %+8.4f | %7.4f | %7.4f | %7.4f" % (v, deg[v], R1[k], Rw1[k], Tc[k], Tstar[k], Tstar2[k]))
rec["table"] = [[int(v), deg[v], float(R1[idx[v]]), float(Rw1[idx[v]]), float(Tc[idx[v]]), float(Tstar[idx[v]]), float(Tstar2[idx[v]])] for v in core]
json.dump(rec, open(os.path.join(OUT, "125_field_equation_probe_at_fixed_point.json"), "w"), indent=1)
