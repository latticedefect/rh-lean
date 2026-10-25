# cell_action_lepton_audit_opus_3_ricci_scale_obstruction.sage (2026-09-06)
# Independent check of cell_action_lepton_audit.md item 7 and of the corresponding claims in
# experiments/sage/cell_scale_ward_krein_model.sage.
# (a) Ollivier-Ricci curvature at level 167 recomputed with my own exact-rational optimal transport
#     (scipy HiGHS primal, exact rational re-solve on the support, integer 1-Lipschitz dual, LP
#     duality certificate), compared edge by edge with the curvatures saved in
#     _out/chemical_ricci_relationship.json.
# (b) The vertex-scale tangent space: for a scale field w_ij -> x_i B_ij x_j the induced velocity on
#     log-weights is (delta_i + delta_j), i.e. the column space of the incidence matrix E with
#     E[e, i] += 1, E[e, j] += 1 over the support (i <= j, B_ij != 0).  Rank of E, rank of [E | vel],
#     the exact orthogonal decomposition vel = E*scale + shape, and the norm of the residual.
#     The conclusion is normalisation-independent: the all-ones vector lies in col(E).
# (c) Row sums under the unmodified edge-weight Ricci update W -> W o (1 - dt kappa) versus the
#     row-stochastic construction P = diag(1/deg) W.
# output: _out/cell_action_lepton_audit_opus_3_ricci_scale_obstruction.{txt,json}
import json, os
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

OUT = Path(__file__).resolve().parent/'_out'
if str(OUT).endswith('.sage.py/_out'): OUT = Path(__file__).resolve().parent.parent/'_out'
os.makedirs(str(OUT), exist_ok=True)
lines = []
def P_(s=""):
    print(s, flush=True); lines.append(str(s))
rec = {}

def w1_certified(mu, nu, dist, n):
    A = [i for i in range(n) if mu[i] != 0]; Bs = [j for j in range(n) if nu[j] != 0]
    na, nb = len(A), len(Bs)
    cvec = np.array([float(dist[A[a]][Bs[b]]) for a in range(na) for b in range(nb)])
    Aeq = np.zeros((na + nb, na*nb)); beq = np.zeros(na + nb)
    for a in range(na):
        for b in range(nb): Aeq[a, a*nb + b] = 1.0
        beq[a] = float(mu[A[a]])
    for b in range(nb):
        for a in range(na): Aeq[na + b, a*nb + b] = 1.0
        beq[na + b] = float(nu[Bs[b]])
    res = linprog(cvec, A_eq=Aeq, b_eq=beq, bounds=(0, None), method='highs')
    supp = [k for k in range(na*nb) if res.x[k] > 1e-11]
    M = matrix(QQ, na + nb, len(supp))
    for col, k in enumerate(supp):
        a, b = divmod(k, nb); M[a, col] = 1; M[na + b, col] = 1
    rhs = vector(QQ, [mu[A[a]] for a in range(na)] + [nu[Bs[b]] for b in range(nb)])
    sol = M.solve_right(rhs)
    assert all(v >= 0 for v in sol)
    cost = sum(sol[col]*QQ(dist[A[divmod(k, nb)[0]]][Bs[divmod(k, nb)[1]]]) for col, k in enumerate(supp))
    rowsA = []; rhsA = []
    for k in range(n):
        for l in range(n):
            if k == l: continue
            r = np.zeros(n); r[k] = 1.0; r[l] = -1.0
            rowsA.append(r); rhsA.append(float(dist[k][l]))
    r0 = np.zeros(n); r0[0] = 1.0
    res2 = linprog(np.array([-float(mu[k] - nu[k]) for k in range(n)]),
                   A_ub=np.array(rowsA), b_ub=np.array(rhsA),
                   A_eq=np.array([r0]), b_eq=np.array([0.0]), bounds=(None, None), method='highs')
    f = [int(round(v)) for v in res2.x]
    lip = all(abs(f[k] - f[l]) <= dist[k][l] for k in range(n) for l in range(n))
    dual = sum(QQ(f[k])*(mu[k] - nu[k]) for k in range(n))
    return cost, bool(lip and dual == cost)

p = 167
BM = BrandtModule(p); B = matrix(QQ, BM.hecke_matrix(2)); n = B.nrows()
Gph = Graph([list(range(n)), [(i, j) for i in range(n) for j in range(i+1, n) if B[i, j]]],
            format='vertices_and_edges')
dist = [[Gph.distance(i, j) for j in range(n)] for i in range(n)]
Pm = B/3
edges = [(i, j) for i in range(n) for j in range(i+1, n) if B[i, j]]
P_("(a) OLLIVIER-RICCI CURVATURE AT LEVEL 167, EXACT AND CERTIFIED")
P_("  %d vertices, %d off-diagonal edges, %d self-loops, diameter %d"
   % (n, len(edges), sum(1 for i in range(n) if B[i, i]), Gph.diameter()))
kap = {}; cert = 0
for (i, j) in edges:
    mu = [Pm[i, k] for k in range(n)]; nu = [Pm[j, k] for k in range(n)]
    c, ok = w1_certified(mu, nu, dist, n)
    kap[(i, j)] = 1 - c/QQ(dist[i][j]); cert += int(ok)
P_("  exactly certified on %d of %d edges" % (cert, len(edges)))
saved = json.load(open(str(OUT/"chemical_ricci_relationship.json")))
saved_edges = [tuple(e) for e in saved["edges"]]
saved_k = [QQ(v) for v in saved["initial"]["curvatures"]]
P_("  edge-by-edge against _out/chemical_ricci_relationship.json:")
P_("  %10s %12s %12s %6s" % ("edge", "mine", "saved", "equal"))
agree = 0
for e, kv in zip(saved_edges, saved_k):
    mine = kap.get(tuple(sorted(e)))
    agree += int(mine == kv)
    P_("  %10s %12s %12s %6s" % (str(e), mine, kv, mine == kv))
P_("  all %d edge curvatures agree exactly: %s" % (len(saved_edges), agree == len(saved_edges)))
P_("  kappa multiset: %s" % sorted(kap.values()))
P_()

P_("(b) THE VERTEX-SCALE OBSTRUCTION")
support = [(i, j) for i in range(n) for j in range(i, n) if B[i, j] != 0]
E = matrix(QQ, len(support), n)
for r, (i, j) in enumerate(support):
    E[r, i] += 1; E[r, j] += 1
kvec = vector(QQ, [kap.get((i, j), QQ(0)) if i != j else QQ(0) for (i, j) in support])
kbar = sum(kvec)/len(support)
vel = vector(QQ, [kbar - kvec[r] for r in range(len(support))])
P_("  support size %d (includes %d self-loops); rank E = %s ; rank [E | vel] = %s"
   % (len(support), sum(1 for (i, j) in support if i == j), E.rank(), E.augment(vel.column()).rank()))
P_("  => the Ricci edge velocity is NOT a vertex-scale velocity: %s" % (E.augment(vel.column()).rank() > E.rank()))
P_("  all-ones vector in col(E) (so the conclusion is independent of the normalising constant): %s"
   % bool(E.solve_right(vector(QQ, [1]*len(support))) is not None if True else False))
sv = (E.transpose()*E).inverse()*E.transpose()*vel
shape = vel - E*sv
P_("  exact least-squares decomposition vel = E*scale + shape:")
P_("    E^T shape = 0 : %s ; shape != 0 : %s" % (bool(E.transpose()*shape == 0), bool(shape != 0)))
P_("    ||vel||^2 = %s ; ||E*scale||^2 = %s ; ||shape||^2 = %s ; residual fraction = %s"
   % (vel*vel, (E*sv)*(E*sv), shape*shape, RealField(60)(shape*shape)/RealField(60)(vel*vel)))
P_("    dim col(E) = %s ; shape space dimension = %s" % (E.rank(), len(support) - E.rank()))
wit = [y for y in E.left_kernel().basis() if y*vel != 0]
P_("    witnesses in ker(E^T) with y.vel != 0 : %d of %d basis vectors; one value y.vel = %s"
   % (len(wit), len(E.left_kernel().basis()), wit[0]*vel if wit else None))
P_("  same test on kappa itself (no normalisation): rank [E | kappa] = %s > rank E = %s : %s"
   % (E.augment(kvec.column()).rank(), E.rank(), E.augment(kvec.column()).rank() > E.rank()))
P_()

P_("(c) ROW SUMS UNDER THE TWO UPDATES")
dt = QQ(1)/10
W = copy(B)
for (i, j), kv in kap.items():
    W[i, j] = B[i, j]*(1 - dt*kv); W[j, i] = B[j, i]*(1 - dt*kv)
rs = [sum(W[i, j] for j in range(n)) for i in range(n)]
P_("  unmodified edge-weight update W_ij -> B_ij (1 - dt kappa_ij), dt = 1/10:")
P_("    row sums = %s" % rs)
P_("    all equal : %s ; spread = %s" % (len(set(rs)) == 1, max(rs) - min(rs)))
deg = [sum(W[i, j] for j in range(n)) for i in range(n)]
Pw = diagonal_matrix(QQ, [1/d for d in deg])*W
P_("  row-stochastic construction P = diag(1/deg) W: row sums all 1 : %s"
   % all(sum(Pw[i, j] for j in range(n)) == 1 for i in range(n)))
P_("    3P has row sums 3 (Ward restored): %s" % all(sum(3*Pw[i, j] for j in range(n)) == 3 for i in range(n)))
P_("  so the Ward identity is preserved only by the normalised/row-stochastic construction.")

rec = {"kappa": {str(k): str(v) for k, v in kap.items()},
       "certified_edges": int(cert), "n_edges": int(len(edges)),
       "rank_E": int(E.rank()), "rank_E_aug": int(E.augment(vel.column()).rank()),
       "shape_norm2": str(shape*shape), "vel_norm2": str(vel*vel),
       "rowsums_after_edge_update": [str(v) for v in rs]}
json.dump(rec, open(str(OUT/"cell_action_lepton_audit_opus_3_ricci_scale_obstruction.json"), "w"), indent=1)
open(str(OUT/"cell_action_lepton_audit_opus_3_ricci_scale_obstruction.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/cell_action_lepton_audit_opus_3_ricci_scale_obstruction.*")
