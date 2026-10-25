# 79_independent_ollivier_ricci_response.sage (2026-09-06)
# Independent re-derivation of the Ollivier-Ricci tangent and the mass-root response of
# LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md / experiments/sage/lepton_banach_chemical_ricci.sage.
# The optimal transport is NOT solved with Sage's PPL MILP: each W_1 is solved in floating point
# with scipy HiGHS and then CERTIFIED exactly over QQ --
#   primal: the support of the float solution is re-solved as an exact rational linear system and
#           checked for feasibility and nonnegativity; its cost is exact.
#   dual  : the float dual potentials are rounded to integers (the Lipschitz polytope of an integer
#           graph metric has integral vertices), checked exactly for |f_k - f_l| <= d(k,l), and its
#           objective computed exactly.
#   equality of the two exact numbers certifies W_1 by LP duality.
# Then kappa(i,j) = 1 - W_1/d(i,j), Tdot_ij = B_ij [ sum_k P_ik kappa_ik - kappa_ij ], row sums 0,
# and dn*/drho = c x Tr(R Tdot R)/(1 - F_n), checked by re-solving the fixed point at B +- h Tdot.
# Levels 263 (muon) and 349 (tau).
# output: _out/79_independent_ollivier_ricci_response.{txt,json}
import json, os
import numpy as np
from scipy.optimize import linprog

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P_(s=""):
    print(s, flush=True); lines.append(str(s))
rec = {}
RF = RealField(220); phi = (1 + RF(5).sqrt())/2; lnphi = phi.log(); me = RF('0.51099895069')

def w1_certified(mu, nu, dist, n):
    """W_1(mu, nu) exactly, with a primal/dual certificate.  mu, nu: lists of QQ summing to 1."""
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
    assert res.status == 0
    supp = [k for k in range(na*nb) if res.x[k] > 1e-11]
    # exact primal on the float support
    M = matrix(QQ, na + nb, len(supp))
    for col, k in enumerate(supp):
        a, b = divmod(k, nb); M[a, col] = 1; M[na + b, col] = 1
    rhs = vector(QQ, [mu[A[a]] for a in range(na)] + [nu[Bs[b]] for b in range(nb)])
    try:
        sol = M.solve_right(rhs)
    except ValueError:
        return None, None, False
    if any(v < 0 for v in sol): return None, None, False
    cost = sum(sol[col]*QQ(dist[A[divmod(k, nb)[0]]][Bs[divmod(k, nb)[1]]]) for col, k in enumerate(supp))
    # dual: solve max sum_k f_k (mu_k - nu_k) s.t. f_k - f_l <= d(k,l), f_0 = 0, in floats;
    # round to integers (the Lipschitz polytope of an integral metric has integral vertices)
    # and verify exactly.
    cvec2 = np.array([-float(mu[k] - nu[k]) for k in range(n)])
    rowsA = []; rhsA = []
    for k in range(n):
        for l in range(n):
            if k == l: continue
            r = np.zeros(n); r[k] = 1.0; r[l] = -1.0
            rowsA.append(r); rhsA.append(float(dist[k][l]))
    r0 = np.zeros(n); r0[0] = 1.0
    res2 = linprog(cvec2, A_ub=np.array(rowsA), b_ub=np.array(rhsA),
                   A_eq=np.array([r0]), b_eq=np.array([0.0]), bounds=(None, None), method='highs')
    f = [int(round(v)) for v in res2.x] if res2.status == 0 else [0]*n
    lip = all(abs(f[k] - f[l]) <= dist[k][l] for k in range(n) for l in range(n))
    dualobj = sum(QQ(f[k])*(mu[k] - nu[k]) for k in range(n))
    return cost, (dualobj if lip else None), (lip and dualobj == cost)

def ricci_tangent(Bm):
    n = Bm.nrows()
    Gph = Graph([list(range(n)), [(i, j) for i in range(n) for j in range(i+1, n) if Bm[i, j]]],
                format='vertices_and_edges')
    dist = [[Gph.distance(i, j) for j in range(n)] for i in range(n)]
    Pm = Bm/3
    kap = matrix(QQ, n); certified = 0; total = 0
    for i in range(n):
        for j in range(i+1, n):
            if not Bm[i, j]: continue
            total += 1
            mu = [Pm[i, k] for k in range(n)]; nu = [Pm[j, k] for k in range(n)]
            cost, dual, ok = w1_certified(mu, nu, dist, n)
            assert cost is not None
            if ok: certified += 1
            kap[i, j] = kap[j, i] = 1 - cost/QQ(dist[i][j])
    local = [sum(Pm[i, j]*kap[i, j] for j in range(n)) for i in range(n)]
    V = matrix(QQ, n, n, lambda i, j: Bm[i, j]*(local[i] - kap[i, j]))
    return kap, V, certified, total, local

PARAMS = [("muon", 263, QQ(144)/13, QQ(3)/13, [0, -1, -22, 35, 9, -85, -53, 116]),
          ("tau",  349, QQ(305)/18, QQ(33)/46, [0, -21, -34, -49, 89, -103, -116, 86])]
NOTE = {"muon": RF("-0.00001715458846558"), "tau": RF("-0.00004583310571165")}
NOTE_LOGM = {"muon": RF("-0.000008254990823669"), "tau": RF("-0.00002205543244765")}

P_("ETA: two levels (23 and 29 vertices), ~35 and ~45 edges, one certified LP per edge; ~1-3 min total.")
rows = []
for name, p, b, c, digits in PARAMS:
    Bm = matrix(QQ, BrandtModule(p).hecke_matrix(2)); n = Bm.nrows()
    kap, V, cert, tot, local = ricci_tangent(Bm)
    P_("=== %s : level %d, %d vertices, %d edges ===" % (name.upper(), p, n, tot))
    P_("  W_1 exactly certified (primal cost == integer-Lipschitz dual objective) on %d of %d edges" % (cert, tot))
    P_("  kappa range: min %s  max %s  mean %s"
       % (min(kap[i, j] for i in range(n) for j in range(i+1, n) if Bm[i, j]),
          max(kap[i, j] for i in range(n) for j in range(i+1, n) if Bm[i, j]),
          sum(kap[i, j] for i in range(n) for j in range(i+1, n) if Bm[i, j])/tot))
    P_("  Tdot row sums all zero (constant eigenmode at 3 preserved): %s"
       % bool(V*vector(QQ, [1]*n) == 0))
    P_("  Tdot is rational and exact; ||Tdot||_inf = %s" % max(abs(V[i, j]) for i in range(n) for j in range(n)))
    delta = sum(QQ(digits[k])/240**(k+1) for k in range(8))
    def root_of(Mx):
        ev = [RF(r) for r, m in Mx.charpoly().roots(AA) for _ in range(m)]
        g = lambda nn: nn - (RF(b + delta) + RF(c)*(sum(phi**nn/(phi**nn - l) for l in ev) - n))
        lo, hi = RF(b) - RF(1)/50, RF(b) + RF(1)/50
        for _ in range(900):
            mid = (lo + hi)/2
            if g(mid) < 0: lo = mid
            else: hi = mid
        return (lo + hi)/2, ev
    nstar, ev = root_of(Bm)
    x = phi**nstar
    Fp = -RF(c)*lnphi*sum(x*l/(x - l)**2 for l in ev)
    I = identity_matrix(RF, n)
    R = (x*I - Bm.change_ring(RF)).inverse()
    drive = RF(c)*x*(R*V.change_ring(RF)*R).trace()
    ndot = drive/(1 - Fp)
    P_("  n* = %s ; F_n = %s" % (nstar.str(digits=20), Fp.str(digits=16)))
    P_("  c x Tr(R Tdot R) = %s" % drive.str(digits=20))
    P_("  dn*/drho = %s      (note: %s)  |diff| = %.3e" % (ndot.str(digits=20), NOTE[name].str(digits=20), abs(ndot - NOTE[name])))
    P_("  d log m/drho = %s  (note: %s)  |diff| = %.3e"
       % ((lnphi*ndot).str(digits=20), NOTE_LOGM[name].str(digits=20), abs(lnphi*ndot - NOTE_LOGM[name])))
    fd_rows = []
    for eps in (QQ(1)/1000, QQ(1)/10000):
        npl, _ = root_of(Bm + eps*V); nmi, _ = root_of(Bm - eps*V)
        fd = (npl - nmi)/(2*RF(eps))
        fd_rows.append({"h": str(eps), "fd": fd.str(digits=20), "err": str(abs(fd - ndot))})
        P_("  finite difference h = %s : dn*/drho = %s ; |fd - analytic| = %.3e" % (eps, fd.str(digits=20), abs(fd - ndot)))
    P_("  d log m^2/drho = 2 log(phi) dn*/drho = %s" % (2*lnphi*ndot).str(digits=18))
    rows.append({"name": name, "level": int(p), "edges": int(tot), "certified": int(cert),
                 "n_star": nstar.str(digits=20), "ndot": ndot.str(digits=20),
                 "dlogm": (lnphi*ndot).str(digits=20), "fd": fd_rows,
                 "kappa_mean": str(sum(kap[i, j] for i in range(n) for j in range(i+1, n) if Bm[i, j])/tot)})
    P_()

rec["rows"] = rows
json.dump(rec, open(os.path.join(OUT, "79_independent_ollivier_ricci_response.json"), "w"), indent=1)
open(os.path.join(OUT, "79_independent_ollivier_ricci_response.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/79_*")
