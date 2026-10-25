"""
70_poisson_dual_is_fricke.sage
Poisson duality on the 225 Hom-lattices L_ij = I_i * conj(I_j) at p = 167 vs the
Fricke/Atkin-Lehner involution W_167 = B_167(167). Successor to 68/69.

A  W = B_167(167): exact involution W^2 = I, permutation matrix, trace 11,
   eigenvalue signature (13, 2); extract the class permutation pi (fixed points
   and swapped pairs; compare with the shed {0,11,12} and the 69 rho_min pairs).
B  Duality: the dual Gram Gs^{-1} scaled by p/4 has det = p^2/16 (same genus as
   Gs, script 69) and integral even Hessian; covol(L_ij) = p/4 = p/sigma_1 for
   all 225.
C  Dual = Fricke partner: representation numbers of (p/4)*Gs_ij^{-1} equal those
   of L_{pi(i),pi(j)} for n < 14 (all 225), then exact lattice isometry
   is_globally_equivalent_to on all 225.
D  Poisson summation receipt: sum_L exp(-pi t Q) = covol^{-1} t^{-2}
   sum_dual exp(-pi Q^dual / t), numeric at t in {0.7, 1.0, 1.3} on sample
   pairs including (0, 11).
Date 2026-07-01.  OUTPUT: data only.
"""
from sage.all import *
import numpy as np
import json, os

checks = {}
data = {}

p = 167
BM = BrandtModule(p)
n_cls = BM.dimension()
ideals = BM.right_ideals()
w = [Integer(x) for x in BM.monodromy_weights()]
Nrm = [QQ(I.norm()) for I in ideals]

# ---------------- A : the Fricke involution ----------------
W = BM.hecke_matrix(p)
checks['W = B_167(167) is an exact involution: W^2 = I'] = bool(W * W == identity_matrix(n_cls))
is_perm = all(sorted(W[i, j] for j in range(n_cls)) == [0] * (n_cls - 1) + [1]
              for i in range(n_cls))
checks['W is a permutation matrix'] = bool(is_perm)
checks['trace(W) = 11 (= beta_0, the F_p-rational fixed classes)'] = bool(W.trace() == 11)
eig = sorted(W.eigenvalues())
checks['W eigen-signature (13, 2): thirteen +1, two -1'] = bool(
    eig.count(1) == 13 and eig.count(-1) == 2)
pi = [next(j for j in range(n_cls) if W[i, j] == 1) for i in range(n_cls)]
fixed = [i for i in range(n_cls) if pi[i] == i]
swaps = sorted(set(tuple(sorted((i, pi[i]))) for i in range(n_cls) if pi[i] != i))
data['pi'] = [int(x) for x in pi]
data['fixed_classes'] = [int(x) for x in fixed]
data['swapped_pairs'] = [[int(a), int(b)] for a, b in swaps]
checks['pi: 11 fixed classes + 2 swapped pairs'] = bool(len(fixed) == 11 and len(swaps) == 2)

# ---------------- B/C : dual lattices vs Fricke partners ----------------
NMAX = 14
Gram = [[None] * n_cls for _ in range(n_cls)]
QF = [[None] * n_cls for _ in range(n_cls)]
rep = [[None] * n_cls for _ in range(n_cls)]
for i in range(n_cls):
    for j in range(n_cls):
        L = ideals[i].multiply_by_conjugate(ideals[j])
        b = L.basis()
        G = matrix(QQ, 4, 4,
                   lambda k, l: (b[k] * b[l].conjugate()).reduced_trace() / 2)
        Gs = G / (Nrm[i] * Nrm[j])
        Gram[i][j] = Gs
        Q = QuadraticForm(ZZ, matrix(ZZ, 2 * Gs))
        QF[i][j] = Q
        rep[i][j] = [int(x) for x in Q.representation_number_list(NMAX)]

dual_integral = True
dual_det_ok = True
dualQF = [[None] * n_cls for _ in range(n_cls)]
dualrep = [[None] * n_cls for _ in range(n_cls)]
for i in range(n_cls):
    for j in range(n_cls):
        Dg = (QQ(p) / 4) * Gram[i][j].inverse()
        H = 2 * Dg
        if H.denominator() != 1 or any(H[k, k] % 2 != 0 for k in range(4)):
            dual_integral = False
            continue
        if Dg.det() != QQ(p**2) / 16:
            dual_det_ok = False
        Q = QuadraticForm(ZZ, matrix(ZZ, H))
        dualQF[i][j] = Q
        dualrep[i][j] = [int(x) for x in Q.representation_number_list(NMAX)]
checks['(p/4) * Gs^{-1} integral even Hessian for all 225 (dual stays in the genus)'] = bool(dual_integral)
checks['det((p/4) Gs^{-1}) = p^2/16 for all 225 (covol = p/4 = p/sigma_1)'] = bool(dual_det_ok)

# candidate partner maps: the two-sided ideal d of norm p twists ONE side;
# by r-symmetry (68) the order of the pair is immaterial at the rep level.
cands = {
    'pi(i),j': lambda i, j: (pi[i], j),
    'i,pi(j)': lambda i, j: (i, pi[j]),
    'pi(i),pi(j)': lambda i, j: (pi[i], pi[j]),
    'i,j': lambda i, j: (i, j),
}
cand_match = {}
for name, f in cands.items():
    cand_match[name] = int(sum(1 for i in range(n_cls) for j in range(n_cls)
                               if dualrep[i][j] == rep[f(i, j)[0]][f(i, j)[1]]))
data['dual_partner_match_over_225'] = cand_match
winners = [name for name, c in cand_match.items() if c == n_cls * n_cls]
data['dual_partner_winners'] = winners
checks['rep numbers: dual(L_ij) matches a Fricke-twisted partner on all 225'] = bool(len(winners) > 0)

iso_all = True
if dual_integral and winners:
    f = cands[winners[0]]
    for i in range(n_cls):
        for j in range(n_cls):
            a, b = f(i, j)
            if not dualQF[i][j].is_globally_equivalent_to(QF[a][b]):
                iso_all = False
else:
    iso_all = False
checks['exact isometry: dual(L_ij) ~ winning partner globally, all 225'] = bool(iso_all)

# ---------------- D : Poisson summation receipt ----------------
# exact rep-list thetas; Poisson  theta_P(t) = covol^{-1} t^{-2} theta_{G^{-1}}(1/t),
# with theta_{G^{-1}}(u) = theta_D((4/p)u) for the integral dual D = (p/4)Gs^{-1}.
# Evaluate at the self-dual window t ~ 2/sqrt(p) where both sides decay equally.
NREP = 260
pois_err_max = 0.0
covol = float(p) / 4.0
sample = [(0, 11), (0, 0), (3, 11), (5, 7)]
pois_rows = []
t0 = 2.0 / float(sqrt(p))
for (i, j) in sample:
    rp = QF[i][j].representation_number_list(NREP)
    rd = dualQF[i][j].representation_number_list(NREP)
    for fac in [0.8, 1.0, 1.25]:
        t = t0 * fac
        lhs = sum(float(rp[n]) * np.exp(-np.pi * t * n) for n in range(NREP))
        u = (4.0 / float(p)) / t
        rhs = (1.0 / covol) * t**(-2) * sum(float(rd[n]) * np.exp(-np.pi * u * n)
                                            for n in range(NREP))
        rel = abs(lhs - rhs) / abs(lhs)
        pois_err_max = max(pois_err_max, rel)
        pois_rows.append({'pair': [int(i), int(j)], 't': float(t), 'rel_err': float(rel)})
checks['Poisson summation on the Hom-lattices, rel err < 1e-10 (sampled pairs/t)'] = bool(pois_err_max < 1e-10)
data['poisson_rows'] = pois_rows
data['poisson_max_rel_err'] = float(pois_err_max)

# swapped pairs vs 69 structure
data['shed'] = [0, 11, 12]
data['rho_min_pairs_69'] = [[0, 11], [3, 11], [10, 11]]

# ---------------- report ----------------
print("=" * 78)
print(" 70_poisson_dual_is_fricke  --  p = 167")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  pi =", data['pi'])
print("  fixed classes (11):", data['fixed_classes'])
print("  swapped pairs (2):", data['swapped_pairs'])
print("  covol(L_ij) = p/4 =", covol, "  (p/sigma_1)")
print("  dual partner rep-match / 225:", data['dual_partner_match_over_225'])
print("  winners:", data['dual_partner_winners'])
print("  Poisson max rel err:", data['poisson_max_rel_err'])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "70_poisson_dual_is_fricke.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=int)
print("saved -> _out/70_poisson_dual_is_fricke.json")
