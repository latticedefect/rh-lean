"""
69_hom_lattice_packing_bench.sage
Packing invariants of the 225 Hom-lattices L_ij = I_i * conj(I_j) at p = 167
(the lattices whose theta series ARE the Brandt matrices, script 68), and the
Cohn-Elkies/Viazovska bound evaluated on them. Successor to 68.

A  Lattice invariants: det of the normalized Gram Gs = Gram(Nrd)/(N_i N_j)
   (constancy + exact value), first-contact degree min_n(i,j) = min{n >= 1 :
   r_ij(n) > 0}, kissing kiss_ij = r_ij(min_n). Diagonal: min = 1,
   kiss_ii = 2 w_i (units).
B  The CE/Viazovska bench: scale L_ij to minimal norm 2 (c = 2/min_n) and
   double to rank 8; Viazovska's theorem forces covol = c^4 * det(Gs) >= 1
   for every rank-8 lattice with min >= 2. rho_ij = (2/min_n)^4 * det(Gs)
   evaluated on all 225 lattices: the packing bound on the operator's own
   lattices; locate min rho (distance from the E8-sharp bound).
C  Mass identities, exact: left mass eigenvector sum_i w_i B_n(i,j) =
   w_j sigma_1(n) (n in {2,3,5,7,11,13}); Eichler mass sum_i 1/w_i =
   (p-1)/12 = 83/6; sum_i 2 w_i = 36; sum_ij r_ij(1) = 36.
Date 2026-07-01.  OUTPUT: data only.
"""
from sage.all import *
import json, os

checks = {}
data = {}

p = 167
BM = BrandtModule(p)
n_cls = BM.dimension()
ideals = BM.right_ideals()
w = [Integer(x) for x in BM.monodromy_weights()]
Nrm = [QQ(I.norm()) for I in ideals]

NMAX = 30
r = [[None] * n_cls for _ in range(n_cls)]
dets = [[None] * n_cls for _ in range(n_cls)]
for i in range(n_cls):
    for j in range(n_cls):
        L = ideals[i].multiply_by_conjugate(ideals[j])
        b = L.basis()
        G = matrix(QQ, 4, 4,
                   lambda k, l: (b[k] * b[l].conjugate()).reduced_trace() / 2)
        Gs = G / (Nrm[i] * Nrm[j])
        dets[i][j] = Gs.det()
        H = 2 * Gs
        den = H.denominator()
        Q = QuadraticForm(ZZ, matrix(ZZ, den * H))
        rep = Q.representation_number_list(NMAX * den)
        r[i][j] = [int(rep[n * den]) for n in range(NMAX)]

# ---------------- A : invariants ----------------
det_set = sorted(set(dets[i][j] for i in range(n_cls) for j in range(n_cls)))
checks['det(Gs) constant across all 225 Hom-lattices'] = bool(len(det_set) == 1)
det_val = det_set[0]
data['det_Gs'] = str(det_val)
data['det_Gs_factored'] = str(factor(det_val.numerator())) + ' / ' + str(factor(det_val.denominator()))
data['det_vs_p2_over_16'] = str(det_val / (p**2 / QQ(16)))
data['det_vs_p2'] = str(det_val / p**2)

min_n = [[None] * n_cls for _ in range(n_cls)]
kiss = [[None] * n_cls for _ in range(n_cls)]
found_all = True
for i in range(n_cls):
    for j in range(n_cls):
        m = next((n for n in range(1, NMAX) if r[i][j][n] > 0), None)
        if m is None:
            found_all = False
        min_n[i][j] = m
        kiss[i][j] = r[i][j][m] if m is not None else 0
checks['first contact found for all 225 pairs (min_n < 30)'] = bool(found_all)
checks['diagonal: min_n = 1 and kiss_ii = 2 w_i (units)'] = bool(
    all(min_n[i][i] == 1 and kiss[i][i] == 2 * w[i] for i in range(n_cls)))
data['min_n_matrix'] = [[int(min_n[i][j]) for j in range(n_cls)] for i in range(n_cls)]
data['kiss_matrix'] = [[int(kiss[i][j]) for j in range(n_cls)] for i in range(n_cls)]
data['min_n_max'] = int(max(min_n[i][j] for i in range(n_cls) for j in range(n_cls)))

# ---------------- B : CE / Viazovska bench ----------------
rho = [[(QQ(2) / min_n[i][j])**4 * det_val for j in range(n_cls)] for i in range(n_cls)]
rho_min = min(rho[i][j] for i in range(n_cls) for j in range(n_cls))
rho_max = max(rho[i][j] for i in range(n_cls) for j in range(n_cls))
argmin = [(i, j) for i in range(n_cls) for j in range(n_cls) if rho[i][j] == rho_min]
checks['CE/Viazovska bound rho = (2/min_n)^4 * det >= 1 on all 225 (rank-8 doubling)'] = bool(rho_min >= 1)
data['rho_min'] = str(rho_min)
data['rho_min_float'] = float(rho_min)
data['rho_max'] = str(rho_max)
data['rho_argmin_pairs'] = [[int(i), int(j)] for i, j in argmin]
data['max_min_n_pairs'] = [[int(i), int(j)] for i in range(n_cls) for j in range(n_cls)
                           if min_n[i][j] == data['min_n_max']]

# ---------------- C : mass identities, exact ----------------
test_ns = [2, 3, 5, 7, 11, 13]
left_ok = True
for n in test_ns:
    T = BM.hecke_matrix(n)
    for j in range(n_cls):
        if sum(T[i, j] / w[i] for i in range(n_cls)) != sigma(n, 1) / w[j]:
            left_ok = False
checks['left eigenvector = Born measure 1/w: sum_i B_n(i,j)/w_i = sigma_1(n)/w_j, all j, n'] = bool(left_ok)
checks['Eichler mass: sum_i 1/w_i = (p-1)/12 = 83/6'] = bool(
    sum(QQ(1) / x for x in w) == QQ(p - 1) / 12)
checks['sum_i 2 w_i = 36'] = bool(sum(2 * x for x in w) == 36)
tot1 = sum(r[i][j][1] for i in range(n_cls) for j in range(n_cls))
checks['sum_ij r_ij(1) = 36 (all unit shells)'] = bool(tot1 == 36)
tot2 = sum(r[i][j][2] for i in range(n_cls) for j in range(n_cls))
data['sum_r2_raw'] = int(tot2)
data['sum_r2_factored'] = str(factor(Integer(tot2)))
data['sum_r1_raw'] = int(tot1)

# ---------------- report ----------------
print("=" * 78)
print(" 69_hom_lattice_packing_bench  --  p = 167")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  det(Gs) =", data['det_Gs'], "  factored:", data['det_Gs_factored'])
print("  det / (p^2/16) =", data['det_vs_p2_over_16'], "   det / p^2 =", data['det_vs_p2'])
print("  min_n matrix (first-contact isogeny degree):")
for i in range(n_cls):
    print("    " + " ".join("%2d" % min_n[i][j] for j in range(n_cls)))
print("  kiss matrix (vectors at first contact):")
for i in range(n_cls):
    print("    " + " ".join("%3d" % kiss[i][j] for j in range(n_cls)))
print("  rho_min = %s = %.4f  at pairs %s" % (data['rho_min'], data['rho_min_float'],
                                              data['rho_argmin_pairs']))
print("  rho_max = %s" % data['rho_max'])
print("  sum_ij r_ij(1) =", tot1, "   sum_ij r_ij(2) =", tot2, "=", data['sum_r2_factored'])
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "69_hom_lattice_packing_bench.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=int)
print("saved -> _out/69_hom_lattice_packing_bench.json")
