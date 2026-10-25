"""
68_brandt_theta_degree_form.sage
The arithmetic side of keystone 2 as norm-form positivity. Level p = 167.

A  Brandt entries are theta shell counts: for the 15 right-ideal classes I_i of a
   maximal order in B_{167,inf}, the rank-4 lattices L_ij = I_i * conj(I_j) carry
   the reduced-norm form; r_ij(n) = #{x in L_ij : Nrd(x) = n * N(I_i)N(I_j)}.
   Test B_n(167)_ij = r_ij(n) / (2 w_?) (both unit normalizations) against
   BrandtModule(167).hecke_matrix(n), n in {2,3,5,7,11,13}; row sums sigma_1(n);
   r_ij(1) = 2 w_i delta_ij (units); r_ij = r_ji (conjugation x -> xbar is a
   Nrd-preserving bijection L_ij -> L_ji), giving the Eichler mass relation
   (the mass-weighted self-adjointness of B_n).
B  The positivity is the involution: x * conj(x) = Nrd(x) * 1 and
   Trd(x * conj(x)) = 2 Nrd(x), generic x, exact; Gram of Nrd on every L_ij
   positive definite (leading principal minors > 0, exact over QQ); the algebra
   is definite = ramified at the infinite place.
C  The Ihara local factor is the degree form: Res_T(T^2 - aT + q, m - nT)
   = m^2 - amn + qn^2 (= deg(m - n*phi_Frob) with Trd(phi)=a, Nrd(phi)=q).
   PSD <=> a^2 - 4q <= 0 <=> both roots of P(u) = 1 - au + qu^2 on |u| = 1/sqrt(q).
   Per cuspidal eigenvalue of B_2(167): lambda^2 - 8 < 0, form positive on a
   lattice grid, |root| * sqrt(2) = 1. Orbit-a exact in Q(sqrt5):
   disc = lambda^2 - 8 = -(7 + lambda), Norm(7 + lambda) = 41.
Date 2026-07-01.  OUTPUT: data only.
"""
from sage.all import *
import numpy as np
import json, os

checks = {}
data = {}

p = 167

# ================= A : Brandt entries = theta shell counts =================
BM = BrandtModule(p)
n_cls = BM.dimension()
ideals = BM.right_ideals()
w = [Integer(x) for x in BM.monodromy_weights()]
Nrm = [QQ(I.norm()) for I in ideals]
data['n_classes'] = int(n_cls)
data['monodromy_weights'] = [int(x) for x in w]
data['ideal_norms'] = [str(x) for x in Nrm]

NMAX = 14
r = [[None] * n_cls for _ in range(n_cls)]
minors_min = None
hessian_integral = True
for i in range(n_cls):
    for j in range(n_cls):
        L = ideals[i].multiply_by_conjugate(ideals[j])       # I_i * conj(I_j)
        b = L.basis()
        G = matrix(QQ, 4, 4,
                   lambda k, l: (b[k] * b[l].conjugate()).reduced_trace() / 2)
        for k in range(1, 5):
            mk = G[:k, :k].det()
            minors_min = mk if minors_min is None else min(minors_min, mk)
        Gs = G / (Nrm[i] * Nrm[j])
        H = 2 * Gs
        den = H.denominator()
        if den != 1:
            hessian_integral = False
        Q = QuadraticForm(ZZ, matrix(ZZ, den * H))
        rep = Q.representation_number_list(NMAX * den)
        r[i][j] = [int(rep[n * den]) for n in range(NMAX)]

checks['Gram of Nrd positive definite on all 225 lattices (exact minors > 0)'] = bool(minors_min > 0)
checks['normalized Hessians 2*G/(N_i N_j) integral (theta series integral)'] = bool(hessian_integral)
data['min_leading_minor'] = str(minors_min)

# units: r_ij(1) = 2 w_i delta_ij
unit_diag = all(r[i][i][1] == 2 * w[i] for i in range(n_cls))
unit_off = all(r[i][j][1] == 0 for i in range(n_cls) for j in range(n_cls) if i != j)
checks['r_ii(1) = 2 w_i = |O_r(I_i)^*| (unit shell = monodromy weight)'] = bool(unit_diag)
checks['r_ij(1) = 0 for i != j (15 distinct ideal classes)'] = bool(unit_off)

# conjugation symmetry of the shell counts
rsym = all(r[i][j][n] == r[j][i][n]
           for i in range(n_cls) for j in range(n_cls) for n in range(NMAX))
checks['r_ij(n) = r_ji(n) for all n < 14 (conjugation bijection L_ij -> L_ji)'] = bool(rsym)

test_ns = [2, 3, 5, 7, 11, 13]
match_wj = {}
match_wi = {}
rowsum_ok = {}
eichler_ok = True
for n in test_ns:
    T = BM.hecke_matrix(n)
    cj = sum(1 for i in range(n_cls) for j in range(n_cls)
             if QQ(r[i][j][n]) / (2 * w[j]) == T[i, j])
    ci = sum(1 for i in range(n_cls) for j in range(n_cls)
             if QQ(r[i][j][n]) / (2 * w[i]) == T[i, j])
    match_wj[int(n)] = int(cj)
    match_wi[int(n)] = int(ci)
    rowsum_ok[int(n)] = bool(all(sum(T[i, jj] for jj in range(n_cls)) == sigma(n, 1)
                                 for i in range(n_cls)))
    if not all(w[j] * T[i, j] == w[i] * T[j, i]
               for i in range(n_cls) for j in range(n_cls)):
        eichler_ok = False

data['theta_match_over_225_div_2wj'] = match_wj
data['theta_match_over_225_div_2wi'] = match_wi
data['row_sums_sigma1'] = {str(n): rowsum_ok[int(n)] for n in test_ns}
full_j = all(match_wj[int(n)] == n_cls * n_cls for n in test_ns)
full_i = all(match_wi[int(n)] == n_cls * n_cls for n in test_ns)
checks['B_n(167)_ij = r_ij(n)/(2 w) exactly, one normalization, all n tested'] = bool(full_j or full_i)
data['winning_normalization'] = '1/(2 w_j)' if full_j else ('1/(2 w_i)' if full_i else 'NONE')
checks['row sums = sigma_1(n) (Eisenstein) for all n tested'] = bool(all(rowsum_ok.values()))
checks['Eichler relation B_n D = D B_n^T, D = diag(w) (from r-symmetry)'] = bool(eichler_ok)
data['r2_matrix'] = [[r[i][j][2] for j in range(n_cls)] for i in range(n_cls)]

# ================= B : the positivity involution, exact =================
B0 = BM.quaternion_algebra()
a_inv, b_inv = B0.invariants()
checks['algebra definite, ramified exactly at {167, oo}'] = bool(
    B0.is_definite() and B0.ramified_primes() == [p])
data['algebra_invariants'] = [str(a_inv), str(b_inv)]

Rg = PolynomialRing(QQ, ['xa', 'xb', 'xc', 'xd'])
Fg = Rg.fraction_field()
Bg = QuaternionAlgebra(Fg, Fg(a_inv), Fg(b_inv))
ig, jg, kg = Bg.gens()
xa, xb, xc, xd = [Fg(v) for v in Rg.gens()]
x = xa + xb * ig + xc * jg + xd * kg
xxbar = x * x.conjugate()
checks['x * conj(x) = Nrd(x) * 1 (generic x, exact)'] = bool(xxbar == Bg(x.reduced_norm()))
checks['Trd(x * conj(x)) = 2 Nrd(x) (generic x, exact)'] = bool(
    xxbar.reduced_trace() == 2 * x.reduced_norm())

# ================= C : local factor = degree form =================
RT = PolynomialRing(QQ, ['aT', 'qT', 'mT', 'nT'])
aT, qT, mT, nT = RT.gens()
ST = PolynomialRing(RT, 'T')
T = ST.gen()
res = (T**2 - aT * T + qT).resultant(ST(mT - nT * T))
degform = mT**2 - aT * mT * nT + qT * nT**2
checks['Res_T(T^2 - aT + q, m - nT) = m^2 - amn + qn^2 (deg form, exact)'] = bool(
    res == degform or res == -degform)
data['resultant_sign'] = int(1 if res == degform else (-1 if res == -degform else 0))

A2 = BM.hecke_matrix(2)
f = A2.charpoly()
fac = list(f.factor())
degs = sorted(g.degree() for g, _ in fac)
checks['charpoly(B_2) factor degrees {1, 2, 12}'] = bool(degs == [1, 2, 12])

K = QuadraticField(5, 's5')
s5 = K.gen()
lam_a = [(-1 + s5) / 2, (-1 - s5) / 2]
orbita_exact = all(l**2 + l - 1 == 0 for l in lam_a)
disc_id = all(l**2 - 8 == -(7 + l) for l in lam_a)
disc_neg = all(e(l**2 - 8) < 0 for l in lam_a for e in K.embeddings(RR))
norm41 = (7 + lam_a[0]) * (7 + lam_a[1]) == 41
checks['orbit-a roots satisfy T^2 + T - 1 = 0 (exact in Q(sqrt5))'] = bool(orbita_exact)
checks['orbit-a disc: lambda^2 - 8 = -(7 + lambda) (b = 7 appears), exact'] = bool(disc_id)
checks['orbit-a disc < 0 in both real embeddings'] = bool(disc_neg)
checks['Norm(7 + lambda_a) = 41'] = bool(norm41)

# numeric cuspidal table on the mass-symmetrized operator
B_np = np.array([[float(A2[i, j]) for j in range(n_cls)] for i in range(n_cls)])
w_np = np.array([float(x) for x in w])
S = np.diag(1.0 / np.sqrt(w_np)) @ B_np @ np.diag(np.sqrt(w_np))
data['sym_err'] = float(np.max(np.abs(S - S.T)))
evs = np.linalg.eigvalsh(S)
idx = int(np.argmin(np.abs(evs - 3.0)))
cusp = [float(v) for k, v in enumerate(evs) if k != idx]
data['eisenstein'] = float(evs[idx])

mm, nn = np.meshgrid(np.arange(-25, 26), np.arange(-25, 26))
mask = (mm != 0) | (nn != 0)
table = []
all_disc_neg = all_form_pos = all_on_circle = True
for lam in cusp:
    disc = lam * lam - 8.0
    vals = mm * mm - lam * mm * nn + 2 * nn * nn
    form_min = float(np.min(vals[mask]))
    roots = np.roots([2.0, -lam, 1.0])
    circ_err = float(max(abs(abs(u) * np.sqrt(2.0) - 1.0) for u in roots))
    table.append({'lambda': float(lam), 'disc': float(disc),
                  'form_min_grid': form_min, 'circle_err': circ_err})
    all_disc_neg &= disc < 0
    all_form_pos &= form_min > 0
    all_on_circle &= circ_err < 1e-12
data['cuspidal_table'] = table
checks['all 14 cuspidal: disc = lambda^2 - 8 < 0'] = bool(all_disc_neg)
checks['all 14 cuspidal: deg form m^2 - lmn + 2n^2 > 0 on grid (PD)'] = bool(all_form_pos)
checks['all 14 cuspidal: both roots of P(u) on |u| = 1/sqrt(2) (< 1e-12)'] = bool(all_on_circle)

# ================= report =================
print("=" * 78)
print(" 68_brandt_theta_degree_form  --  p = 167")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  theta match / 225 (div 2w_j):", {n: match_wj[n] for n in test_ns})
print("  theta match / 225 (div 2w_i):", {n: match_wi[n] for n in test_ns})
print("  winning normalization:", data['winning_normalization'])
print("  monodromy weights:", data['monodromy_weights'])
print("  min leading minor over 225 Grams:", data['min_leading_minor'])
print("  sym_err(S):", data['sym_err'])
print("  eisenstein eigenvalue:", data['eisenstein'])
print("  cuspidal (lambda, disc, form_min, circle_err):")
for row in table:
    print("    %+2.6f   %+2.6f   %8.4f   %.2e" %
          (row['lambda'], row['disc'], row['form_min_grid'], row['circle_err']))
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "68_brandt_theta_degree_form.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=int)
print("saved -> _out/68_brandt_theta_degree_form.json")
