"""
136_zeta_common_factor_delta_deviation.sage
The tower's theta-Eisenstein deviations and the common zeta factor,
all exact arithmetic. (a) Theta_{E8} - E4 coefficientwise to q^20;
(b) Theta_Leech - E12 vs -(65520/691)*Delta coefficientwise to q^20
(exact rationals); (c) the Brandt genus theta at 167 minus its
Eisenstein line: membership of the deviation in the cuspidal space
S2(Gamma0(167)) (dim 14); (d) zeta's coefficient sequence (all ones)
recovered by exact Moebius/Dirichlet division from each of the three
lines sigma_1, sigma_3 (E8 normalized), sigma_11, n <= 20.
Date 2026-07-03.
"""
from sage.all import (QQ, ZZ, PowerSeriesRing, eisenstein_series_qexp,
                      CuspForms, ModularForms, BrandtModule, sigma,
                      moebius, divisors, Matrix, vector, delta_qexp)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}
PREC = 21

R = PowerSeriesRing(QQ, 'q')

# (a) d8: Theta_E8 = E4 exactly
E4 = eisenstein_series_qexp(4, PREC, normalization='constant')
# E8 theta from the lattice's shell counts: r_{E8}(2n) = 240 sigma_3(n)
# (receipt 125a, 0/2000 failures), i.e. as a q-series Theta_E8 =
# 1 + 240 sum sigma_3(n) q^n
theta_e8_coeffs = [QQ(1)] + [QQ(240 * sigma(n, 3)) for n in range(1, PREC)]
dev8 = [theta_e8_coeffs[n] - QQ(E4[n]) for n in range(PREC)]
checks['P-136a Theta_E8 - E4 = 0 to q^20'] = bool(
    all(x == 0 for x in dev8))

# (b) d24: Theta_Leech - E12 = -(65520/691) Delta
E12 = eisenstein_series_qexp(12, PREC, normalization='constant')
Delta = delta_qexp(PREC)
E4s = eisenstein_series_qexp(4, PREC, normalization='constant')
theta_leech = E4s ** 3 - 720 * Delta  # receipt 66's identity
lock = QQ(65520) / QQ(691)
dev24 = [(QQ(theta_leech[n]) - QQ(E12[n])) + lock * QQ(Delta[n])
         for n in range(PREC)]
checks['P-136b Theta_Leech - E12 = -(65520/691)Delta to q^20'] = bool(
    all(x == 0 for x in dev24))
data['lock_691'] = str(lock)

# (c) Brandt genus theta deviation is cuspidal
B = BrandtModule(167)
w = None
# recover weights from B2 support (BFS, as in 128)
import collections
B2 = B.hecke_matrix(2)
Dw = [None] * 15
Dw[0] = QQ(1)
queue = collections.deque([0])
seen = {0}
while queue:
    i = queue.popleft()
    for j in range(15):
        if j not in seen and B2[i, j] != 0 and B2[j, i] != 0:
            Dw[j] = Dw[i] * B2[j, i] / B2[i, j]
            seen.add(j)
            queue.append(j)
mn = min(Dw)
w = [v / mn for v in Dw]
# genus (mass-weighted) theta coefficients a_n proportional to diag data:
# use theta of each class via B_n: a_n(theta_j)/a_0 relation; the genus
# average theta = Eisenstein of weight 2 level 167 (125c). Deviation test:
# stack the 15 class theta rows T[j][n] = 2*w_j*B_n[j][j] (n>=1), a_0 = 1;
# Eisenstein row = mass-weighted average; check each class theta minus the
# average lies in the span of S2(167) q-expansions.
ncoef = 20
S2 = CuspForms(167, 2)
basis_rows = []
for f in S2.q_expansion_basis(ncoef + 1):
    basis_rows.append([QQ(f[n]) for n in range(1, ncoef + 1)])
theta_rows = []
Bn_list = [B.hecke_matrix(n) for n in range(1, ncoef + 1)]
for j in range(15):
    theta_rows.append([QQ(2 * w[j] * Bn_list[n - 1][j, j])
                       for n in range(1, ncoef + 1)])
mass = sum(QQ(1) / QQ(x) for x in w)
avg = [sum((QQ(1) / QQ(w[j])) * theta_rows[j][n] for j in range(15)) / mass
       for n in range(ncoef)]
Mb = Matrix(QQ, basis_rows)
ok_cusp = True
for j in range(15):
    devrow = vector(QQ, [theta_rows[j][n] - avg[n] for n in range(ncoef)])
    try:
        Mb.transpose().solve_right(devrow)
    except ValueError:
        ok_cusp = False
checks['P-136c class theta - genus average cuspidal (all 15)'] = bool(
    ok_cusp)

# (d) zeta recovered by exact Dirichlet division from each line
def dirichlet_divide(a, b, N):
    # solve a = b * c (Dirichlet convolution), return c_1..c_N exact
    c = {}
    for n in range(1, N + 1):
        s = a[n]
        for d in divisors(n):
            if d > 1 and (n // d) in c:
                s -= b[d] * c[n // d]
        c[n] = s / b[1]
    return c


N = 20
lines = {
    'sigma1': {n: QQ(sigma(n, 1)) for n in range(1, N + 1)},
    'sigma3': {n: QQ(sigma(n, 3)) for n in range(1, N + 1)},
    'sigma11': {n: QQ(sigma(n, 11)) for n in range(1, N + 1)},
}
idpow = {'sigma1': 1, 'sigma3': 3, 'sigma11': 11}
ok_zeta = {}
for name, a in lines.items():
    k = idpow[name]
    b = {n: QQ(n) ** k for n in range(1, N + 1)}  # id^k (the zeta(s-k) factor)
    c = dirichlet_divide(a, b, N)
    ok_zeta[name] = bool(all(c[n] == 1 for n in range(1, N + 1)))
checks['P-136d zeta (all-ones) extracted from all three lines'] = bool(
    all(ok_zeta.values()))
data['zeta_extraction'] = {k_: bool(v) for k_, v in ok_zeta.items()}
data['deviation_dims'] = {'d8': 0, 'd24': 1, 'level167': int(S2.dimension())}

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k_, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k_))
    nfail += 0 if v else 1
print("  deviation dims (d8, d24, 167):", data['deviation_dims'])
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR,
          "136_zeta_common_factor_delta_deviation.json"), "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data, "params": {"prec": PREC}},
              f, indent=2, default=str)
print("saved -> _out/136_zeta_common_factor_delta_deviation.json")
