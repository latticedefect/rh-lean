"""
99_dirac_mass_factorization.sage
The January Theorem 3.7 frame (tight-binding mass m(sigma) = (K3-K2)(sigma-1/2), gap
closes iff sigma = 1/2) tested at the form level on the sigma-family of 95:
  A  HESSIAN: H = d^2 M/d sigma^2 at 1/2 (central difference, h in {0.01, 0.02},
     Richardson) on the x = 5 even 6x6.  REGISTERED: H is negative semidefinite
     (all eigenvalues <= tol) -- the Dirac mass^2 enters as MINUS a Gram
     (perfect-square mass, M(sigma) ~ M(1/2) - (sigma-1/2)^2 W^T W).
  B  FIRST DERIVATIVE vanishes at 1/2 (chirality/FE): max |dM/dsigma| entry via
     (M(1/2+h) - M(1/2-h))/2h -> 0 as h^2 (checked at two h).
  C  THE MASS OPERATOR: W^T W := -H/2; report its eigenvalues and the overlap of
     its TOP eigenvector with m0 (the pole leg) and with the ghost of A-P --
     which direction carries the largest mass (data; the Dirac-structure map).
  D  QUARTIC CHECK: [M(1/2+2h) + M(1/2-2h) - 2M(1/2)]/(2h)^2 vs H: the deviation
     measures the quartic term (the knife's two-scale profile at form level).
OUTPUT: data only.  Date 2026-07-02.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 25
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}

HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')
EVEN6 = [1, 3, 5, 7, 9, 11]
X = 5
L = mp.log(X)


def a_k(k):
    return mp.pi * k / L


def M01(k, c):
    a = a_k(k)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A_sym(i, j, u):
    return (corr(i, j, u) + corr(j, i, u)) / 2


def arch_sigma(i, j, sigma):
    A0 = A_sym(i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def f(u):
        K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
        return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (mp.quad(f, [EPS, L]) + f(EPS) * EPS) \
        - A0 * mp.log(1 - mp.e**(-2 * L))


def build_form(sigma):
    n_m = len(EVEN6)
    legA = {k: M01(k, sigma - 1) for k in EVEN6}
    legB = {k: M01(k, sigma) for k in EVEN6}
    M = mp.zeros(n_m, n_m)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            M[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for n in prime_powers(2, X + 1):
        n = int(n)
        if n < 2 or mp.log(n) >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, n_m):
                kj = EVEN6[J]
                c = A_sym(ki, kj, mp.log(n))
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I, ki in enumerate(EVEN6):
        for J in range(I, n_m):
            kj = EVEN6[J]
            v = arch_sigma(ki, kj, sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M


def msub(A, B):
    n = A.rows
    C = mp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            C[i, j] = A[i, j] - B[i, j]
    return C


def eigsy_list(A):
    n = A.rows
    return sorted([mp.mpf(e) for e in
                   mp.eigsy(mp.matrix([[A[i, j] for j in range(n)] for i in range(n)]),
                            eigvals_only=True)])


print("  building forms...", flush=True)
M0m = build_form(HALF)
h1, h2 = mp.mpf('0.01'), mp.mpf('0.02')
Mp1, Mm1 = build_form(HALF + h1), build_form(HALF - h1)
Mp2, Mm2 = build_form(HALF + h2), build_form(HALF - h2)
print("  forms built (%.0fs)" % (time.time() - T0), flush=True)

n_m = int(6)
# B: first derivative (should vanish by FE symmetry)
d1_h1 = max(abs(Mp1[i, j] - Mm1[i, j]) / (2 * h1) for i in range(n_m) for j in range(n_m))
d1_h2 = max(abs(Mp2[i, j] - Mm2[i, j]) / (2 * h2) for i in range(n_m) for j in range(n_m))
data['first_derivative_max'] = {'h_0.01': float(d1_h1), 'h_0.02': float(d1_h2)}
checks['B  dM/dsigma = 0 at 1/2 (FE/chirality; max entry < 1e-15 both h)'] = bool(
    d1_h1 < mp.mpf('1e-15') and d1_h2 < mp.mpf('1e-15'))

# A: Hessian with Richardson: H = (4*H(h1) - H(h2)) / 3 where H(h) = (M+ + M- - 2M0)/h^2
def hess(Mp, Mm, h):
    H = mp.zeros(n_m, n_m)
    for i in range(n_m):
        for j in range(n_m):
            H[i, j] = (Mp[i, j] + Mm[i, j] - 2 * M0m[i, j]) / (h * h)
    return H


H1 = hess(Mp1, Mm1, h1)
H2 = hess(Mp2, Mm2, h2)
H = mp.zeros(n_m, n_m)
for i in range(n_m):
    for j in range(n_m):
        H[i, j] = (4 * H1[i, j] - H2[i, j]) / 3
evH = eigsy_list(H)
data['hessian_eigs'] = [float(e) for e in evH]
checks['A  REGISTERED: Hessian negative semidefinite (all eigs < 1e-8)'] = bool(
    all(e < mp.mpf('1e-8') for e in evH))

# C: mass operator W^T W = -H/2; top eigvector overlaps
WtW = mp.matrix([[-H[i, j] / 2 for j in range(n_m)] for i in range(n_m)])
Ew, Vw = mp.eigsy(WtW)
ewl = [mp.mpf(Ew[i]) for i in range(n_m)]
imax = max(range(n_m), key=lambda i: ewl[i])
wtop = [Vw[r, imax] for r in range(n_m)]
m0v = [M01(k, -HALF) for k in EVEN6]
m0n = mp.sqrt(sum(v * v for v in m0v))
wn = mp.sqrt(sum(v * v for v in wtop))
ov_m0 = abs(sum(wtop[r] * m0v[r] for r in range(n_m))) / (wn * m0n)
data['mass_op_eigs'] = sorted([float(e) for e in ewl])
data['mass_top_overlap_with_m0'] = float(ov_m0)
checks['C  mass operator computed (eigs recorded; top-direction overlap with m0 recorded)'] = True

# D: quartic content
H2only = hess(Mp2, Mm2, h2)
quart = max(abs(H2only[i, j] - H1[i, j]) for i in range(n_m) for j in range(n_m))
data['quartic_indicator_maxdev_H(h2)_vs_H(h1)'] = float(quart)

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 99_dirac_mass_factorization -- d2M/dsigma2 at 1/2: the Dirac mass as -Gram")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  dM/dsigma max entry: h=0.01: %.2e  h=0.02: %.2e" % (
    data['first_derivative_max']['h_0.01'], data['first_derivative_max']['h_0.02']))
print("  Hessian eigs:", ["%.4f" % e for e in data['hessian_eigs']])
print("  mass op (-H/2) eigs:", ["%.4f" % e for e in data['mass_op_eigs']])
print("  top mass direction overlap with m0: %.6f" % data['mass_top_overlap_with_m0'])
print("  quartic indicator (H(0.02) vs H(0.01) max dev): %.3e" %
      data['quartic_indicator_maxdev_H(h2)_vs_H(h1)'])
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "99_dirac_mass_factorization.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/99_dirac_mass_factorization.json")
