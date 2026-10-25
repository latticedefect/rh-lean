"""
01_brandt_spectrum.sage
Brandt module B_2(p): spectrum, Ramanujan bound, and orbit decomposition.

Verifies §2 of "Classical RH from Wick Rotation and Ricci Flow on
Supersingular Isogeny Graphs":
  - B_2(p) is (q+1)-regular with q = 2 (row sums = 3).
  - Eisenstein eigenvalue lambda_0 = q+1 = 3 (exact).
  - Cuspidal eigenvalues satisfy |lambda_j| <= 2*sqrt(q) (Deligne).
  - Spectral gap Delta = (sqrt(q) - 1)^2 > 0.
  - At p = 167: characteristic polynomial factors as
    (T - 3)(T^2 + T - 1) * Q_12(T).
  - Orbit-a roots are 1/phi and -phi (golden pair).
  - Atkin-Lehner decomposition 15 = 13 + 2.

2026-06-27.
"""

from sage.all import *
from sage.parallel.decorate import parallel
import numpy as np

NCPUS = 7

phi = float((1 + sqrt(5)) / 2)
q = 2
RAMANUJAN_BOUND = 2 * np.sqrt(q)

print("=" * 72)
print(" BRANDT MODULE B_2(p): SPECTRUM AND RAMANUJAN BOUND")
print("=" * 72)


# ── §1  Spectrum at p = 167 ──────────────────────────────────────────

print("\n§1  SPECTRUM AT p = 167 (H = 15)")
print("-" * 60)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
n = B2.nrows()
B_mat = matrix(ZZ, n, n, lambda i, j: B2[i, j])

print(f"  Dimension H(167) = {n}")
print(f"  Row sums: {sorted(set(sum(B_mat[i, j] for j in range(n)) for i in range(n)))}")

evs = sorted(B_mat.eigenvalues(), reverse=True)
evs_float = [float(e) for e in evs]

print(f"\n  Eigenvalues (exact):")
for j, e in enumerate(evs):
    tag = ""
    ef = float(e)
    if abs(ef - 3.0) < 0.001:
        tag = "  <- Eisenstein (q+1)"
    elif abs(ef - 1/phi) < 0.001 or abs(ef + phi) < 0.001:
        tag = "  <- orbit-a (golden)"
    print(f"    lambda_{j:>2d} = {ef:>+10.6f}{tag}")


# ── §2  Ramanujan bound check ────────────────────────────────────────

print(f"\n§2  RAMANUJAN BOUND: |lambda_cusp| <= 2*sqrt(q) = {RAMANUJAN_BOUND:.6f}")
print("-" * 60)

cuspidal = [e for e in evs_float if abs(e - 3.0) > 0.01]
violations = [e for e in cuspidal if abs(e) > RAMANUJAN_BOUND + 0.001]

print(f"  Cuspidal eigenvalues: {len(cuspidal)}")
print(f"  max|lambda_cusp| = {max(abs(e) for e in cuspidal):.6f}")
print(f"  Ramanujan violations: {len(violations)}")
print(f"  Spectral gap Delta = (sqrt(q)-1)^2 = {(np.sqrt(q) - 1)**2:.6f}")


# ── §3  Characteristic polynomial factorisation ──────────────────────

print(f"\n§3  CHARACTERISTIC POLYNOMIAL FACTORISATION")
print("-" * 60)

T = polygen(QQ, 'T')
cpoly = B_mat.charpoly(T)
factors = cpoly.factor()

print(f"  char(B_2(167), T) factors over Q as:")
for fac, mult in factors:
    deg = fac.degree()
    label = ""
    if deg == 1 and fac(3) == 0:
        label = "  [Eisenstein]"
    elif deg == 2:
        label = "  [orbit-a, golden pair]"
    elif deg == 12:
        label = "  [orbit-b]"
    print(f"    ({fac})^{mult}  (degree {deg}){label}")

orbit_a = T**2 + T - 1
print(f"\n  Orbit-a polynomial: {orbit_a}")
print(f"  Discriminant: {orbit_a.discriminant()}")
print(f"  Roots: 1/phi = {1/phi:.6f}, -phi = {-phi:.6f}")
print(f"  phi = (1+sqrt(5))/2 = {phi:.10f}")


# ── §4  Atkin-Lehner involution ──────────────────────────────────────

print(f"\n§4  ATKIN-LEHNER INVOLUTION W_167")
print("-" * 60)

W = BM.hecke_matrix(167)
W_sq = W * W
is_involution = W_sq == matrix.identity(n)
print(f"  W^2 = I: {is_involution}")

W_np = np.array(matrix(ZZ, n, n, lambda i, j: W[i, j]), dtype=float)
w_evs = sorted(np.real(np.linalg.eigvals(W_np)))
n_plus = sum(1 for e in w_evs if e > 0.5)
n_minus = sum(1 for e in w_evs if e < -0.5)

print(f"  W = +1 sector: {n_plus} modes")
print(f"  W = -1 sector: {n_minus} modes")
print(f"  Decomposition: {n} = {n_plus} + {n_minus}")


# ── §5  Ramanujan check across primes ────────────────────────────────

print(f"\n§5  RAMANUJAN BOUND ACROSS PRIMES (p = 11 to 9973)")
print("-" * 60)

@parallel(ncpus=NCPUS)
def check_ramanujan(p):
    p = int(p)
    bm = BrandtModule(p)
    nn = bm.dimension()
    if nn < 3:
        return None
    b2 = bm.hecke_matrix(2)
    b_np = np.array(matrix(ZZ, nn, nn, lambda i, j: b2[i, j]), dtype=float)
    ev = np.real(np.linalg.eigvals(b_np))
    cusp = [e for e in ev if abs(e - 3.0) > 0.1]
    mx = float(max(abs(e) for e in cusp)) if cusp else 0.0
    ok = mx <= RAMANUJAN_BOUND + 0.001
    return (p, nn, mx, ok)

all_p = [int(p) for p in primes(11, 10000)]
results = [out for inp, out in check_ramanujan(all_p) if out is not None]
results.sort(key=lambda x: x[0])

passed = sum(1 for _, _, _, ok in results if ok)
failed_primes = [(p, nn, mx) for p, nn, mx, ok in results if not ok]

print(f"  {'p':>6s} {'H':>4s} {'max|cusp|':>10s} {'bound':>8s} {'pass?':>6s}")
print("  " + "-" * 40)

show_primes = {11, 23, 67, 107, 167, 197, 263, 349, 9973}
for p, nn, mx, ok in results:
    if p in show_primes or not ok:
        print(f"  {p:>6d} {nn:>4d} {mx:>10.6f} {RAMANUJAN_BOUND:>8.6f} {'YES' if ok else 'FAIL':>6s}")

print(f"\n  Tested: {len(results)} primes")
print(f"  Passed: {passed}/{len(results)}")
if failed_primes:
    print(f"  FAILURES: {failed_primes}")
else:
    print(f"  Ramanujan bound holds at every prime.")
