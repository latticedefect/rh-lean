"""
124_sieve_massive.sage
Massive sieve test. Primes to 10000.
BrandtModule serial (can't pickle). Theta sweep vectorized with numpy
(releases GIL, uses BLAS threads). Three radius tests per prime.
OUTPUT: data only.
"""

from sage.all import *
import numpy as np
import sys

phi = float((1 + sqrt(5)) / 2)
q = 2
r_c = 1.0 / np.sqrt(q)
r_fold = r_c / phi
r_out = phi * r_c
THETA_PTS = 500
thetas = np.linspace(0, 2*np.pi, THETA_PTS)

u_circle = r_c * np.exp(-1j * thetas)
u_inside = r_fold * np.exp(-1j * thetas)
u_outside = r_out * np.exp(-1j * thetas)

def test_three_radii(evs):
    lam = np.array(evs)[:, np.newaxis]
    results = {}
    for label, u in [('circle', u_circle), ('inside', u_inside), ('outside', u_outside)]:
        u_row = u[np.newaxis, :]
        P = 1.0 - lam * u_row + q * u_row * u_row
        log_det = np.sum(np.log(np.abs(P)), axis=0)
        results[label] = float(np.exp(np.min(log_det)))
    return results

print("=" * 72)
print(" MASSIVE SIEVE — VECTORIZED, PRIMES TO 10000")
print("=" * 72)

all_primes = [p for p in primes(11, 10000)]
print(f"  {len(all_primes)} primes queued")
sys.stdout.flush()

boundary_pass = 0
inside_pass = 0
outside_pass = 0
total = 0

for p in all_primes:
    try:
        BM = BrandtModule(p)
        nn = BM.dimension()
        if nn < 3:
            continue
        B2 = BM.hecke_matrix(2)
        B_np = np.array(matrix(ZZ, nn, nn, lambda i,j: B2[i,j]), dtype=float)
        evs = np.linalg.eigvalsh(B_np).tolist()

        r = test_three_radii(evs)
        total += 1

        if r['circle'] < r['inside'] and r['circle'] < r['outside']:
            boundary_pass += 1
        if r['inside'] > 0:
            inside_pass += 1
        if r['outside'] > 0:
            outside_pass += 1

        if total % 100 == 0:
            print(f"  {total} done (p={int(p)} H={nn}) bnd={boundary_pass}/{total} in={inside_pass}/{total} out={outside_pass}/{total}")
            sys.stdout.flush()

    except Exception:
        pass

print(f"\n  RESULTS:")
print(f"  Primes tested: {total}")
print(f"  Boundary-only: {boundary_pass}/{total}")
print(f"  Inside positive: {inside_pass}/{total}")
print(f"  Outside positive: {outside_pass}/{total}")
