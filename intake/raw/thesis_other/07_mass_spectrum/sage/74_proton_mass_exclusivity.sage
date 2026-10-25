# =============================================================================
# 74_proton_mass_exclusivity.sage — proton mass formula exclusivity at p=167
#
# Computes the proton mass ratio m_p/m_e = sigma_3 * Q_b'(1) = 34 * 54 = 1836
# and verifies that this factorization is unique to p=167:
#   - sigma_3 = Tr(B^3) = 34      (3rd power sum of eigenvalues)
#   - Q_b'(1) = 54                 (derivative of orbit-b polynomial at T=1)
#   - |det B_2(167)| = 27 = dim J_3(O)
#
# Scans primes p=11..997 to test level-exclusivity of each quantity.
#
# TIER: computation-grade.
# 2026-06-29
# =============================================================================

from sage.all import (BrandtModule, PolynomialRing, QQ, ZZ,
                       identity_matrix, RealField, primes)

RF = RealField(80)
R = PolynomialRing(QQ, 'x')
x = R.gen()

print("=" * 72)
print("  PROTON MASS EXCLUSIVITY: m_p/m_e = sigma_3 * Q_b'(1) = 34 * 54")
print("=" * 72)

# =========================================================================
# S1  DETAILED COMPUTATION AT p=167
# =========================================================================

B = BrandtModule(167).hecke_matrix(2)
N = B.nrows()

# Power sums sigma_k = Tr(B^k)
sig = {k: int((B**k).trace()) for k in range(1, 7)}

# Charpoly and orbit-b polynomial
cp = R(B.charpoly())
orbit_a = (x - 3) * (x**2 + x - 1)   # Eisenstein + golden pair
Qb = cp // orbit_a
Qb_deg = Qb.degree()

# Derivative at T=1
Qb_deriv = Qb.derivative()
Qb1p = int(Qb_deriv(1))

# Determinant
det_B = int(B.det())

# Eigenvalues for display
eigs = sorted([e for e in B.eigenvalues()], reverse=True)
eigs_rounded = [round(float(e), 6) for e in eigs]

print(f"\n  p = 167,  H(167) = {N}")
print(f"  charpoly degree = {cp.degree()}")
print(f"  orbit-a: (x-3)(x^2+x-1)  [Eisenstein + golden pair]")
print(f"  orbit-b: Q_b(x) degree = {Qb_deg}")
print()
print(f"  Power sums sigma_k = Tr(B^k):")
for k in range(1, 7):
    print(f"    sigma_{k} = {sig[k]}")
print()
print(f"  Q_b'(1) = {Qb1p}")
print(f"  sigma_1 + sigma_2 = {sig[1]} + {sig[2]} = {sig[1] + sig[2]}")
print(f"  Q_b'(1) == sigma_1 + sigma_2: {Qb1p == sig[1] + sig[2]}")
print(f"  Q_b'(1) = 2 * 27 = 2 * dim J_3(O): {Qb1p == 2*27}")
print()
print(f"  |det B_2(167)| = {abs(det_B)}")
print(f"  det B_2(167) = {det_B}")
print(f"  |det| == 27 (dim J_3(O)): {abs(det_B) == 27}")
print()
print(f"  PROTON MASS RATIO:")
print(f"  sigma_3 * Q_b'(1) = {sig[3]} * {Qb1p} = {sig[3] * Qb1p}")
print(f"  PDG m_p/m_e = 1836.15267343")
print(f"  Integer part match: {sig[3] * Qb1p == 1836}")
print(f"  Fractional offset: {1836.15267343 - 1836:.8f}")
print()
print(f"  Eigenvalues: {eigs_rounded}")

assert sig[3] == 34
assert Qb1p == 54
assert sig[3] * Qb1p == 1836
assert abs(det_B) == 27

# =========================================================================
# S2  EXCLUSIVITY SCAN: Q_b'(1) across primes p=11..997
#     Q_b(x) defined as charpoly / ((x-3)(x^2+x-1)) when that division
#     is exact; otherwise record as N/A.
# =========================================================================

print("\n" + "=" * 72)
print("  EXCLUSIVITY SCAN: Q_b'(1) and sigma_3 across primes")
print("=" * 72)

scan_primes = [p for p in primes(11, 998)]

# Storage
data = []
qb1p_54_primes = []
det_27_primes = []
product_1836_primes = []

for p in scan_primes:
    try:
        Bp = BrandtModule(p).hecke_matrix(2)
    except Exception:
        continue
    Hp = Bp.nrows()
    if Hp < 3:
        continue

    sig3_p = int((Bp**3).trace())
    det_p = int(Bp.det())

    # Try to extract Q_b
    cp_p = R(Bp.charpoly())
    orbit_a_p = (x - 3) * (x**2 + x - 1)

    # Check if orbit-a divides the charpoly
    if cp_p % orbit_a_p == 0:
        Qb_p = cp_p // orbit_a_p
        qb1p_val = int(Qb_p.derivative()(1))
        has_orbit_a = True
    else:
        # Try just (x-3) factor
        if cp_p % (x - 3) == 0:
            remainder = cp_p // (x - 3)
            qb1p_val = int(remainder.derivative()(1))
            has_orbit_a = False
        else:
            qb1p_val = None
            has_orbit_a = False

    row = {
        'p': p, 'H': Hp, 'sig3': sig3_p,
        'det': det_p, 'abs_det': abs(det_p),
        'qb1p': qb1p_val, 'has_orbit_a': has_orbit_a,
    }
    data.append(row)

    if qb1p_val == 54:
        qb1p_54_primes.append(p)
    if abs(det_p) == 27:
        det_27_primes.append(p)
    if qb1p_val is not None and sig3_p * qb1p_val == 1836:
        product_1836_primes.append(p)

print(f"\n  Scanned {len(data)} primes from {scan_primes[0]} to {scan_primes[-1]}")

# =========================================================================
# S3  RESULTS: Q_b'(1) = 54 exclusivity
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  Q_b'(1) = 54  (orbit-a divides charpoly)")
print(f"{'─' * 72}")
print(f"  Primes with Q_b'(1) = 54: {qb1p_54_primes}")
print(f"  Count: {len(qb1p_54_primes)}")
if len(qb1p_54_primes) == 1 and qb1p_54_primes[0] == 167:
    print(f"  UNIQUE to p=167  [CONFIRMED]")

# Show the distribution of Q_b'(1) for primes with orbit-a
orbit_a_primes = [d for d in data if d['has_orbit_a']]
print(f"\n  Primes where orbit-a divides charpoly: {len(orbit_a_primes)}")
print(f"  {'p':>5}  {'H':>3}  {'sig3':>6}  {'Q_b1p':>6}  {'|det|':>6}  {'sig3*Q_b1p':>10}")
for d in orbit_a_primes:
    product = d['sig3'] * d['qb1p'] if d['qb1p'] is not None else None
    print(f"  {d['p']:>5}  {d['H']:>3}  {d['sig3']:>6}  {d['qb1p']:>6}  "
          f"{d['abs_det']:>6}  {product:>10}")

# =========================================================================
# S4  RESULTS: sigma_3 * Q_b'(1) = 1836 exclusivity
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  sigma_3 * Q_b'(1) = 1836  (proton mass ratio)")
print(f"{'─' * 72}")
print(f"  Primes with product = 1836: {product_1836_primes}")
print(f"  Count: {len(product_1836_primes)}")
if len(product_1836_primes) == 1 and product_1836_primes[0] == 167:
    print(f"  UNIQUE to p=167  [CONFIRMED]")

# =========================================================================
# S5  RESULTS: |det B_2(p)| = 27 exclusivity
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  |det B_2(p)| = 27  (dim J_3(O))")
print(f"{'─' * 72}")
print(f"  Primes with |det| = 27: {det_27_primes}")
print(f"  Count: {len(det_27_primes)}")

# =========================================================================
# S6  TABLE: sigma_3, Q_b'(1), det for cascade primes + nearby
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  CASCADE + NEARBY PRIMES: detailed walk-count table")
print(f"{'─' * 72}")

focus_primes = [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
                71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
                127, 131, 137, 139, 149, 151, 157, 163, 167,
                173, 179, 181, 191, 193, 197, 199]

print(f"  {'p':>5}  {'H':>3}  {'sig1':>5}  {'sig2':>5}  {'sig3':>5}  "
      f"{'Q_b1p':>6}  {'sig3*Q':>7}  {'det':>8}  {'|det|':>6}  orbit-a?")
for d in data:
    if d['p'] in focus_primes:
        product_str = str(d['sig3'] * d['qb1p']) if d['qb1p'] is not None else "---"
        qb_str = str(d['qb1p']) if d['qb1p'] is not None else "---"
        oa_str = "Y" if d['has_orbit_a'] else "N"
        # Also compute sig1, sig2 for these
        Bp = BrandtModule(d['p']).hecke_matrix(2)
        s1 = int(Bp.trace())
        s2 = int((Bp**2).trace())
        print(f"  {d['p']:>5}  {d['H']:>3}  {s1:>5}  {s2:>5}  {d['sig3']:>5}  "
              f"{qb_str:>6}  {product_str:>7}  {d['det']:>8}  {d['abs_det']:>6}  {oa_str}")

# =========================================================================
# S7  H(p)=15 PRIMES: sigma_3 and Q_b'(1)
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  ALL PRIMES WITH H(p) = 15")
print(f"{'─' * 72}")

h15_data = [d for d in data if d['H'] == 15]
print(f"  Count: {len(h15_data)}")
print(f"  {'p':>5}  {'sig3':>6}  {'Q_b1p':>6}  {'|det|':>6}  {'sig3*Q':>10}  orbit-a?")
for d in h15_data:
    product_str = str(d['sig3'] * d['qb1p']) if d['qb1p'] is not None else "---"
    qb_str = str(d['qb1p']) if d['qb1p'] is not None else "---"
    oa_str = "Y" if d['has_orbit_a'] else "N"
    print(f"  {d['p']:>5}  {d['sig3']:>6}  {qb_str:>6}  {d['abs_det']:>6}  "
          f"{product_str:>10}  {oa_str}")

# =========================================================================
# S8  SIGMA_3 DISTRIBUTION across all primes scanned
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  SIGMA_3 = Tr(B^3) DISTRIBUTION")
print(f"{'─' * 72}")

sig3_vals = {}
for d in data:
    v = d['sig3']
    if v not in sig3_vals:
        sig3_vals[v] = []
    sig3_vals[v].append(d['p'])

sig3_34_primes = sig3_vals.get(34, [])
print(f"  Primes with sigma_3 = 34: {sig3_34_primes}")
print(f"  Count: {len(sig3_34_primes)}")

# Show histogram of sigma_3 values (top 20 most common)
from collections import Counter
sig3_counter = Counter(d['sig3'] for d in data)
print(f"\n  sigma_3 value distribution (top 20):")
print(f"  {'sigma_3':>8}  {'count':>5}  example primes")
for val, cnt in sig3_counter.most_common(20):
    examples = sig3_vals[val][:5]
    print(f"  {val:>8}  {cnt:>5}  {examples}")

# =========================================================================
# S9  DETERMINANT DISTRIBUTION
# =========================================================================

print(f"\n{'─' * 72}")
print(f"  |det B_2(p)| DISTRIBUTION (top 20)")
print(f"{'─' * 72}")

det_vals = {}
for d in data:
    v = d['abs_det']
    if v not in det_vals:
        det_vals[v] = []
    det_vals[v].append(d['p'])

det_counter = Counter(d['abs_det'] for d in data)
print(f"  {'|det|':>10}  {'count':>5}  example primes")
for val, cnt in det_counter.most_common(20):
    examples = det_vals[val][:5]
    print(f"  {val:>10}  {cnt:>5}  {examples}")

print(f"\n  |det| = 27 primes: {det_vals.get(27, [])}")

# =========================================================================
# S10  SUMMARY
# =========================================================================

print(f"\n{'=' * 72}")
print(f"  SUMMARY")
print(f"{'=' * 72}")

backbone_ppm = abs(sig[3]*Qb1p - 1836.15267343)/1836.15267343 * 1e6
p_lo = scan_primes[0]
p_hi = scan_primes[-1]
n_scanned = len(data)
n_qb54 = len(qb1p_54_primes)
n_prod = len(product_1836_primes)
n_det27 = len(det_27_primes)

print()
print("  AT p=167:")
print("    sigma_1 = %d     (Tr B)" % sig[1])
print("    sigma_2 = %d    (Tr B^2)" % sig[2])
print("    sigma_3 = %d    (Tr B^3)" % sig[3])
print("    Q_b'(1) = %d    (orbit-b derivative at 1)" % Qb1p)
print("    |det B|  = %d    (dim J_3(O))" % abs(det_B))
print()
print("  PROTON MASS RATIO:")
print("    sigma_3 * Q_b'(1) = %d * %d = %d" % (sig[3], Qb1p, sig[3]*Qb1p))
print("    PDG m_p/m_e        = 1836.15267343")
print("    backbone accuracy  = %.1f ppm" % backbone_ppm)
print()
print("  Q_b'(1) DECOMPOSITION:")
print("    Q_b'(1) = sigma_1 + sigma_2 = %d + %d = %d" % (sig[1], sig[2], sig[1]+sig[2]))
print("    Q_b'(1) = 2 * dim J_3(O) = 2 * 27 = 54")
print()
print("  LEVEL-EXCLUSIVITY (primes %d..%d, n=%d):" % (p_lo, p_hi, n_scanned))
print("    Q_b'(1) = 54 at: %s   (%d prime)" % (qb1p_54_primes, n_qb54))
print("    sigma_3 * Q_b'(1) = 1836 at: %s   (%d prime)" % (product_1836_primes, n_prod))
print("    |det| = 27 at: %s   (%d prime(s))" % (det_27_primes, n_det27))

n_tests = 3
n_pass = sum([
    len(qb1p_54_primes) == 1 and qb1p_54_primes[0] == 167,
    len(product_1836_primes) == 1 and product_1836_primes[0] == 167,
    167 in det_27_primes,
])
print(f"  TESTS: {n_pass}/{n_tests} passed")
print(f"{'=' * 72}")
