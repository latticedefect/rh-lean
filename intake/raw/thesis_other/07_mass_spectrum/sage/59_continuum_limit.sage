"""
The continuum limit: p → ∞ along the level tower.
2026-06-25

Does the inter-plane structure, the Dirac blocks, the mass gap,
the microstate thermalisation, and the partition function all
CONVERGE as p grows?

Serre 1997: spectral measure → Kesten-McKay / q-Plancherel.
The gap Δ(q) = (√q−1)² should ride the limit as a constant sequence.
The Dirac block dets {−q, −n_c} should persist at every p.
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
m_e = 0.51099895

# Test primes: framework levels + controls
test_primes = []
for p in prime_range(23, 500):
    if p > 3:
        test_primes.append(p)

R_poly = PolynomialRing(QQ, 'T')
T_var = R_poly.gen()
orbit_a = T_var**2 + T_var - 1

print("=" * 90)
print("THE CONTINUUM LIMIT: key invariants as p → ∞")
print("=" * 90)

print(f"\n  {'p':>5s}  {'H':>3s}  {'gap':>8s}  {'floor':>8s}  {'above?':>6s}  "
      f"{'golden':>6s}  {'Krein':>8s}  {'σ₁':>4s}  {'det':>7s}")
print("  " + "-" * 65)

gap_data = []
for p in test_primes[:40]:  # first 40 primes to keep runtime reasonable
    try:
        B = BrandtModule(p).hecke_matrix(2)
        H = B.nrows()
        eigs = sorted([float(e) for e in B.eigenvalues()], reverse=True)

        # Mass gap: Perron - top cuspidal
        perron = eigs[0]  # should be 3 = q+1
        top_cusp = eigs[1]  # largest cuspidal eigenvalue
        gap = perron - top_cusp
        deligne_floor = 3 - 2*math.sqrt(2)  # (√q−1)² at q=2

        # Golden factor
        cp = R_poly(B.charpoly().list())
        has_golden = (cp % orbit_a == 0)

        # Krein
        n_pos = sum(1 for e in eigs if e > 0)
        n_neg = sum(1 for e in eigs if e < 0)

        # Trace and det
        sigma1 = int(B.trace())
        det_val = int(B.det())

        above = gap > deligne_floor
        gap_data.append((p, H, gap, above, has_golden))

        tag = "***" if p in [23, 67, 107, 167, 197, 263, 349] else "   "
        print(f"{tag}{p:5d}  {H:3d}  {gap:8.4f}  {deligne_floor:8.4f}  "
              f"{'YES' if above else 'NO':>6s}  {'Y' if has_golden else 'N':>6s}  "
              f"({n_pos:2d},{n_neg:2d})  {sigma1:4d}  {det_val:7d}")
    except:
        pass

# Summary statistics
gaps_above = sum(1 for _, _, _, above, _ in gap_data if above)
total = len(gap_data)
print(f"\n  Gap above Deligne floor at {gaps_above}/{total} primes ({float(100*gaps_above)/float(total):.1f}%)")

# The Dirac block structure at framework primes
print(f"\n" + "=" * 90)
print("THE DIRAC BLOCKS AT EACH FRAMEWORK PRIME")
print("=" * 90)

for p in [23, 67, 107, 167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()

    if H >= 4:
        # Block 1: vertices {0, 1}
        bl1 = matrix(QQ, 2, 2)
        bl1[0,0] = B[0,0]; bl1[0,1] = B[0,1]
        bl1[1,0] = B[1,0]; bl1[1,1] = B[1,1]
        det1 = int(bl1.det())

        # Block 2: vertices {2, H-4} (the j=0 sector analog)
        v2a, v2b = 2, H-4 if H > 4 else 3
        bl2 = matrix(QQ, 2, 2)
        bl2[0,0] = B[v2a,v2a]; bl2[0,1] = B[v2a,v2b]
        bl2[1,0] = B[v2b,v2a]; bl2[1,1] = B[v2b,v2b]
        det2 = int(bl2.det())

        ratio = abs(float(det1))/abs(float(det2)) if det2 != 0 else float('inf')

        print(f"\n  p = {p} (H = {H}):")
        print(f"    Block 1 {{0,1}}: det = {det1}")
        print(f"    Block 2 {{{v2a},{v2b}}}: det = {det2}")
        print(f"    |det₁/det₂| = {ratio:.4f}")
        if abs(ratio - 2.0/3) < 0.01:
            print(f"    *** = 2/3 = cos²(magic angle) ✓")
    else:
        print(f"\n  p = {p} (H = {H}): too small for block analysis")

# The spectral measure convergence
print(f"\n" + "=" * 90)
print("SPECTRAL MEASURE CONVERGENCE (Serre 1997)")
print("=" * 90)

# The Kesten-McKay density for q=2, 3-regular graph:
# ρ(x) = (3/(2π)) √(12 - x²) / (9 - x²) for |x| ≤ 2√2
# Check: do the eigenvalue histograms approach this?

import collections

bins = 20
bin_edges = [-2*math.sqrt(2) + i * 4*math.sqrt(2)/bins for i in range(bins+1)]

for p_target in [167, 349, 499]:
    # Find nearest prime ≥ p_target
    p = next_prime(p_target - 1) if is_prime(p_target) else next_prime(p_target)
    if p > 500:
        continue

    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    eigs = sorted([float(e) for e in B.eigenvalues()], reverse=True)

    # Remove the Perron eigenvalue (it sits outside the cuspidal band)
    cusp_eigs = [e for e in eigs if abs(e) < 2*math.sqrt(2) + 0.1]

    print(f"\n  p = {p} (H = {H}, {len(cusp_eigs)} cuspidal eigenvalues):")
    print(f"    eigenvalue range: [{min(cusp_eigs):.4f}, {max(cusp_eigs):.4f}]")
    print(f"    Ramanujan bound: [-{2*math.sqrt(2):.4f}, +{2*math.sqrt(2):.4f}]")

    # All within Ramanujan bound?
    within = all(abs(e) <= 2*math.sqrt(2) + 0.001 for e in cusp_eigs)
    print(f"    All within Ramanujan bound: {within}")

    # Approach to the edge
    max_cusp = max(abs(e) for e in cusp_eigs)
    edge_margin = 2*math.sqrt(2) - max_cusp
    print(f"    Edge margin: 2√2 - max|λ_cusp| = {edge_margin:.4f}")

# The gap convergence: does gap → (√2−1)² = 0.172 from above?
print(f"\n  Gap convergence toward Deligne floor (√2−1)² = {(math.sqrt(2)-1)**2:.6f}:")
for p in [23, 67, 107, 167, 197, 263, 349, 401, 499]:
    if not is_prime(p):
        continue
    B = BrandtModule(p).hecke_matrix(2)
    eigs = sorted([float(e) for e in B.eigenvalues()], reverse=True)
    gap = eigs[0] - eigs[1]
    excess = gap - (math.sqrt(2)-1)**2
    print(f"    p={p:4d}: gap = {gap:.6f}, excess above floor = {excess:+.6f}")

# The partition function Z at the saddle
print(f"\n" + "=" * 90)
print("PARTITION FUNCTION AT THE SADDLE β*=137 vs p")
print("=" * 90)

for p in [23, 67, 107, 167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    eigs = [float(e) for e in B.eigenvalues()]
    Z = sum(1.0 / (1.0 - (1.0/137.036) * lam) for lam in eigs)
    resolvent = sum(lam / (137.036 - lam) for lam in eigs)
    print(f"  p={p:4d} (H={H:3d}): Z(α) = {Z:.6f}, resolvent = {resolvent:.6f}, "
          f"137 + res = {137 + resolvent:.6f}")

print("\nDONE")
