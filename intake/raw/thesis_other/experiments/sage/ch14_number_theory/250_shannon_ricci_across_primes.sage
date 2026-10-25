"""
EXPERIMENT 250: Shannon entropy of heat kernels on B₂(p) across primes
======================================================================
Goal: Show that Shannon entropy monotonicity (Deligne → Ramanujan → λ₁ > 0)
composes across primes into a collective convergence that tracks the
Kesten-McKay / q-Plancherel measure.

The chain:
  Per-prime: heat kernel e^{-tL}δ_v → Shannon entropy H(t) increases → second law
  Across primes: H_max = log(H(p)) grows, but H(t)/H_max converges → σ-localization
  The convergence RATE is controlled by the Deligne floor: gap ≥ (q+1) - 2√q

Tom Blackburn, 2026-06-22
"""

import time
start = time.time()

print("="*72)
print("  EXPERIMENT 250: Shannon Entropy on Supersingular Isogeny Graphs")
print("="*72)

RR = RealField(100)

# ═══════════════════════════════════════════════════════════════════
# PART 1: Heat kernel Shannon entropy at each prime
# ═══════════════════════════════════════════════════════════════════

primes_to_test = prime_range(11, 400)
# Filter to primes where BrandtModule works (p >= 5, not too slow)
test_primes = [p for p in primes_to_test if p >= 11]

print(f"\nTesting {len(test_primes)} primes from 11 to {test_primes[-1]}")
print(f"\n{'p':>5} | {'H(p)':>5} | {'p%12':>4} | {'λ₁':>8} | {'Deligne':>8} | {'gap/floor':>9} | {'H_Shannon(t=5)':>14} | {'H_max':>8} | {'ratio':>6}")
print("-"*90)

results = []
framework_primes = {167: 'vacuum', 197: 'electron', 263: 'muon', 349: 'tau'}
cascade_primes = {23: 'seed', 67: 'spacetime', 107: 'e-rung'}

for p in test_primes:
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        H_p = B.nrows()
        if H_p < 2:
            continue

        # Eigenvalues
        eigs = sorted([RR(e) for e in B.eigenvalues()], reverse=True)
        photon = eigs[0]  # should be 3
        cusp_eigs = eigs[1:]  # cuspidal

        # Spectral gap
        max_cusp = max(abs(e) for e in cusp_eigs)
        lambda_1 = float(photon - max_cusp)

        # Deligne floor
        q = 2
        deligne_floor = float((sqrt(RR(q)) - 1)^2)

        # Gap over floor ratio
        gap_ratio = lambda_1 / deligne_floor if deligne_floor > 0 else 0

        # Heat kernel at t=5 from vertex 0
        # L = 3I - B, heat kernel = e^{-tL} = e^{-3t} e^{tB}
        # For Shannon entropy, use the probability distribution p_j(t) = |(e^{-tL})_{0j}|^2 / Z
        # On a 3-regular graph, the lazy random walk transition matrix is P = B/3
        # After t steps: P^t gives the distribution

        t_val = 5
        P = matrix(RR, B) / RR(3)  # transition matrix
        Pt = P^t_val  # t-step distribution

        # Distribution from vertex 0
        dist = [float(Pt[0, j]) for j in range(H_p)]
        dist_sum = sum(dist)
        dist = [d/dist_sum for d in dist]  # normalize

        # Shannon entropy
        import math
        H_shannon = -sum(d * math.log(d) for d in dist if d > 1e-50)
        H_max_val = math.log(H_p)
        ratio = H_shannon / H_max_val if H_max_val > 0 else 0

        # Tag framework primes
        tag = ""
        if p in framework_primes:
            tag = f" ★ {framework_primes[p]}"
        elif p in cascade_primes:
            tag = f" ● {cascade_primes[p]}"

        print(f"{p:5d} | {H_p:5d} | {p%12:4d} | {lambda_1:8.4f} | {deligne_floor:8.4f} | {gap_ratio:9.3f} | {H_shannon:14.6f} | {H_max_val:8.4f} | {ratio:6.4f}{tag}")

        results.append({
            'p': p, 'H_p': H_p, 'mod12': p % 12,
            'lambda_1': lambda_1, 'deligne_floor': deligne_floor,
            'gap_ratio': gap_ratio, 'H_shannon': H_shannon,
            'H_max': H_max_val, 'ratio': ratio
        })

    except Exception as e:
        pass

# ═══════════════════════════════════════════════════════════════════
# PART 2: Analysis — what converges and what doesn't
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'='*72}")
print("  ANALYSIS")
print(f"{'='*72}")

# Shannon ratio convergence
ratios = [r['ratio'] for r in results]
mean_ratio = sum(ratios) / len(ratios)
var_ratio = sum((r - mean_ratio)^2 for r in ratios) / len(ratios)

print(f"\n  Shannon entropy ratio H(t=5)/H_max across {len(results)} primes:")
print(f"    Mean  = {mean_ratio:.6f}")
print(f"    Stdev = {sqrt(var_ratio):.6f}")
print(f"    Min   = {min(ratios):.6f}")
print(f"    Max   = {max(ratios):.6f}")

# Gap/floor ratio
gap_ratios = [r['gap_ratio'] for r in results]
mean_gap = sum(gap_ratios) / len(gap_ratios)
print(f"\n  Spectral gap / Deligne floor across primes:")
print(f"    Mean gap/floor = {mean_gap:.4f}")
print(f"    All > 1? {all(g > 1.0 for g in gap_ratios)}")
print(f"    Min gap/floor = {min(gap_ratios):.4f}")

# Mod-12 analysis
print(f"\n  Mod-12 structure:")
for res in [1, 5, 7, 11]:
    subset = [r for r in results if r['mod12'] == res]
    if subset:
        mean_r = sum(r['ratio'] for r in subset) / len(subset)
        mean_g = sum(r['gap_ratio'] for r in subset) / len(subset)
        dirac = "★ DIRAC" if res == 11 else ""
        print(f"    p ≡ {res:2d} (mod 12): {len(subset):3d} primes, mean ratio = {mean_r:.4f}, mean gap/floor = {mean_g:.3f}  {dirac}")


# ═══════════════════════════════════════════════════════════════════
# PART 3: The Ramanujan circle test — all cuspidal eigenvalues
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'='*72}")
print("  RAMANUJAN CIRCLE: All cuspidal eigenvalues bounded by 2√q")
print(f"{'='*72}")

violations = 0
total_cusp = 0
for r in results:
    p = r['p']
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    eigs = B.eigenvalues()
    cusp = [e for e in eigs if e != 3]
    total_cusp += len(cusp)
    for e in cusp:
        if abs(RR(e)) > 2*sqrt(RR(2)) + 0.0001:
            violations += 1

print(f"\n  Total cuspidal eigenvalues tested: {total_cusp}")
print(f"  Violations of |λ| ≤ 2√2: {violations}")
print(f"  Deligne's theorem: {'CONFIRMED' if violations == 0 else 'VIOLATED'} across {len(results)} primes")

elapsed = time.time() - start
print(f"\n  Elapsed: {elapsed:.1f}s")
