"""
303_mertens_constant_chase.sage

CHASE: does  (alpha_N(beta, gamma) / [N * Sigma log(p)/sqrt(p)])
converge to 2 sqrt(2) at large N?

Tentative hypothesis (flagged in 302 at small N): the §8.12 forcing's
Mertens-class scaling constant might equal 2 sqrt(2) = 2.8284... (the
Deligne / Ramanujan bound for T_2 cuspidal eigenvalues on B(167)).
At small N the small sample agreed to within ~0.3%, but the trend was
DECREASING from 3.45 at N=20 to 2.40 at N=40, so the "agreement" may
have been mid-trajectory accident.

This script does the right thing: extend N to large values and watch
the convergence.  Tests at multiple (beta, gamma) to see if the limit
is universal (a constant) or depends on the sample point (a function).

Self-contained.  No load(...).
"""

import math, time
import numpy as np

print("=" * 76)
print("303 — MERTENS SCALING CONSTANT CHASE")
print("=" * 76)

t_start = time.time()

# --- Setup --------------------------------------------------------------

print()
print("Building Newforms(167, 2)...")
t_build = time.time()
N_forms = Newforms(167, 2, names='a')
print(f"  done in {time.time() - t_build:.2f}s")

# Wider prime range to enable large N
PRIME_BOUND = 5000
PRIMES = [int(p) for p in prime_range(2, PRIME_BOUND) if p != 167]
print(f"  {len(PRIMES)} primes available (up to {PRIME_BOUND}, skipping 167)")

# Pre-compute Σ log(p)/√p out to all primes (Mertens-class)
def mertens_sum(n_primes):
    return sum(math.log(PRIMES[j]) / math.sqrt(PRIMES[j])
               for j in range(n_primes))

# --- HW + alpha_N -------------------------------------------------------

def log_hw(sigma, gamma, n_primes):
    """log |HW(sigma + i gamma)| using the first n_primes primes."""
    s = complex(sigma, gamma)
    log_sum = 0.0
    for ell in PRIMES[:n_primes]:
        u = complex(ell) ** (-s)
        eis = (1 - u) * (1 - ell * u)
        log_sum += math.log(abs(eis))
        for f in N_forms:
            a_ell = f[ell]
            if hasattr(a_ell, 'complex_embeddings'):
                for emb in a_ell.complex_embeddings():
                    a = complex(emb)
                    log_sum += math.log(abs(1 - a * u + ell * u**2))
            else:
                a = complex(float(a_ell))
                log_sum += math.log(abs(1 - a * u + ell * u**2))
    return log_sum

def alpha_N(beta, gamma, n_primes):
    log_qrt = log_hw(beta, gamma, n_primes) + log_hw(1 - beta, gamma, n_primes)
    log_pair = 2 * log_hw(0.5, gamma, n_primes)
    return (log_qrt - log_pair) / (2 * (beta - 0.5))

# --- N sweep at one canonical (beta, gamma) ----------------------------

print()
print("Phase 1.  Long N sweep at beta=0.60, gamma=14.1347...")
print()

GAMMA1 = 14.134725
BETA_REF = 0.60
N_RANGE = [10, 20, 40, 60, 80, 100, 150, 200, 300]
N_RANGE = [n for n in N_RANGE if n <= len(PRIMES)]

ref_2sqrt2 = 2.0 * math.sqrt(2.0)

print(f"  Target reference: 2 sqrt(2) = {ref_2sqrt2:.6f}")
print()
print("    %5s  %14s  %14s  %14s  %14s" %
      ("N", "alpha", "M_N=Σlog/√p", "alpha/M_N", "(alpha/M_N)/N"))
print("    " + "-" * 70)

trajectory = []
for n in N_RANGE:
    t_n = time.time()
    a = alpha_N(BETA_REF, GAMMA1, n)
    M_n = mertens_sum(n)
    rho = a / M_n if M_n > 0 else 0
    rho_per_N = rho / n if n > 0 else 0
    trajectory.append((n, a, M_n, rho, rho_per_N))
    print(f"    {n:5d}  {a:14.4f}  {M_n:14.4f}  {rho:14.4f}  "
          f"{rho_per_N:14.6f}    ({time.time() - t_n:.2f}s)")

print()
print("  Convergence behavior of (alpha / M_N) / N:")
final_rpN = trajectory[-1][4]
print(f"    final (N={trajectory[-1][0]}): {final_rpN:.6f}")
print(f"    target 2 sqrt(2):              {ref_2sqrt2:.6f}")
print(f"    relative diff from 2 sqrt(2):  {abs(final_rpN - ref_2sqrt2) / ref_2sqrt2:.2%}")

# Trend direction
if len(trajectory) >= 3:
    rpN_vals = [t[4] for t in trajectory]
    print(f"    last 3 (α/M)/N: {rpN_vals[-3]:.4f}, {rpN_vals[-2]:.4f}, "
          f"{rpN_vals[-1]:.4f}")
    if rpN_vals[-1] < rpN_vals[-2] < rpN_vals[-3]:
        print("    trend: DECREASING")
    elif rpN_vals[-1] > rpN_vals[-2] > rpN_vals[-3]:
        print("    trend: INCREASING")
    else:
        print("    trend: NON-MONOTONE")

# Try a different normalization: alpha / M_N (without /N).
# If this stabilizes, then alpha ~ const * M_N, not const * N * M_N.
print()
print("  Alternative: alpha / M_N (without dividing by N):")
print("    " + "  ".join(f"N={t[0]}: {t[3]:.2f}" for t in trajectory))

# Try yet another: alpha / N (without M_N).
# If this stabilizes, then alpha ~ const * N.
print()
print("  Alternative: alpha / N (linear-in-N):")
for n, a, M_n, rho, rho_per_N in trajectory:
    print(f"    N={n}:  alpha/N = {a/n:.4f}")

# Try alpha / (N * sqrt(M_N))?  Or alpha / M_N^2?  Whatever shape fits.
print()
print("  Alternative: alpha / M_N^2:")
for n, a, M_n, rho, rho_per_N in trajectory:
    print(f"    N={n}:  alpha / M_N^2 = {a / (M_n*M_n):.4f}")

# --- Phase 2: same N sweep at OTHER (beta, gamma) to test universality

print()
print()
print("Phase 2.  (alpha / M_N) / N at MULTIPLE (beta, gamma) at large N:")
print()

LARGE_N_VALUES = [60, 100, 150, 200]
LARGE_N_VALUES = [n for n in LARGE_N_VALUES if n <= len(PRIMES)]
SAMPLES = [
    (0.51, GAMMA1),
    (0.55, GAMMA1),
    (0.60, GAMMA1),
    (0.70, GAMMA1),
    (0.60, 21.022040),
    (0.60, 50.0),
    (0.60, 100.0),
]

print(f"    {'(beta, gamma)':>20s}  " + "  ".join(f"N={n}" for n in LARGE_N_VALUES))
universality_table = []
for beta, gamma in SAMPLES:
    row_vals = []
    for n in LARGE_N_VALUES:
        a = alpha_N(beta, gamma, n)
        M_n = mertens_sum(n)
        rpN = (a / M_n) / n if (M_n > 0 and n > 0) else 0
        row_vals.append(rpN)
    universality_table.append((beta, gamma, row_vals))
    cells = "  ".join(f"{v:6.4f}" for v in row_vals)
    print(f"    ({beta:.2f}, {gamma:7.3f}):  {cells}")

print()
print("  At the LARGEST N tested, comparing across samples:")
final_col = [(beta, gamma, vals[-1]) for beta, gamma, vals in universality_table]
final_vals = [v for _, _, v in final_col]
mean_final = sum(final_vals) / len(final_vals)
print(f"    mean (alpha/M)/N at N={LARGE_N_VALUES[-1]}:  {mean_final:.4f}")
print(f"    target 2 sqrt(2):                {ref_2sqrt2:.4f}")
print(f"    max sample:                      {max(final_vals):.4f}")
print(f"    min sample:                      {min(final_vals):.4f}")
spread = (max(final_vals) - min(final_vals)) / mean_final
print(f"    range / mean:                    {spread:.2%}")
print(f"    rel diff (mean vs 2 sqrt(2)):    "
      f"{abs(mean_final - ref_2sqrt2) / ref_2sqrt2:.2%}")

# --- Verdict ---------------------------------------------------------

print()
print("=" * 76)
print("VERDICT:")
print(f"  At N = {LARGE_N_VALUES[-1]} primes:")
print(f"    measured (alpha / Sigma log(p)/sqrt(p)) / N  =  {mean_final:.4f}")
print(f"    2 sqrt(2)                                   =  {ref_2sqrt2:.4f}")
rel = abs(mean_final - ref_2sqrt2) / ref_2sqrt2
if rel < 0.02:
    print(f"    rel diff {rel:.2%}: PLAUSIBLE 2 sqrt(2) candidate, chase further.")
elif rel < 0.10:
    print(f"    rel diff {rel:.2%}: CLOSE but not tight; could be alternative.")
else:
    print(f"    rel diff {rel:.2%}: NOT 2 sqrt(2); the constant is something else.")

# Suggest alternatives
print()
print("  Other constants for comparison:")
candidates = {
    "2 sqrt(2)":  2.0 * math.sqrt(2.0),
    "pi":         math.pi,
    "e":          math.e,
    "phi^2":      ((1 + math.sqrt(5))/2)**2,
    "sqrt(7)":    math.sqrt(7),
    "2 + e/4":    2 + math.e / 4,
    "log(20)":    math.log(20),
    "ln(13)":     math.log(13),
}
for name, val in sorted(candidates.items(), key=lambda kv: abs(kv[1] - mean_final)):
    delta = abs(mean_final - val) / mean_final
    print(f"    {name:14s} = {val:.4f}    delta = {delta:.2%}")

print()
print(f"elapsed:  {time.time() - t_start:.2f}s")
print("=" * 76)
