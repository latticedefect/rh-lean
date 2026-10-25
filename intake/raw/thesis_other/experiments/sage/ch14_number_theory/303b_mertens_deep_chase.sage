"""
303b_mertens_deep_chase.sage

DEEP chase of (alpha_N / M_N**2)  vs  N, pushing N to ~1500 primes.

Tentative hypothesis: at large enough N, alpha_N / M_N**2 stabilizes
to a finite constant (Tom's intuition: "we see a change and then it
corrects itself").  If so, this is the actual asymptotic scaling.

  M_N = sum_{p_j, j=1..N} log(p_j) / sqrt(p_j)

By PNT-class estimates, M_N ~ 2 sqrt(N log N) at large N.
So alpha_N / M_N**2 stabilizing means alpha_N ~ const * N log N.

303 saw alpha/M_N**2 going  5.12 -> 5.66 -> 4.58 -> ... -> 3.84
across N=10..300.  Still drifting downward at N=300, slope ~ 0.12 per
N=100 step at the right end.  Need much larger N to resolve.

Self-contained.
"""

import math, time

print("=" * 76)
print("303b — DEEP MERTENS CHASE: alpha / M_N**2 to N ~ 1500")
print("=" * 76)

t_start = time.time()

print()
print("Building Newforms(167, 2)...")
t_build = time.time()
N_forms = Newforms(167, 2, names='a')
print(f"  done in {time.time() - t_build:.2f}s")

PRIME_BOUND = 50000
PRIMES = [int(p) for p in prime_range(2, PRIME_BOUND) if p != 167]
print(f"  {len(PRIMES)} primes available (up to {PRIME_BOUND}, skipping 167)")

def mertens_sum(n_primes):
    return sum(math.log(PRIMES[j]) / math.sqrt(PRIMES[j])
               for j in range(n_primes))

def log_hw(sigma, gamma, n_primes):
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

GAMMA1 = 14.134725
BETA = 0.60

# Deep N values, geometric-ish progression
N_VALUES = [50, 100, 200, 400, 600, 800, 1000, 1250, 1500]
N_VALUES = [n for n in N_VALUES if n <= len(PRIMES)]

print()
print(f"Phase 1.  Deep sweep at (beta={BETA}, gamma={GAMMA1}):")
print()
print("    %5s  %12s  %12s  %12s  %12s  %12s  %s" %
      ("N", "alpha", "M_N", "α/M_N²", "α/(N·M_N)", "α/M_N", "time"))
print("    " + "-" * 88)

deep = []
for n in N_VALUES:
    t_n = time.time()
    a = alpha_N(BETA, GAMMA1, n)
    M_n = mertens_sum(n)
    am2 = a / (M_n * M_n) if M_n > 0 else 0
    apn = a / (n * M_n) if (n > 0 and M_n > 0) else 0
    am = a / M_n if M_n > 0 else 0
    dt = time.time() - t_n
    deep.append((n, a, M_n, am2, apn, am))
    print(f"    {n:5d}  {a:12.2f}  {M_n:12.4f}  {am2:12.6f}  "
          f"{apn:12.6f}  {am:12.4f}  {dt:5.1f}s")

# Differences in α/M_N² across consecutive N
print()
print("  Step-to-step change in α/M_N²:")
for i in range(1, len(deep)):
    n0, _, _, am2_0, _, _ = deep[i-1]
    n1, _, _, am2_1, _, _ = deep[i]
    delta = am2_1 - am2_0
    rel = delta / am2_0 if am2_0 != 0 else 0
    arrow = "↓" if delta < 0 else "↑" if delta > 0 else "="
    print(f"    N={n0} -> N={n1}: Δ(α/M²) = {delta:+.6f} ({rel:+.2%}) {arrow}")

# Trend slope on log scale: does α/M_N² level off?
print()
print("  Looking at (α/M_N²) on log-N axis:")
log_n_vals = [math.log(d[0]) for d in deep]
am2_vals = [d[3] for d in deep]
# Successive slopes between adjacent points
print("    slopes d(α/M²)/d(log N):")
for i in range(1, len(deep)):
    slope = (am2_vals[i] - am2_vals[i-1]) / (log_n_vals[i] - log_n_vals[i-1])
    print(f"      between N={deep[i-1][0]:4d} and N={deep[i][0]:4d}: {slope:+.4f}")

# --- Phase 2.  Multi-(beta, gamma) at one deep N -----------------------

print()
print()
print(f"Phase 2.  α/M_N² at N={N_VALUES[-1]} across multiple (β, γ):")
print()

SAMPLES = [
    (0.51, GAMMA1),
    (0.55, GAMMA1),
    (0.60, GAMMA1),
    (0.70, GAMMA1),
    (0.60, 21.022040),
    (0.60, 50.0),
    (0.60, 100.0),
]
N_FINAL = N_VALUES[-1]
M_final = mertens_sum(N_FINAL)
print(f"    M_{N_FINAL} = {M_final:.4f},  M_{N_FINAL}² = {M_final**2:.4f}")
print()
print(f"    {'(β, γ)':>20s}    α       α/M²       α/(N·M)")
print("    " + "-" * 60)

am2_samples = []
for beta, gamma in SAMPLES:
    a = alpha_N(beta, gamma, N_FINAL)
    am2 = a / (M_final ** 2)
    apn = a / (N_FINAL * M_final)
    am2_samples.append(am2)
    print(f"    ({beta:.2f}, {gamma:7.3f}):  {a:10.1f}  {am2:8.5f}  {apn:9.5f}")

print()
mean_am2 = sum(am2_samples) / len(am2_samples)
spread_am2 = (max(am2_samples) - min(am2_samples)) / mean_am2
print(f"  At N = {N_FINAL}:")
print(f"    mean α/M² = {mean_am2:.5f}")
print(f"    spread / mean = {spread_am2:.2%}")
print(f"    (4/π = {4/math.pi:.5f},  4/φ² = {4/((1+math.sqrt(5))/2)**2:.5f},  2 = {2.0:.5f},  3 = {3.0:.5f})")

# --- Verdict ----------------------------------------------------------

print()
print("=" * 76)
print("VERDICT:")
final_am2 = deep[-1][3]
penult_am2 = deep[-2][3] if len(deep) >= 2 else final_am2
slope_at_end = (final_am2 - penult_am2) / (math.log(deep[-1][0]) - math.log(deep[-2][0]))
print(f"  α/M_N² at largest N tested (N={deep[-1][0]}): {final_am2:.5f}")
print(f"  step slope d(α/M²)/d(logN) at the end: {slope_at_end:+.4f}")
if abs(slope_at_end) < 0.05:
    print("  -> α/M_N² has FLATTENED.  Asymptotic constant ≈ {:.4f}".format(final_am2))
elif slope_at_end < 0:
    print("  -> α/M_N² still DECREASING at end of range.  No convergence.")
else:
    print("  -> α/M_N² INCREASING at end (unexpected — would change shape).")

# Test the candidate constants
print()
print("  Nearby structural numbers (for the most-stable α/M² at largest N):")
candidates = {
    "2 sqrt(2)":  2.0 * math.sqrt(2.0),
    "pi":         math.pi,
    "e":          math.e,
    "phi^2":      ((1 + math.sqrt(5))/2)**2,
    "sqrt(7)":    math.sqrt(7),
    "4":          4.0,
    "4/pi":       4/math.pi,
    "ln(13)":     math.log(13),
}
for name, val in sorted(candidates.items(), key=lambda kv: abs(kv[1] - final_am2)):
    delta = abs(final_am2 - val) / max(abs(val), 1e-9)
    print(f"    {name:14s} = {val:.5f}    delta = {delta:.2%}")

print()
print(f"elapsed:  {time.time() - t_start:.2f}s")
print("=" * 76)
