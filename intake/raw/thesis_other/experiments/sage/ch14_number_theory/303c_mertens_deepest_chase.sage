"""
303c_mertens_deepest_chase.sage

DEEPEST chase: push N to 5000 across multiple (beta, gamma) to discriminate
between candidate limits for alpha_N / M_N**2.

303b at N=1500 saw alpha/M_N**2 OSCILLATING in the range [3.69, 3.75]
across (beta, gamma) samples, mean 3.7223, universal to 1.54%.

Candidates within range:
  15/4 = 3.7500  (0.7% above N=1500 measurement)  -- structural: 15=dim B(167), 4=q^2
  4    = 4.0000  (7%   above N=1500 measurement)  -- if trend self-corrects further upward
  pi   = 3.1416  (16%  below)  -- excluded already
  e    = 2.7183  -- excluded
  phi^2 = 2.618 -- excluded

This script: push N from 1500 to 5000 using all 7 cores, see whether
alpha/M_N**2 settles near 15/4, near 4, or somewhere else.

Self-contained. Uses Sage's @parallel decorator for multicore.
"""

import math, time

print("=" * 78)
print("303c -- DEEPEST CHASE: alpha / M_N^2, N up to 5000, multicore (ncpus=7)")
print("=" * 78)

t_start = time.time()

# --- Worker function (each call independent, runs in its own process) ---

@parallel(ncpus=7)
def compute_alpha_task(beta, gamma, n_primes):
    """One worker call.  Sage's @parallel unpacks tuples to positional args.
    Builds its own Newforms + PRIMES; returns alpha_N(beta, gamma)."""
    import math as _math

    # Each worker rebuilds these (0.2s); cheap vs an N=5000 compute (~22s).
    N_forms_local = Newforms(167, 2, names='a')
    PRIMES_local = [int(p) for p in prime_range(2, 50000) if p != 167]

    def log_hw_local(sigma, gam, np_):
        s = complex(sigma, gam)
        log_sum = 0.0
        for ell in PRIMES_local[:np_]:
            u = complex(ell) ** (-s)
            eis = (1 - u) * (1 - ell * u)
            log_sum += _math.log(abs(eis))
            for f in N_forms_local:
                a_ell = f[ell]
                if hasattr(a_ell, 'complex_embeddings'):
                    for emb in a_ell.complex_embeddings():
                        a = complex(emb)
                        log_sum += _math.log(abs(1 - a * u + ell * u**2))
                else:
                    a = complex(float(a_ell))
                    log_sum += _math.log(abs(1 - a * u + ell * u**2))
        return log_sum

    log_qrt = log_hw_local(beta, gamma, n_primes) + log_hw_local(1 - beta, gamma, n_primes)
    log_pair = 2 * log_hw_local(0.5, gamma, n_primes)
    return (log_qrt - log_pair) / (2 * (beta - 0.5))

# --- Mertens M_N (computed in main process; tiny) ----------------------

PRIMES_MAIN = [int(p) for p in prime_range(2, 50000) if p != 167]
print(f"  {len(PRIMES_MAIN)} primes available (up to 50000)")

def mertens_sum(n_primes):
    return sum(math.log(PRIMES_MAIN[j]) / math.sqrt(PRIMES_MAIN[j])
               for j in range(n_primes))

# --- Phase 1: deep N sweep at one canonical (beta, gamma) --------------

print()
print("Phase 1.  Deep N sweep at (beta=0.60, gamma=14.135) on 7 cores...")
print()

GAMMA1 = 14.134725
BETA = 0.60
N_PHASE1 = [1500, 2000, 2500, 3000, 3500, 4000, 5000]
N_PHASE1 = [n for n in N_PHASE1 if n <= len(PRIMES_MAIN)]

phase1_tasks = [(BETA, GAMMA1, n) for n in N_PHASE1]
print(f"  Tasks: {len(phase1_tasks)}.  Distributing to 7 cores...")

t_p1 = time.time()
phase1_results = {}
# @parallel yields ((args, kwargs), result) where args is the positional tuple
for ret in compute_alpha_task(phase1_tasks):
    ((args, _kwargs), result) = ret
    beta, gamma, n_primes = args
    phase1_results[n_primes] = result
print(f"  done in {time.time() - t_p1:.1f}s")
print()

# Print Phase 1 table
print("    %5s  %14s  %12s  %14s  %14s" %
      ("N", "alpha", "M_N", "alpha/M_N^2", "alpha/(N*M_N)"))
print("    " + "-" * 66)
phase1_am2 = []
for n in sorted(phase1_results.keys()):
    a = phase1_results[n]
    M = mertens_sum(n)
    am2 = a / (M * M) if M > 0 else 0
    apn = a / (n * M) if (n > 0 and M > 0) else 0
    phase1_am2.append((n, am2))
    print(f"    {n:5d}  {a:14.2f}  {M:12.4f}  {am2:14.7f}  {apn:14.7f}")

# Step-to-step deltas
print()
print("  Step-to-step in alpha/M_N^2:")
for i in range(1, len(phase1_am2)):
    n0, v0 = phase1_am2[i-1]
    n1, v1 = phase1_am2[i]
    d = v1 - v0
    arrow = "down" if d < 0 else "up" if d > 0 else "flat"
    print(f"    N={n0} -> N={n1}: delta = {d:+.5f}  ({arrow})")

# Trend slope d(am2)/d(log N) over the last 3 steps
if len(phase1_am2) >= 4:
    pts = phase1_am2[-4:]
    log_n_avg = sum(math.log(p[0]) for p in pts) / 4
    am2_avg = sum(p[1] for p in pts) / 4
    num = sum((math.log(p[0]) - log_n_avg) * (p[1] - am2_avg) for p in pts)
    den = sum((math.log(p[0]) - log_n_avg) ** 2 for p in pts)
    slope = num / den if den > 0 else 0
    print(f"\n  Linear-fit slope d(alpha/M^2)/d(log N) over last 4 N values: {slope:+.5f}")
    if abs(slope) < 0.05:
        print("  -> Effectively FLAT at this scale.")
    else:
        print("  -> Still drifting; not yet asymptotic.")

# --- Phase 2: multiple (beta, gamma) at N = N_PHASE1[-1] ---------------

N_DEEP = N_PHASE1[-1]
print()
print()
print(f"Phase 2.  alpha/M_N^2 at N={N_DEEP} across 7 (beta, gamma) samples...")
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
phase2_tasks = [(b, g, N_DEEP) for (b, g) in SAMPLES]

t_p2 = time.time()
phase2_results = {}
for ret in compute_alpha_task(phase2_tasks):
    ((args, _kwargs), result) = ret
    b, g, n = args
    phase2_results[(b, g)] = result
print(f"  done in {time.time() - t_p2:.1f}s")
print()

M_deep = mertens_sum(N_DEEP)
print(f"  M_{N_DEEP} = {M_deep:.4f},  M_{N_DEEP}^2 = {M_deep**2:.4f}")
print()
print(f"    {'(beta, gamma)':>20s}  {'alpha':>12s}  {'alpha/M^2':>12s}")
print("    " + "-" * 50)
am2_vals = []
for (b, g) in SAMPLES:
    a = phase2_results.get((b, g))
    if a is None:
        continue
    am2 = a / (M_deep ** 2)
    am2_vals.append(am2)
    print(f"    ({b:.2f}, {g:7.3f}):  {a:12.1f}  {am2:12.7f}")

mean_am2 = sum(am2_vals) / len(am2_vals)
spread = (max(am2_vals) - min(am2_vals)) / mean_am2
print()
print(f"  mean alpha/M^2 = {mean_am2:.6f}")
print(f"  spread / mean  = {spread:.3%}")

# --- Verdict against the candidates -----------------------------------

print()
print("=" * 78)
print("VERDICT:")
print()

candidates = {
    "15/4":        15.0 / 4.0,
    "4":           4.0,
    "pi":          math.pi,
    "e":           math.e,
    "phi^2":       ((1 + math.sqrt(5))/2)**2,
    "(15-pi)/3":   (15 - math.pi) / 3,
    "11/3":        11.0 / 3.0,
    "2 sqrt(7)/3 * 3/2": math.sqrt(14),
    "7/sqrt(pi)":  7.0 / math.sqrt(math.pi),
}

print(f"  Measured mean alpha/M^2 at N={N_DEEP}: {mean_am2:.6f}")
print(f"  Sample spread across 7 (β, γ):        {spread:.3%}")
print()
print("  Distance to candidates (sorted by closeness):")
print("    %20s  %10s  %10s" % ("candidate", "value", "rel diff"))
print("    " + "-" * 44)
for name, val in sorted(candidates.items(), key=lambda kv: abs(kv[1] - mean_am2)):
    delta = abs(mean_am2 - val) / max(abs(val), 1e-9)
    marker = "  <-- closest" if delta < 0.02 else ""
    print(f"    {name:20s}  {val:10.5f}  {delta:9.3%}{marker}")

# Comparison: phase 1 trajectory vs the closest candidate
print()
print("  Phase 1 trajectory (alpha/M^2 vs N) including:")
print(f"  N      alpha/M^2     vs 15/4 ({15/4:.4f})     vs 4 ({4.0})")
for n, am2 in phase1_am2:
    d_154 = (am2 - 15/4) / (15/4)
    d_4   = (am2 - 4.0) / 4.0
    print(f"    {n:5d}  {am2:.5f}    {d_154:+8.3%}        {d_4:+8.3%}")

print()
print(f"elapsed:  {time.time() - t_start:.1f}s")
print("=" * 78)
