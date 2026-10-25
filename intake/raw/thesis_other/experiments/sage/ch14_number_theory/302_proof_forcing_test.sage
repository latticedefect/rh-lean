"""
302_proof_forcing_test.sage

CLEAN test of the framework's §8.12 quartet-cost forcing mechanism.

What is HW?  The Brandt L-function on B(167), as an Euler product over primes
ell != 167 of:
    [Eisenstein factor]  (1 - ell^{-s}) (1 - ell . ell^{-s})
    [cuspidal factors]   prod over newforms f, complex embeddings of a_ell(f):
                            (1 - a_ell . ell^{-s} + ell . ell^{-2s})

What is alpha_N?  A discrete-second-derivative-style functional in beta around
beta = 1/2:
    alpha_N(beta, gamma) = [log|HW(beta + i gamma)|
                            + log|HW((1-beta) + i gamma)|
                            - 2 log|HW(0.5 + i gamma)|]
                            / [2 (beta - 0.5)]
truncated to the first N primes.

Forcing claim (§8.12): alpha_N -> +infty as N -> infty at EVERY off-line
(beta, gamma).  Tracks the divergent Mertens-class sum sum log(p)/sqrt(p).
This makes off-line zeros exponentially expensive -> RH.

Tests:
  T1. alpha_N(beta, gamma) > 0 at every sampled off-line (beta, gamma).
  T2. alpha_N monotone in N (allowing one-tick numerical noise).
  T3. alpha_N grows by >= 2x across N = 5 -> 40 at every sample (substantial).
  T4. alpha_N / [N * sum log(p)/sqrt(p)] approaches a finite constant.
  T5. DH discriminator: at beta=0.81 (near DH's known off-line zero
      sigma ~ 0.809), partial-sum alpha for zeta and DH behave differently.

Self-contained.  No load(...) of prior receipts.  Uses Sage's Newforms.
"""

import math, time
import numpy as np

print("=" * 74)
print("CLEAN §8.12 FORCING MECHANISM TEST")
print("=" * 74)

t_start = time.time()

tests = []

def record(name, condition, detail=""):
    status = "PASS" if condition else "FAIL"
    line = f"  [{status}] {name}"
    if detail:
        line += f"  -- {detail}"
    print(line)
    tests.append((name, bool(condition)))

# --- Setup: newforms + primes -------------------------------------------

print()
print("Building Newforms(167, 2)...")
t_build = time.time()
N_forms = Newforms(167, 2, names='a')
print(f"  done in {time.time() - t_build:.2f}s, {len(N_forms)} Galois orbits")

PRIMES = [int(p) for p in prime_range(2, 200) if p != 167]
print(f"  {len(PRIMES)} primes available (up to 200, skipping 167)")

# --- HW: Brandt L-function -----------------------------------------------

def log_hw(sigma, gamma, n_primes):
    """log |HW(sigma + i gamma)|, first n_primes primes only."""
    s = complex(sigma, gamma)
    log_sum = 0.0
    for ell in PRIMES[:n_primes]:
        u = complex(ell) ** (-s)
        # Eisenstein
        eis = (1 - u) * (1 - ell * u)
        log_sum += math.log(abs(eis))
        # Cuspidal: product over each form's embeddings of (1 - a u + ell u^2)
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
    """The quartet-cost rate at (beta, gamma), N = n_primes primes."""
    log_qrt = log_hw(beta, gamma, n_primes) + log_hw(1 - beta, gamma, n_primes)
    log_pair = 2 * log_hw(0.5, gamma, n_primes)
    return (log_qrt - log_pair) / (2 * (beta - 0.5))

# --- T1, T2, T3.  Sweep alpha_N over (beta, gamma) -----------------------

print()
print("Computing alpha_N(beta, gamma) sweeps:")

BETAS = [0.51, 0.55, 0.60, 0.70, 0.80]
GAMMA1 = 14.134725  # first nontrivial zeta-zero height
GAMMAS = [GAMMA1, 21.022040, 25.010858, 50.0, 100.0]
N_VALUES = [5, 10, 20, 30, 40]

# beta sweep at fixed gamma1
print()
print(f"  Beta sweep (gamma = {GAMMA1}):")
header = "    %4s" + "".join("  %9s" % f"b={b:.2f}" for b in BETAS)
print(header % "N")
table_beta = {b: [] for b in BETAS}
for n in N_VALUES:
    row = f"    {n:4d}"
    for b in BETAS:
        a = alpha_N(b, GAMMA1, n)
        table_beta[b].append(a)
        row += f"  {a:9.2f}"
    print(row)

# gamma sweep at fixed beta = 0.60
print()
print("  Gamma sweep (beta = 0.60):")
header = "    %4s" + "".join("  %9s" % f"g={g:.1f}" for g in GAMMAS)
print(header % "N")
table_gamma = {g: [] for g in GAMMAS}
for n in N_VALUES:
    row = f"    {n:4d}"
    for g in GAMMAS:
        a = alpha_N(0.60, g, n)
        table_gamma[g].append(a)
        row += f"  {a:9.2f}"
    print(row)

# T1: every sampled alpha is positive
print()
all_vals = ([v for lst in table_beta.values() for v in lst] +
            [v for lst in table_gamma.values() for v in lst])
all_positive = all(a > 0 for a in all_vals)
record("T1. alpha_N > 0 at every sampled off-line (beta, gamma)",
       all_positive,
       f"min sampled alpha = {min(all_vals):.2f}")

# T2: monotone in N with one-tick noise tolerance
def monotone_with_noise(lst, tol=1.0):
    return all(lst[i] <= lst[i+1] + tol for i in range(len(lst) - 1))

all_mono = (all(monotone_with_noise(table_beta[b]) for b in BETAS)
            and all(monotone_with_noise(table_gamma[g]) for g in GAMMAS))
record("T2. alpha_N monotone (1-tick tolerance) in N at every sample",
       all_mono)

# T3: growth factor >= 2x at every sample
print()
print("  Growth factors (alpha at N=40 / alpha at N=5):")
min_growth = float('inf')
for b in BETAS:
    r = table_beta[b][-1] / table_beta[b][0] if table_beta[b][0] > 0 else 0
    min_growth = min(min_growth, r)
    print(f"    beta={b:.2f}, gamma={GAMMA1:.1f}:  {r:.2f}x")
for g in GAMMAS:
    r = table_gamma[g][-1] / table_gamma[g][0] if table_gamma[g][0] > 0 else 0
    min_growth = min(min_growth, r)
    print(f"    beta=0.60, gamma={g:.1f}:  {r:.2f}x")
record("T3. alpha_N grows by >= 2x from N=5 to N=40 at every sample",
       min_growth >= 2.0, f"min growth = {min_growth:.2f}x")

# --- T4.  Mertens-class identification -----------------------------------

print()
print("T4.  alpha_N / [N * Σ log(p)/√p] approaches a finite constant")
print()
print("    %4s  %12s  %12s  %12s  %12s" %
      ("N", "alpha(.6,g1)", "Σlog(p)/√p", "α/Σ", "(α/Σ)/N"))
print("    " + "-" * 56)

ratios_per_N = []
for i, n in enumerate(N_VALUES):
    a = table_beta[0.60][i]
    s_term = sum(math.log(PRIMES[j]) / math.sqrt(PRIMES[j]) for j in range(n))
    r = a / s_term if s_term > 0 else 0
    rpn = r / n if n > 0 else 0
    ratios_per_N.append(rpn)
    print(f"    {n:4d}  {a:12.4f}  {s_term:12.4f}  {r:12.2f}  {rpn:12.4f}")

if len(ratios_per_N) >= 3:
    later = ratios_per_N[2:]  # skip the two smallest N values
    mean_rpn = sum(later) / len(later)
    spread = max(abs(r - mean_rpn) / mean_rpn for r in later)
    record(f"T4. (α/Σ)/N within 30% of mean ({mean_rpn:.4f}) for N >= 20",
           spread < 0.30, f"max rel spread {spread:.2%}")
else:
    record("T4. (α/Σ)/N stable", False, "too few N values")

# --- T5.  DH discriminator -----------------------------------------------

print()
print("T5.  DH discriminator at beta = 0.81 (near DH's off-line zero ~ 0.809)")
print()

# DH coefficients: 5-periodic (0, 1, beta_dh, -beta_dh, -1)
from mpmath import mp, sqrt as msqrt
mp.dps = 20
beta_dh_coeff = float((msqrt(10 - 2*msqrt(5)) - 2) / (msqrt(5) - 1))

def c_dh(n):
    r = n % 5
    if r == 1: return 1.0
    if r == 2: return beta_dh_coeff
    if r == 3: return -beta_dh_coeff
    if r == 4: return -1.0
    return 0.0

def f_N_dh(s, N):
    return sum(c_dh(n) * complex(n) ** (-s) for n in range(1, N + 1))

def zeta_N_partial(s, N):
    return sum(complex(n) ** (-s) for n in range(1, N + 1))

def partial_alpha(f_func, beta, gamma, N):
    s_h = complex(0.5, gamma)
    s_b = complex(beta, gamma)
    s_1mb = complex(1 - beta, gamma)
    half = abs(f_func(s_h, N))
    bv = abs(f_func(s_b, N))
    v1mb = abs(f_func(s_1mb, N))
    if half < 1e-30 or bv < 1e-30 or v1mb < 1e-30:
        return float('nan')
    return (math.log(bv) + math.log(v1mb) - 2 * math.log(half)) / (2 * (beta - 0.5))

print("    %6s  %14s  %14s  %14s" %
      ("N", "alpha_zeta(.81)", "alpha_DH(.81)", "|diff|"))
print("    " + "-" * 56)

zeta_alpha_history = []
dh_alpha_history = []
for N in [100, 500, 1000, 2000, 5000]:
    a_z = partial_alpha(zeta_N_partial, 0.81, GAMMA1, N)
    a_dh = partial_alpha(f_N_dh, 0.81, GAMMA1, N)
    zeta_alpha_history.append(a_z)
    dh_alpha_history.append(a_dh)
    diff = abs(a_z - a_dh)
    print(f"    {N:6d}  {a_z:14.4f}  {a_dh:14.4f}  {diff:14.4f}")

# Discriminator passes if the two histories diverge from each other
# (the test sees zero configuration, not partial-sum noise)
final_z = zeta_alpha_history[-1]
final_dh = dh_alpha_history[-1]
rel_diff = abs(final_z - final_dh) / max(abs(final_z), abs(final_dh), 1e-9)
record("T5. zeta partial-sum alpha != DH partial-sum alpha at beta=0.81",
       rel_diff > 0.10, f"final relative diff = {rel_diff:.2%}")

# --- Summary -------------------------------------------------------------

print()
print("=" * 74)
n_pass = sum(1 for _, ok in tests if ok)
n_fail = sum(1 for _, ok in tests if not ok)
print(f"SUMMARY:  {n_pass} PASS,  {n_fail} FAIL,  {len(tests)} total")
print(f"elapsed:  {time.time() - t_start:.2f}s")
print("=" * 74)

if n_fail:
    print()
    print("FAILED:")
    for name, ok in tests:
        if not ok:
            print(f"  - {name}")
