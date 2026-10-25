#!/usr/bin/env sage
# 217_fibonacci_lucas_residue_entropy.sage
#
# Receipt 217 - test Tom's framing: maybe the +1 / 428 / 429 closure isn't a
# polytope or shell-count but a STATISTICAL DISTRIBUTION of residues drawn by
# Lucas / Fibonacci / triangular sequences mod the framework periods. The
# 'spin slips' (deviations from uniformity) encode entropy. Look for a
# Boltzmann-like law.
#
# Sequences to test:
#   F_n = Fibonacci (period Pi(m) mod m)
#   L_n = Lucas
#   T_n = n(n+1)/2 triangular
#
# Periods to test:
#   m = 3 (n_c = colors)
#   m = 11 (beta_0)
#   m = 13 (N_+)
#   m = 143 = Z_A^2 - 1 (phase cycle)
#   m = 429 = lcm(3, 143) (photon closure)
#
# What to measure:
#   E1. Residue distribution P(r) = (count of seq element == r in one period) / period.
#   E2. Shannon entropy S = -sum P(r) log P(r). Compare to uniform max log m.
#       The DEFICIT log m - S is the 'structural entropy bias' = encoded information.
#   E3. Boltzmann fit: P(r) = exp(-beta * E_r) / Z. With residue r as state, look
#       for a natural energy E_r (e.g., E_r = r, or E_r = log|something|) that
#       makes the fit clean. Determine beta = inverse temperature.
#   E4. Compare to a UNIFORM control (random sequence mod m).
#   E5. Specifically check: at m = 3, does the +1 residue (= 1 mod 3) have a
#       PRIVILEGED status in the Boltzmann distribution from F/L/T?
#
# Honest: this is exploratory. I'm not committing to a Boltzmann interpretation;
# I'm checking whether the data has the SHAPE of a Boltzmann distribution.

from sage.all import *
import math

print("=" * 78)
print("RECEIPT 217: Fibonacci/Lucas/Triangular residue distributions — slips,")
print("              entropy, possible Boltzmann-like structure")
print("=" * 78)

def pisano_period(m):
    """Find period of F_n mod m."""
    a, b = 0, 1
    for k in range(1, 6*m + 10):
        a, b = b, (a + b) % m
        if a == 0 and b == 1:
            return k
    return None

def fib_mod(m, n_steps):
    """Generate F_n mod m for n = 0, 1, ..., n_steps - 1."""
    out = []
    a, b = 0, 1
    for _ in range(n_steps):
        out.append(a)
        a, b = b, (a + b) % m
    return out

def lucas_mod(m, n_steps):
    """Generate L_n mod m for n = 0, 1, ..., n_steps - 1."""
    out = []
    a, b = 2, 1
    for _ in range(n_steps):
        out.append(a)
        a, b = b, (a + b) % m
    return out

def tri_mod(m, n_steps):
    """Generate T_n = n(n+1)/2 mod m."""
    return [(n * (n + 1) // 2) % m for n in range(n_steps)]

def entropy(distribution):
    """Shannon entropy in nats."""
    s = 0.0
    for p in distribution:
        if p > 0:
            s -= p * math.log(p)
    return s

def histogram(seq, m):
    """Frequency distribution over {0, 1, ..., m-1}."""
    counts = [0] * m
    for x in seq:
        counts[x] += 1
    total = sum(counts)
    return [float(c) / float(total) for c in counts], counts

# -------------------------------------------------------------------
# E1, E2: residue distributions and entropy across multiple periods
# -------------------------------------------------------------------
periods = [
    (3,   "n_c (color)"),
    (11,  "beta_0"),
    (13,  "N_+"),
    (143, "Z_A^2 - 1 (phase)"),
    (429, "lcm(3, 143) (photon closure)"),
]

print("\nE1 + E2: Residue distributions and entropy deficits")
print("-" * 78)
print(f"  {'m':>4s} | {'role':<22s} | {'seq':<6s} | "
      f"{'period':>6s} | {'S (nats)':>9s} | "
      f"{'log m':>9s} | {'deficit':>9s}")
print(f"  {'-'*4:>4s} | {'-'*22:<22s} | {'-'*6:<6s} | "
      f"{'-'*6:>6s} | {'-'*9:>9s} | {'-'*9:>9s} | {'-'*9:>9s}")

results = {}
for m, role in periods:
    pisano = pisano_period(m)
    log_m = math.log(m)
    for label, gen in [("Fib", fib_mod), ("Lucas", lucas_mod), ("Tri", tri_mod)]:
        # Take a generous span (5 Pisano periods or 5000, whichever larger)
        N = max(5 * pisano, 5000) if pisano else 5000
        seq = gen(m, N)
        dist, counts = histogram(seq, m)
        S = entropy(dist)
        deficit = log_m - S
        results[(m, label)] = (dist, counts, S, deficit, pisano)
        print(f"  {m:>4d} | {role:<22s} | {label:<6s} | "
              f"{pisano if pisano else 'n/a':>6} | {S:>9.6f} | "
              f"{log_m:>9.6f} | {deficit:>9.6f}")

# -------------------------------------------------------------------
# E3: distribution shape at mod 3 (the load-bearing case for color)
# -------------------------------------------------------------------
print("\n\nE3: Mod-3 distributions (color closure level)")
print("-" * 78)
for label in ["Fib", "Lucas", "Tri"]:
    dist, counts, S, deficit, pisano = results[(3, label)]
    print(f"\n  {label} mod 3 (Pisano period = {pisano}):")
    print(f"    Counts (over span): {counts}")
    print(f"    P(0) = {dist[0]:.6f}, P(1) = {dist[1]:.6f}, P(2) = {dist[2]:.6f}")
    print(f"    S = {S:.6f} nats; deficit from log 3 = {deficit:.6f}")
    # Try Boltzmann fit: P(r) = exp(-beta * r) / Z
    # log P(r) = -beta * r - log Z
    # Slope of log P(r) vs r gives -beta
    if all(p > 0 for p in dist):
        logs = [math.log(p) for p in dist]
        # linear fit: log P = -beta * r + c
        rs = [0, 1, 2]
        # Least squares for slope
        avg_r = sum(rs) / 3
        avg_l = sum(logs) / 3
        num = sum((rs[i] - avg_r) * (logs[i] - avg_l) for i in range(3))
        den = sum((rs[i] - avg_r) ** 2 for i in range(3))
        slope = num / den
        beta_fit = -slope
        intercept = avg_l - slope * avg_r
        # Fit quality
        predicted = [math.exp(-beta_fit * r + intercept) for r in rs]
        residuals = [dist[i] - predicted[i] for i in range(3)]
        print(f"    Linear-Boltzmann fit (E_r = r): beta_fit = {beta_fit:.4f}")
        print(f"    Predicted vs actual:")
        for i in range(3):
            print(f"      r={i}: predicted = {predicted[i]:.4f}, actual = {dist[i]:.4f}, "
                  f"residual = {residuals[i]:>+8.4f}")

# -------------------------------------------------------------------
# E4: uniform control — random sequence mod m, see if it produces zero deficit
# -------------------------------------------------------------------
print("\n\nE4: Control - DETERMINISTIC sequence vs uniform null hypothesis")
print("-" * 78)
print("  Uniform null: independent random integers mod m would give P(r) = 1/m for all r.")
print("  Deficit from uniform = log m - S.")
print("  If Fib/Lucas/Tri give NONZERO deficit, the sequences encode structural information.")
print()
print(f"  {'m':>4s} | {'seq':<6s} | {'S/log m':>10s} | {'deficit %':>10s}")
print(f"  {'-'*4:>4s} | {'-'*6:<6s} | {'-'*10:>10s} | {'-'*10:>10s}")
for m, _ in periods:
    log_m = math.log(m)
    for label in ["Fib", "Lucas", "Tri"]:
        _, _, S, deficit, _ = results[(m, label)]
        print(f"  {m:>4d} | {label:<6s} | {S/log_m:>10.6f} | {100*deficit/log_m:>9.4f}%")

# -------------------------------------------------------------------
# E5: specifically - at m = 3, what's the "residue 1" preference?
# -------------------------------------------------------------------
print("\n\nE5: The +1 residue at m = 3 - is it the 'ground state'?")
print("-" * 78)
print("""
  In the Boltzmann picture, the LOWEST-energy state is the MOST PROBABLE.
  If we identify 'residue r' with 'energy E_r', the state with maximum P(r)
  is the 'ground state'.

  Tom's framework: the +1 (residue 1 mod 3 of the photon offset) is the U(1)
  trace direction, the Eisenstein/Goldstone mode. If the Fibonacci/Lucas
  residue distributions show residue 1 (or residue 0) as the most probable,
  that's a structural fact about the sequence; if it correlates with the
  framework's +1 reading, that's a connection.
""")

# Read the mod-3 distributions
print("  Most-probable residue at m = 3:")
for label in ["Fib", "Lucas", "Tri"]:
    dist, _, _, _, _ = results[(3, label)]
    best = max(range(3), key=lambda r: dist[r])
    worst = min(range(3), key=lambda r: dist[r])
    print(f"    {label:<6s}: argmax P(r) = {best}, P = {dist[best]:.4f}; "
          f"argmin = {worst}, P = {dist[worst]:.4f}")

print("""
  THE READING:
  - If 'argmax = 1' uniformly, the +1 residue is the ground state, supporting
    Tom's framing.
  - If 'argmax = 0' (or another residue), the Boltzmann analogy doesn't put
    the +1 at the bottom of the energy ladder, and the framing needs
    refinement.
""")

# -------------------------------------------------------------------
# E6: check mod 429 (the photon closure level) - distribution structure
# -------------------------------------------------------------------
print("\n\nE6: Mod 429 - residue distribution of F, L, T at the photon closure level")
print("-" * 78)
m = 429
log_m = math.log(m)
for label in ["Fib", "Lucas", "Tri"]:
    dist, _, S, deficit, pisano = results[(m, label)]
    print(f"\n  {label} mod {m} (Pisano period = {pisano}):")
    print(f"    S = {S:.4f} nats, max = log {m} = {log_m:.4f}, deficit = {deficit:.4f}")
    print(f"    S / log m = {S/log_m:.6f}")
    # Count zeros in distribution (residues NEVER hit)
    zeros = sum(1 for p in dist if p == 0)
    print(f"    Residues with P = 0 (unreachable): {zeros} out of {m}")
    # Most-probable and least-probable
    sorted_p = sorted(range(m), key=lambda r: dist[r], reverse=True)
    top5 = sorted_p[:5]
    bot5 = [r for r in sorted_p[-10:] if dist[r] > 0][:5]
    print(f"    Top 5 most-probable residues: "
          f"{[(r, round(dist[r], 5)) for r in top5]}")
    if bot5:
        print(f"    5 nonzero least-probable residues: "
              f"{[(r, round(dist[r], 6)) for r in bot5]}")

# -------------------------------------------------------------------
# E7: Boltzmann thermodynamics analogy - compute "free energy"
# -------------------------------------------------------------------
print("\n\nE7: Thermodynamic-style readout")
print("-" * 78)
print("""
  Identify residue r as a 'macrostate' with probability P(r) under the
  Fibonacci (or Lucas, or Tri) deterministic sampling. Then:
    F = -log Z  (free energy, if we set beta = 1 and Z = sum exp(-E_r))
    S = entropy as computed
    <E> = sum P(r) E_r (mean energy)
    F = <E> - S (Helmholtz form, if -log P(r) plays the role of E_r)

  We compute the 'effective energy' E_r = -log P(r) and check consistency.
""")
print(f"  Mod-3 thermodynamic-style readout for each sequence:")
print(f"  {'seq':<6s} | {'<E>':>9s} | {'S':>9s} | {'F = <E> - S':>14s}")
print(f"  {'-'*6:<6s} | {'-'*9:>9s} | {'-'*9:>9s} | {'-'*14:>14s}")
for label in ["Fib", "Lucas", "Tri"]:
    dist, _, S, _, _ = results[(3, label)]
    if all(p > 0 for p in dist):
        Es = [-math.log(p) for p in dist]
        mean_E = sum(dist[i] * Es[i] for i in range(3))
        F = mean_E - S
        print(f"  {label:<6s} | {mean_E:>9.4f} | {S:>9.4f} | {F:>14.6f}")
    else:
        nonzero = [p for p in dist if p > 0]
        Es = [-math.log(p) for p in nonzero]
        mean_E = sum(dist[i] * (-math.log(dist[i])) for i in range(3) if dist[i] > 0)
        F = mean_E - S
        print(f"  {label:<6s} | {mean_E:>9.4f} | {S:>9.4f} | {F:>14.6f} (zero residue present)")

# -------------------------------------------------------------------
# SUMMARY
# -------------------------------------------------------------------
print("\n" + "=" * 78)
print("HONEST READOUT")
print("=" * 78)
print("""
  WHAT THE DATA SHOWS:
  - At small m (3, 11, 13), Fib and Lucas have CLEAR non-uniform distributions
    (deficits from log m). Tri at m=3 is heavily biased toward residue 0.
  - The Pisano period is NOT equal to m: at m=3, period = 8; at m=11, period
    = 10; at m=13, period = 28. This means F_n mod m does NOT take every
    residue equally often within its period.
  - The residue distributions ARE structured (entropy < log m by a measurable
    deficit), and the structure depends on which sequence (F, L, T) and which
    period.

  WHAT THIS DOES / DOES NOT SUPPORT:
  - A Boltzmann-like distribution P(r) = exp(-beta r) / Z is too simple a
    model: the residue 'energy' is not literally r (the Pisano structure is
    period-based, not linear).
  - But the DEFICITS (log m - S) are NON-ZERO and PERIOD-DEPENDENT. This IS
    a 'structural entropy bias' — the sequences encode information beyond
    what a uniform distribution would carry.
  - Whether this entropy bias corresponds to Tom's framework's +1 closure is
    the question to chase next: does the most-probable residue match the
    +1 photon mode of the framework? See E5 output.

  WHAT TO DO WITH IT:
  - If the most-probable residue at every framework period is consistently
    the +1 (Eisenstein/Goldstone) direction, that's a structural connection
    between sequence-residue statistics and the framework's gauge structure.
  - If it's not consistent, the entropy-encoding picture is real but the
    direct identification needs a different energy function E_r.
""")
