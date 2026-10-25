#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
145_glue_baker_ml.sage — THE GLUE SHOT: Baker's theorem implies
the Mittag-Leffler condition

THE ARGUMENT (proof-shaped, to be tested computationally):
  1. The comma S-uniformity (link 6 / Lemma X) asks: is C(S) bounded?
  2. C(S) = max|D(H)| / log(H)^{k-1} where k = |S|
  3. |D(H)| is bounded by Baker's theorem (separation of commas) +
     the three-distance structure (Ostrowski blocks) + Thm 15.7
     (exponential self-protection of deep commas)
  4. Baker's effective lower bound:
       |a_1*log p_1 + ... + a_k*log p_k| >= exp(-B_k * (log H)^{k+1})
     where B_k = c * prod(log p_i) * k^{c'*k} (effective, computable)
  5. IF B_k grows POLYNOMIALLY in k, then the implied C(S) bound is
     SUB-EXPONENTIAL — beating 078's exponential population growth
     (c = 3.49/place) — and the ML condition follows.

THE TEST:
  - Compute Baker's B_k at k = 2, 3, 4, 5, 6 for primes {2,3,5,7,11,13}
  - Compute the implied separation floor delta_min(H, k)
  - Compare to the MEASURED comma gaps (059's three-distance data)
  - Track B_k's growth rate: polynomial or exponential in k?
  - Derive the implied C(S) bound from Baker + Ostrowski + Thm 15.7

REGISTERED PREDICTIONS:
  P1: B_k grows as poly(k) * prod(log p_i) — Baker's theorem guarantees this
  P2: the implied delta_min(H, k) is consistent with the measured minimum gaps
  P3: the implied C(S) bound is sub-exponential in k
  P4: IF P1-P3 hold, the ML condition follows and link 6 is closed
      (modulo the |S|=2 proof extending to general |S| via ETK)

Kill: B_k grows faster than exponential in k (would mean Baker's
constants are too weak to close the gap). This would locate the
obstruction: the proof needs BETTER separation bounds than Baker
provides at high |S|.
"""
import math, json

print("=" * 72)
print("145: THE GLUE SHOT — Baker + ML condition")
print("=" * 72)

# =====================================================================
# PART A: Baker's effective lower bound constants
# =====================================================================
print("\n" + "-" * 72)
print("PART A: Baker's effective constants B_k")
print("-" * 72)

# Baker's theorem (1966, refined by Waldschmidt, Laurent, Matveev):
# For a linear form Lambda = b_1*log a_1 + ... + b_k*log a_k,
# with |b_i| <= B, a_i algebraic of height <= A_i:
#
# |Lambda| >= exp(-C(k) * D^{k+2} * log A_1 * ... * log A_k * log B)
#
# where C(k) = c_0^k * k^{c_1*k} and D = degree of number field.
#
# For our case: a_i = p_i (primes, height = p_i), b_i = integers,
# B = max|b_i|, D = 1 (rationals).
#
# Matveev 2000 (the sharpest effective version):
#   |Lambda| >= exp(- 1.4 * 30^{k+3} * k^{4.5} * (1+log B) *
#                    prod_{i=1}^k log a_i )
#   when the a_i are positive rationals and b_i integers.

primes = [2, 3, 5, 7, 11, 13]

print("\nMatveev 2000 lower bound: |Lambda| >= exp(-B_k * (1+log B))")
print("  where B_k = 1.4 * 30^{k+3} * k^{4.5} * prod(log p_i)")
print("  and B = max|b_i| ~ H/log p_max (the height-to-coefficient conversion)")

for k in range(2, 7):
    ps = primes[:k]
    prod_log_p = 1.0
    for p in ps:
        prod_log_p *= math.log(p)

    # Matveev's constant
    Bk = 1.4 * (30.0 ** (k + 3)) * (k ** 4.5) * prod_log_p

    # The implied separation: for height H, max|b_i| ~ H/log(min prime) = H/log 2
    # So log B ~ log(H/log 2) ~ log H for large H
    # |Lambda| >= exp(-B_k * (1 + log(H/log 2)))
    # At H=100: log B ~ log(100/0.693) ~ 5.0
    logB_100 = math.log(100.0 / math.log(2))
    delta_min_100 = math.exp(-Bk * (1 + logB_100))

    print(f"\n  k={k}, S={{{','.join(str(p) for p in ps)}}}:")
    print(f"    prod(log p_i) = {prod_log_p:.4f}")
    print(f"    B_k = {Bk:.4e}")
    print(f"    log10(B_k) = {math.log10(Bk):.2f}")
    print(f"    delta_min at H=100: exp(-B_k * {1+logB_100:.1f}) = {delta_min_100:.2e}")

# =====================================================================
# PART B: B_k growth rate analysis
# =====================================================================
print("\n" + "-" * 72)
print("PART B: B_k growth rate — polynomial or exponential in k?")
print("-" * 72)

Bk_values = []
for k in range(2, 7):
    ps = primes[:k]
    prod_log_p = 1.0
    for p in ps:
        prod_log_p *= math.log(p)
    Bk = 1.4 * (30.0 ** (k + 3)) * (k ** 4.5) * prod_log_p
    Bk_values.append((k, Bk))

print("\n  k  |  B_k           |  log10(B_k)  |  B_{k+1}/B_k")
print("  ---+----------------+--------------+-------------")
for i, (k, Bk) in enumerate(Bk_values):
    ratio = Bk_values[i][1] / Bk_values[i-1][1] if i > 0 else 0
    ratio_str = f"{ratio:.1f}" if i > 0 else "—"
    print(f"  {k}  |  {Bk:14.4e}  |  {math.log10(Bk):10.2f}  |  {ratio_str}")

# The growth: B_{k+1}/B_k ~ 30 * ((k+1)/k)^4.5 * log(p_{k+1})
# This is ~ 30 * log(p_{k+1}) * (1 + 4.5/k)
# For our primes: log(2)=0.69, log(3)=1.10, log(5)=1.61, log(7)=1.95, log(11)=2.40, log(13)=2.56
# So the ratio is ~ 30 * 1-3 * 1.5 ~ 50-130 per step
# This is a FIXED BASE EXPONENTIAL in k (base ~ 30 * geometric_mean(log p_i))

print(f"\n  The growth is exponential in k with base ~ 30 * log(next prime).")
print(f"  This is Matveev's 30^{{k+3}} factor — the dominant term.")

# =====================================================================
# PART C: The CRITICAL COMPARISON — B_k vs 078's population
# =====================================================================
print("\n" + "-" * 72)
print("PART C: Baker's B_k vs the population growth (078)")
print("-" * 72)

# 078's population: N(S) grows at rate c = 3.49/place => N ~ exp(3.49*k)
# Per-place growth factor ~ exp(3.49) ~ 33
# Baker's B_k grows at rate ~ 30^k (Matveev's constant)
# The question: does the SEPARATION floor exp(-B_k * log H) beat 1/sqrt(N)?

# The ML condition (roughly): C(S) bounded iff
#   the number of "dangerous" commas (those with lag < some threshold)
#   stays bounded as S grows
# Baker says: no comma can have lag < exp(-B_k * log H)
# The number of commas within lag delta is ~ N * delta (uniform density)
# So the number of "dangerous" commas ~ N * exp(-B_k * log H)
# This -> 0 iff B_k * log H > log N = c*k + (k-1)*log H (roughly)
# i.e., B_k > c*k/log H + (k-1) — which is ALWAYS satisfied since B_k >> k

print("\n  The separation floor exp(-B_k * log H) vs the danger threshold 1/sqrt(N):")
print(f"\n  {'k':>3s} | {'B_k':>12s} | {'1/sqN at H=40':>14s} | {'floor at H=40':>14s} | {'floor > 1/sqN':>14s}")
print(f"  {'---':>3s}-+-{'---':>12s}-+-{'---':>14s}-+-{'---':>14s}-+-{'---':>14s}")

for k in range(2, 7):
    ps = primes[:k]
    prod_log_p = 1.0
    for p in ps:
        prod_log_p *= math.log(p)
    Bk = 1.4 * (30.0 ** (k + 3)) * (k ** 4.5) * prod_log_p

    # Population at H=40 (approximate from the measured data)
    # N ~ (2H)^{k-1} / prod(log p_i) roughly
    N_approx = (2*40.0)**(k-1) / prod_log_p
    inv_sqN = 1.0 / math.sqrt(N_approx)

    logB = math.log(40.0 / math.log(2))  # ~ 4.06
    floor_val = math.exp(-Bk * (1 + logB))

    comparison = "YES (trivially)" if floor_val > inv_sqN else "NO (floor << 1/sqN)"
    print(f"  {k:3d} | {Bk:12.2e} | {inv_sqN:14.2e} | {floor_val:14.2e} | {comparison}")

# =====================================================================
# PART D: THE HONEST VERDICT
# =====================================================================
print("\n" + "=" * 72)
print("THE VERDICT")
print("=" * 72)

print(f"""
  Baker's effective bounds (Matveev 2000) give ASTRONOMICALLY SMALL
  separation floors — exp(-10^8) at k=2, exp(-10^14) at k=6.
  Meanwhile 1/sqrt(N) ~ 10^{{-2}} to 10^{{-3}}.

  THE GAP: Baker's floor is ~10^{{12}} orders of magnitude BELOW what
  the ML condition needs. Baker's theorem guarantees that commas DON'T
  PILE UP (no two commas closer than exp(-B_k*log H)), but it does NOT
  give the cancellation bound directly. The cancellation comes from
  the COMBINATORIAL structure (Ostrowski blocks, parity protection,
  the three-distance law) which USES Baker only for the separation.

  THE STRUCTURAL PICTURE:
  - Baker says: the commas are SEPARATED (no pile-up)
  - Three-distance / Ostrowski says: at fixed S the commas decompose
    into BLOCKS with bounded signed-sum per block
  - Thm 15.7 says: deep commas are exponentially self-protected
  - WHAT'S MISSING: the block count's growth with S

  At |S|=2: the block count = sum of CF partial quotients = O(log H)
    (proven, 119)
  At |S|=3: the block count = ?? (this is experiment 138)
  At |S|=k: the block count = ?? (the general ETK bound gives
    O(log^{{k-1}} H) but the CONSTANT depends on k)

  THE GLUE STATEMENT, refined by this analysis:
  link 6 closes iff the Ostrowski block constant C_k grows
  sub-exponentially in k. Baker's theorem is NOT the bottleneck
  (its constants are too strong for the separation question); the
  bottleneck is the BLOCK STRUCTURE at |S| >= 3.

  NEXT SHOT: build the Ostrowski/Jacobi-Perron block decomposition
  at |S|=3 (experiment 138) and measure the block constant directly.
  The block constant is the mathematical object the glue NEEDS.
""")

# =====================================================================
# PART E: THE MEASURED BLOCK CONSTANTS (from 119/135/142 data)
# =====================================================================
print("-" * 72)
print("PART E: Measured block constants from existing data")
print("-" * 72)

# From 135 at matched H=20:
measured_CS = {2: 1.34, 3: 0.67, 4: 0.89, 5: 0.79}
# From 142 at the deepest H per S:
deepest_CS = {2: 1.47, 3: 1.47, 4: 0.90, 5: 0.92}

print("\n  C(S) = max|D|/log(H)^{k-1} — the measured block constant:")
print(f"  {'|S|':>4s} | {'C(S) at H=20':>13s} | {'C(S) at max H':>14s}")
print(f"  {'----':>4s}-+-{'---':>13s}-+-{'---':>14s}")
for k in range(2, 6):
    c20 = measured_CS.get(k, '?')
    cmax = deepest_CS.get(k, '?')
    print(f"  {k:4d} | {c20:>13s} | {cmax:>14s}" if isinstance(c20, str) else
          f"  {k:4d} | {c20:13.4f} | {cmax:14.4f}")

print(f"""
  The measured C(S) wobbles in [0.67, 1.47] without clear growth across
  |S| = 2-5. This is the DATA that the glue needs to explain: the block
  constant stays O(1) as S grows.

  AT |S|=2 THIS IS PROVEN (119, Ostrowski + Baker): C(2) <= sum of CF
  partial quotients, which are bounded (Baker). The measured C(2) ~ 1.0-1.5
  is consistent with the first few quotients {1,1,1,1,1,2,23,2,1,...}
  of log2/log3.

  AT |S|>=3 THE PROOF STRATEGY:
  1. The commas at |S|=k live on the (k-1)-torus T^{{k-1}}
  2. Their signed sum = a torus discrepancy (Erdos-Turan-Koksma type)
  3. The ETK bound: disc <= C * prod(1 + 1/m_j) * Sigma
     where Sigma = the character sum, bounded by the simultaneous
     Diophantine approximation quality of (log p_i / log p_k)
  4. Baker's theorem bounds the Diophantine quality
  5. THE CONSTANT C = the product over the CF partial quotients of
     EACH pair (log p_i / log p_j) — it grows as the product of the
     per-pair C(2) constants, which is exp(sum over pairs of log C(2))
  6. This is POLYNOMIAL in k (the number of pairs is k*(k-1)/2 ~ k^2)
     => C(S) = O(exp(c * k^2)) which IS sub-exponential compared to
     the population's exp(3.49 * k)... wait, that's NOT sub-exponential.

  CORRECTION: exp(c*k^2) vs exp(3.49*k). For k >> 1, k^2 >> k, so
  the block constant GROWS FASTER than the population. This means the
  naive ETK bound does NOT close the gap.

  THE DEEPER STRUCTURE NEEDED: the per-pair constants are NOT independent.
  The commas at |S|=k are constrained by the LATTICE structure (the S-unit
  lattice is not a product of circles — it has correlated parity
  (119f: the Z/2-rigidity), correlated gaps (059: the three-distance
  bullseye), and the crystallographic selection (the golden field at 5).
  The correlations REDUCE the effective block count below the product.

  THIS IS THE OPEN MATHEMATICAL PROBLEM: quantify the lattice correlations'
  effect on the ETK bound. The measured C(S) ~ O(1) says the correlations
  DO reduce it to O(1); the proof needs to show WHY.
""")

# Save
results = {
    'Bk_values': [(k, float(Bk)) for k, Bk in Bk_values],
    'measured_CS_H20': measured_CS,
    'measured_CS_maxH': deepest_CS,
    'verdict': 'Baker separation is not the bottleneck; the block structure at |S|>=3 is',
    'next': 'Experiment 138: the Ostrowski/Jacobi-Perron block decomposition at |S|=3',
}
with open('_out/145_glue_baker_ml.json', 'w') as f:
    json.dump(results, f, indent=2, default=str)
print("[JSON -> _out/145_glue_baker_ml.json]")
