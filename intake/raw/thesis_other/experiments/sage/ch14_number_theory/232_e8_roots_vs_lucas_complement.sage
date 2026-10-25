#!/usr/bin/env sage
# 232_e8_roots_vs_lucas_complement.sage
#
# Tom's catch on receipt 231:
#   - k=1: |p_1(orbit-a)| = 1 = L_1 = the C-asymmetric (matter != antimatter)
#     reading at depth 1.
#   - k=11: |p_11(orbit-a)| = 199 = L_11, and 240 - 199 = 41 where 240 is
#     the E_8 root count |Phi(E_8)|. Is 41 a complementary count
#     (E_8 roots NOT flipped by some orbit-a Galois action)?
#
# Test:
#   T1. For k = 0..20, compute |L_k| and report 240 - L_k, 248 - L_k,
#       and check whether the complement equals a framework integer.
#       (240 = root count, 248 = dim(E_8) = roots + rank.)
#   T2. Check if 240 admits a decomposition 240 = L_a + L_b for small a, b
#       (i.e., does the E_8 root count split into two Lucas numbers?).
#   T3. Check the Galois-action reading: orbit-a's eigenvalues {-phi, 1/phi}
#       have discriminant 5 = disc(Q(sqrt 5)). Compute the "orbit-a flip"
#       acting on E_8 roots IF we identify roots with elements of a lattice
#       that orbit-a can act on. This is heuristic but testable: for the
#       E_8 root system, is there a natural Z[phi]-module structure where
#       the Galois conjugation phi <-> -1/phi yields a 199 / 41 split?
#   T4. Sanity check: also test 240 - L_k for the OTHER Lucas indices
#       (8 -> 240-47 = 193, etc.) to see if k=11 specifically gives a
#       small framework-meaningful complement.

from sage.all import *

print("=" * 78)
print("RECEIPT 232: E_8 root count vs Lucas numbers — complement analysis")
print("=" * 78)

# Framework E_8 constants
root_count_E8 = 240
dim_E8 = 248
rank_E8 = 8
coxeter_E8 = 30

# Framework integers (slightly extended list)
fw_constants = {
    1: "C-odd seed L_1",
    2: "L_0 = sqrt(disc) for orbit-a",
    3: "n_c, L_2",
    4: "sigma_1, L_3",
    5: "Q(sqrt 5) discriminant",
    7: "b = frustration = L_4",
    8: "rank(E_8)",
    11: "beta_0 = L_5",
    12: "Z_A = FCC kissing",
    13: "ord(E_7 inv)?",
    16: "8D rotation degree?",
    17: "m_5",
    18: "h(E_7) = L_6",
    19: "m_6",
    24: "Leech / Niemeier dim",
    25: "S_brandt?",
    27: "h(E_6)?",
    28: "dim SO(8)",
    29: "m_8 = L_7",
    30: "h(E_8) coxeter",
    36: "Z_A^2/4 = 144/4",
    40: "?",
    41: "?",
    47: "L_8 = thermal",
    48: "BPS attractor count",
    59: "Monster prime",
    63: "phi-closure sum",
    65: "baryon prefactor numerator",
    71: "Monster prime",
    76: "L_9",
    107: "n_e electron depth",
    123: "L_10",
    137: "alpha^-1",
    144: "Z_A^2 = N_B6",
    167: "p_alpha = Brandt vacuum prime",
    197: "p_e electron prime",
    199: "L_11 twin of p_e",
    214: "gravity depth 2 n_e",
    240: "|Phi(E_8)|",
    248: "dim(E_8)",
    263: "p_mu muon prime",
    349: "p_tau tau prime",
}

def lucas(n):
    a, b = 2, 1
    if n == 0: return 2
    if n == 1: return 1
    for _ in range(n - 1):
        a, b = b, a + b
    return b

# ---------------------------------------------------------------------
# T1: 240 - L_k and 248 - L_k for k = 0..20
# ---------------------------------------------------------------------
print("\nT1: Complement analysis — 240 - L_k and 248 - L_k")
print("-" * 78)
print(f"  {'k':>3s} | {'L_k':>6s} | {'240 - L_k':>10s} | {'fw?':>30s} | {'248 - L_k':>10s} | {'fw?':>30s}")
print(f"  {'-'*3:>3s} | {'-'*6:>6s} | {'-'*10:>10s} | {'-'*30:>30s} | {'-'*10:>10s} | {'-'*30:>30s}")
for k in range(0, 21):
    Lk = lucas(k)
    diff_roots = root_count_E8 - Lk
    diff_dim = dim_E8 - Lk
    fw_roots = fw_constants.get(diff_roots, "")
    fw_dim = fw_constants.get(diff_dim, "")
    print(f"  {k:>3d} | {Lk:>6d} | {diff_roots:>10d} | {fw_roots[:30]:>30s} | {diff_dim:>10d} | {fw_dim[:30]:>30s}")

# ---------------------------------------------------------------------
# T2: Does 240 = L_a + L_b for some pair?
# ---------------------------------------------------------------------
print("\n\nT2: Lucas-pair decomposition 240 = L_a + L_b?")
print("-" * 78)
lucas_table = [lucas(k) for k in range(0, 20)]
decomps_240 = []
for a in range(0, 20):
    for b in range(a, 20):
        if lucas_table[a] + lucas_table[b] == 240:
            decomps_240.append((a, b, lucas_table[a], lucas_table[b]))
print(f"  240 = L_a + L_b decompositions: {decomps_240}")

decomps_248 = []
for a in range(0, 20):
    for b in range(a, 20):
        if lucas_table[a] + lucas_table[b] == 248:
            decomps_248.append((a, b, lucas_table[a], lucas_table[b]))
print(f"  248 = L_a + L_b decompositions: {decomps_248}")

# Also check sums of three Lucas
print("\n  Three-Lucas decompositions (a <= b <= c):")
three_decomps_240 = []
for a in range(0, 14):
    for b in range(a, 14):
        for c in range(b, 14):
            if lucas_table[a] + lucas_table[b] + lucas_table[c] == 240:
                three_decomps_240.append((a, b, c, lucas_table[a], lucas_table[b], lucas_table[c]))
print(f"  240 = L_a + L_b + L_c: {three_decomps_240[:10]}")

# Mixed Lucas-Fibonacci or Lucas times constant
print("\n  Check 240 / L_k for k = 0..15:")
for k in range(0, 16):
    if lucas_table[k] > 0 and 240 % lucas_table[k] == 0:
        print(f"    240 / L_{k} = 240 / {lucas_table[k]} = {240 // lucas_table[k]}")

# ---------------------------------------------------------------------
# T3: Does 41 have natural framework structure?
# ---------------------------------------------------------------------
print("\n\nT3: What IS 41 in the framework?")
print("-" * 78)
print(f"  41 candidates to check:")
print(f"    41 = {factor(41)} (prime)")
print(f"    41 = 1 + 5 * 8 = 1 + disc(Q(sqrt 5)) * rank(E_8) = {1 + 5*8} ?")
print(f"      Match? {41 == 1 + 5*8}")
print(f"    41 = (240 - L_11) by Tom's catch = {240 - 199}")
print(f"    41 = (248 - L_11) - rank = {248 - 199 - 8}")
print(f"    41 = thermal - 6 = 47 - 6 = {47 - 6}")
print(f"    41 = 47 - L_1 - L_2 - L_0 = 47 - 1 - 3 - 2 = {47 - 1 - 3 - 2}")
print(f"    41 = sum of L_0..L_4 minus 1 = (2+1+3+4+7) - {2+1+3+4+7-41}")
print(f"      L_0+L_1+L_2+L_3+L_4 = {2+1+3+4+7}, minus 41 = {2+1+3+4+7-41}")
print(f"    41 = h(E_8) + 11 = 30 + 11 = {30 + 11}")
print(f"    41 = h(E_8) + L_5 = 30 + 11 = {30 + 11}")

# A more interesting check: sum of orbit-a power sums (with their sign)
print(f"\n  Sum of orbit-a power sums sum(p_k) for k = 0..n:")
running = 0
for k in range(0, 15):
    pk = (-1)**k * lucas(k)
    running += pk
    label = ""
    if running == 41: label = " <- 41!"
    if running == 240: label = " <- 240!"
    print(f"    sum p_k k=0..{k}: {running}{label}")

# ---------------------------------------------------------------------
# T4: Is k=11 specifically distinguished (does 240 - L_11 land on
#     a "small" framework integer while other k don't)?
# ---------------------------------------------------------------------
print("\n\nT4: Is the k=11 complement special?")
print("-" * 78)
print(f"  For each k, |240 - L_k| / 240 (relative size of complement):")
for k in range(0, 16):
    diff = root_count_E8 - lucas(k)
    rel = abs(diff) / root_count_E8
    is_small_fw = diff in fw_constants and diff > 0 and diff < 100
    flag = " <- small fw integer" if is_small_fw else ""
    print(f"    k={k:2d}: L_k = {lucas(k):4d}, 240 - L_k = {diff:5d}, |rel| = {float(rel):.3f}{flag}")

print("\n" + "=" * 78)
print("REPORT")
print("=" * 78)
print(f"""
  T1 — complement table 240 - L_k: read above per row.
  T2 — Lucas-pair decompositions of 240: {decomps_240}
  T2 — Lucas-pair decompositions of 248: {decomps_248}
  T3 — 41 candidates: see above
  T4 — k=11 specificity: see ratio table

  No synthesis. Raw data only.
""")
