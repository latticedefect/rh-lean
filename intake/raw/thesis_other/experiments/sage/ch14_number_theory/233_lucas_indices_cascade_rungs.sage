#!/usr/bin/env sage
# 233_lucas_indices_cascade_rungs.sage
#
# Tom's catch: k=11 spine axis = Leech, framework has Viazovska/CKMRV
# documented. The dig: which orbit-a Lucas indices map to framework-named
# cascade rungs, and what does the Viazovska weight-rung table say?
#
# From thesis_final/lean/Framework/Cascade/LeechKissing.lean:
#     196560 = 240 · 7 · 9 · 13 = |Phi(E_8)| · b · h^v(F_4) · N_+
# From thesis_final/lean/Framework/Vendored/ViazovskaCCMTemplate.lean:
#     vacuum (p=167, h=15) -> cascade rung d=8 -> Viazovska weight 4 (E_8)
#     electron (p=197, h=17=m_5) -> d=16 -> weight 17 (class number)
#     muon (p=263, h=23=m_7) -> d=16 -> weight 23 (class number)
#     tau (p=349, h=29=m_8) -> d=24 -> Viazovska weight 12 (Leech)
# From thesis_final/04_substrate/chapter.md line 1694:
#     "The photon at the 24D rung is the U(1) of U(11) — the mode coherent
#      across all beta_0 = 11 spin planes of the rootless Leech vacuum"
#
# Test:
#   T1. Verify 196560 = 240 · 7 · 9 · 13 (re-attest Lean's Sage-verified fact).
#   T2. Verify the Lucas indices that land on framework cascade integers:
#       L_3=4=sigma_1, L_4=7=b, L_5=11=beta_0, L_6=18=h(E_7), L_7=29=m_8,
#       L_8=47=thermal/L_8, L_11=199 (twin of p_e=197).
#   T3. Identify each Lucas index's *cascade rung* per the framework's own
#       readings:
#         k=5 (L_5=11=beta_0): Leech rung (d=24, "spin plane count" per ch 4)
#         k=8 (L_8=47=thermal): E_8 rung (d=8, "thermal depth" per ch 12)
#         k=11 (L_11=199≈p_e): electron level
#       And test 5 + 8 + 11 = 24 (Leech dimension).
#   T4. Tabulate the kissing-number tower {K_8, K_16, K_24} and check which
#       Lucas numbers divide / appear in each:
#         K_8 = 240 = |Phi(E_8)|
#         K_16 = 4320 = 240 * 18 (= K_8 * L_6 = K_8 * h(E_7))  <-- Lucas!
#         K_24 = 196560 = 240 * 819 = K_8 * (7 * 9 * 13) = K_8 * b · h^v(F_4) · N_+
#   T5. The Viazovska weight table: vacuum weight 4 (E_4), tau weight 12 (E_12).
#       Check whether 4 and 12 line up with Lucas indices.
#       4 = L_3 = sigma_1. 12 is NOT Lucas (L_5=11, L_6=18 bracket it).
#       But weight 12 = h(F_4) · 4/3? Or 12 = Z_A (FCC kissing)?

from sage.all import *

print("=" * 78)
print("RECEIPT 233: Lucas indices and the Viazovska / Leech cascade")
print("=" * 78)

def lucas(n):
    a, b = 2, 1
    if n == 0: return 2
    if n == 1: return 1
    for _ in range(n - 1):
        a, b = b, a + b
    return b

# ---------------------------------------------------------------------
# T1: re-attest Leech kissing factorization
# ---------------------------------------------------------------------
print("\nT1: 196560 = 240 · 7 · 9 · 13 (re-attest Lean's fact)")
print("-" * 78)
prod = 240 * 7 * 9 * 13
print(f"  240 * 7 * 9 * 13 = {prod}")
print(f"  Equals 196560? {prod == 196560}")
print(f"  Decomposition: |Phi(E_8)| · b · h^v(F_4) · N_+ = {240} · {7} · {9} · {13}")
print(f"  Among these factors, 7 = L_4 = b is the only Lucas number.")

# ---------------------------------------------------------------------
# T2: which Lucas indices land on framework cascade integers?
# ---------------------------------------------------------------------
print("\n\nT2: Lucas indices landing on framework cascade/named integers")
print("-" * 78)
cascade_named = {
    3: ("sigma_1", "Brandt trace, entropy denominator"),
    4: ("b", "frustration, factor of Leech kissing"),
    7: ("b again or L_4 reading", "matter Fano line count"),
    11: ("beta_0", "QCD one-loop = Leech spin plane count (ch 4 §4.4.2)"),
    18: ("h(E_7)", "Barnes-Wall/E_8 kissing multiplier: 4320/240 = 18"),
    29: ("m_8", "8th E_8 Coxeter exponent = class number of tau prime"),
    47: ("thermal/L_8", "thermal depth, Monster supersingular prime"),
    197: ("p_e", "electron prime (Lucas L_11=199 is twin)"),
    199: ("twin p_e", "L_11 itself"),
}
print(f"  {'k':>3s} | {'L_k':>6s} | framework reading")
print(f"  {'-'*3:>3s} | {'-'*6:>6s} | ----------------")
for k in range(0, 12):
    Lk = lucas(k)
    name_tuple = cascade_named.get(Lk, ("", ""))
    print(f"  {k:>3d} | {Lk:>6d} | {name_tuple[0]:>14s}  {name_tuple[1]}")

# ---------------------------------------------------------------------
# T3: cascade-rung mapping via Lucas indices
# ---------------------------------------------------------------------
print("\n\nT3: Lucas indices mapping to cascade rungs")
print("-" * 78)
print(f"""
  Per framework readings (ch 4, ch 12):
    k=5  (L_5=11=beta_0):  Leech vacuum spin plane count -> d=24 RUNG
    k=8  (L_8=47=thermal): thermal depth, E_8 supersingular -> d=8 RUNG (E_8)
    k=11 (L_11=199):       twin of p_e=197 -> electron level

  Cascade rungs: 8 (E_8), 16 (Barnes-Wall), 24 (Leech).
  Viazovska endpoints: d=8 (E_8) and d=24 (Leech) — the two rungs where
  the magic function is fully constructed.

  Test the index sum:
""")
print(f"  5 + 8 + 11 = {5 + 8 + 11}   (Leech dimension = 24? {5+8+11 == 24})")
print(f"  3 + 5 + 8 = {3 + 5 + 8}   (Barnes-Wall dim = 16? {3+5+8 == 16})")
print(f"  3 + 5 = {3+5}            (E_8 rank or rung dim? not obvious)")

# Lucas indices map to cascade dims via what rule?
# Hypothesis: the Lucas index k corresponds to a cascade rung via the
# pattern k -> rung d where rung d = sum of preceding "framework-named"
# Lucas indices ending at k.
# Let me just present the data clean.

# ---------------------------------------------------------------------
# T4: kissing-tower decomposition
# ---------------------------------------------------------------------
print("\n\nT4: kissing tower {240, 4320, 196560} vs Lucas factors")
print("-" * 78)
K_8 = 240
K_16 = 4320
K_24 = 196560

print(f"  K(E_8) = {K_8}")
print(f"  K(Barnes-Wall_16) = {K_16}")
print(f"  K(Leech_24) = {K_24}")
print()
print(f"  K_16 / K_8 = {K_16 // K_8} = h(E_7) = L_6  (Lucas hit!)")
print(f"  K_24 / K_8 = {K_24 // K_8} = 7·9·13 = b · h^v(F_4) · N_+")
print(f"  K_24 / K_16 = {K_24 // K_16}")
print()
print(f"  Lucas divisor check for each kissing number:")
for k in range(2, 12):
    Lk = lucas(k)
    in_K8 = (K_8 % Lk == 0)
    in_K16 = (K_16 % Lk == 0)
    in_K24 = (K_24 % Lk == 0)
    print(f"    L_{k}={Lk:>4d}: divides K_8? {in_K8:5}  K_16? {in_K16:5}  K_24? {in_K24:5}")

# ---------------------------------------------------------------------
# T5: Viazovska weights and Lucas
# ---------------------------------------------------------------------
print("\n\nT5: Viazovska magic-function weights vs Lucas")
print("-" * 78)
print(f"""
  Viazovska's magic functions:
    E_8 at d=8:    f_8 has weight 4 (built from E_4 Eisenstein)
    Leech at d=24: f_24 has weight 12 (built from E_12 Eisenstein)

  Lucas check:
    weight 4 = L_3 = sigma_1 — Lucas hit at k=3
    weight 12 = NOT Lucas. L_5=11, L_6=18 bracket it.
                weight 12 = Z_A (FCC kissing) = sigma_1 · n_c

  So Viazovska weight at E_8 IS a Lucas number (L_3 = 4); at Leech it is
  not (it is Z_A = 12, the FCC kissing).

  Index correspondence:
    f_8 magic-fn weight 4 = L_3, where L_3 is the (k=3) orbit-a power sum
    f_24 magic-fn weight 12 = Z_A, the FCC kissing number
""")

# ---------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------
print("=" * 78)
print("REPORT — what the data shows, no synthesis")
print("=" * 78)
print(f"""
  T1 — Leech kissing 196560 = 240·7·9·13: verified. 7 = L_4 is one factor.
  T2 — Lucas hits k=2..8 contiguous on framework constants; k=11 hits L_11
       = 199 ≈ p_e + 2 = 197 + 2.
  T3 — Index sum identity: 5 + 8 + 11 = {5+8+11} = Leech dimension.
       k=5 (Leech spin planes), k=8 (E_8 thermal/sup-sing), k=11 (p_e twin).
  T4 — K_16/K_8 = 18 = L_6 (Lucas multiplier at Barnes-Wall rung).
       K_24/K_8 = 819 = 7·9·13 (mixed; only 7 = L_4 is Lucas).
       L_4 = 7 divides K_24. L_6 = 18 divides K_16. L_3 = 4 divides K_8.
  T5 — Viazovska weight at E_8 = 4 = L_3; at Leech = 12 = Z_A (not Lucas).

  ALL the integer identities are theorem-grade (decidable arithmetic).
  The MAPPING of Lucas indices to cascade rungs is identification-grade
  (it reads off the framework's own ch 4/12 narrative).

  WHAT'S NEW HERE vs receipts 231-232:
  - k=5 confirms as Leech-spine-axis-11 per ch 4 §4.4.2 (your catch).
  - 5 + 8 + 11 = 24 = Leech dim: novel index-sum identity, not in any
    file I read. Worth verifying as structural or coincidental.
  - The kissing-tower multipliers 240->4320->196560 multiply by 18 then
    by 7·9·13. L_6 = 18 is the Barnes-Wall-to-E_8 step (Lucas);
    Leech-to-Barnes-Wall is 7·9·13/18 = 45.5 (not integer — these
    multipliers do not compose Lucas-linearly).

  NO commit. NO tier promotion. The structural reading "Lucas indices
  3,5,8,11 mark cascade transitions" is descriptive, not derived.
""")
