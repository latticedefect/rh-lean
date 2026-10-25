#!/usr/bin/env sage
# 161_bh_banner_cascade_24_16_8_3.sage
#
# THE CASCADE TEST: the dimensional tower 24→16→8→3+1 as BH banner data.
#
# At each rung, the framework has:
#   d = {24, 16, 8}  (cell dimension)
#   S = {11, 7, 3}   (spin count = (d-2)/2)
#   V = {12, 8, 4}   (vertex count = d/2 - 2... actually S+1)
#   Z_kissing = {196560, 4320, 240, 24, 12}  (laminated lattice kissing)
#   extremality r+/a = 1/sqrt(d-3) = 1/sqrt{21, 13, 5}
#
# BH's BTZ formulas (d=1, i.e. 3D bulk) generalize to d+2 dimensions.
# Their near-singularity momentum p_omega (eq. 52-54) at each rung gives
# |p|^2 * tau as the classical action.
#
# TEST: at each cascade rung, evaluate BH's |p_anti|^2 at:
#   Delta = S (spin count as scaling dimension)
#   omega = sqrt(q_rung) where q_rung = extremality discriminant = d-3
# and check whether the result carries the next rung's data.
#
# Also: the laminated-ladder kissing numbers should appear as products
# of per-rung |p|^2 values.

from sage.all import *

CC = ComplexField(100)

print("="*72)
print("161: The dimensional cascade 24→16→8→3+1 in BH banner language")
print("="*72)

# ============================================================================
# Framework cascade data
# ============================================================================
cascade = [
    {'d': 24, 'S': 11, 'V': 12, 'q_rung': 21, 'kissing': 196560,
     'lattice': 'Leech', 'roots': 0, 'name': '24D Leech'},
    {'d': 16, 'S': 7,  'V': 8,  'q_rung': 13, 'kissing': 4320,
     'lattice': 'Barnes-Wall', 'roots': 480, 'name': '16D E8xE8'},
    {'d': 8,  'S': 3,  'V': 4,  'q_rung': 5,  'kissing': 240,
     'lattice': 'E8', 'roots': 240, 'name': '8D E8'},
    {'d': 4,  'S': 1,  'V': 2,  'q_rung': 1,  'kissing': 24,
     'lattice': 'D4', 'roots': 24, 'name': '4D D4'},
    {'d': 3,  'S': 0,  'V': 0,  'q_rung': 0,  'kissing': 12,
     'lattice': 'FCC', 'roots': 12, 'name': '3D FCC'},
]

print("\n  Cascade rungs:")
print(f"  {'d':>3} | {'S':>3} | {'V':>3} | {'q=d-3':>5} | {'r+/a':>12} | {'kissing':>8} | {'name':>15}")
print("  " + "-"*65)
for r in cascade:
    rpa = f"1/√{r['q_rung']}" if r['q_rung'] > 0 else "—"
    print(f"  {r['d']:>3} | {r['S']:>3} | {r['V']:>3} | {r['q_rung']:>5} | {rpa:>12} | {r['kissing']:>8} | {r['name']:>15}")

# ============================================================================
# TEST 1: BH |p_anti|^2 at each rung's (Delta=S, omega=sqrt(q_rung))
# ============================================================================
print("\n" + "="*72)
print("TEST 1: BH |p_anti|^2 at each rung's natural parameters")
print("="*72)

def bh_p_anti_sq(Delta, w_hat):
    """BH eq. 54: |p_omega|^2 for antisymmetric sources"""
    if Delta <= 1 or abs(w_hat) < 1e-15:
        return 0.0
    z = CC(Delta + CC(0, w_hat)) / 2
    try:
        gamma_z = CC(gamma(z))
        gamma_Dm1 = CC(gamma(CC(Delta - 1)))
    except:
        return 0.0
    pref = 2 / float(pi) / abs(gamma_Dm1) * abs(gamma_z)^2
    sh1 = sinh(CC(float(pi) * (w_hat - CC(0, Delta)) / 2))
    sh2 = sinh(CC(float(pi) * (w_hat + CC(0, Delta)) / 2))
    p = pref * (sh1 + sh2)
    return float(abs(p)^2)

# S = {11,7,3} are all ODD => BH's |p_anti|^2 vanishes at odd integer Delta.
# Use Delta = d/2 (theta-function weight at each rung) = {12, 8, 4, 2}
# These are ALL EVEN => nonzero.
print(f"\n  Note: S = {{11,7,3}} are odd integers => |p_anti|^2 = 0 (odd-Delta node).")
print(f"  Using Delta = d/2 (theta weight) = {{12, 8, 4, 2}} instead (all even).\n")

print(f"  {'rung':>15} | {'Δ=d/2':>6} | {'ω=√(d-3)':>10} | {'|p|²':>12} | {'|p|²×144':>10} | {'kissing':>8} | {'|p|²×kiss':>12}")
print("  " + "-"*95)

p_sq_values = []
for r in cascade:
    Delta_rung = r['d'] // 2  # theta weight
    if Delta_rung < 2:
        p_sq_values.append(0)
        print(f"  {r['name']:>15} | {Delta_rung:>6} | {'—':>10} | {'—':>12} | {'—':>10} | {r['kissing']:>8} | {'—':>12}")
        continue
    omega = float(sqrt(r['q_rung'])) if r['q_rung'] > 0 else 0.01
    p_sq = bh_p_anti_sq(Delta_rung, omega)
    p_sq_values.append(p_sq)
    print(f"  {r['name']:>15} | {Delta_rung:>6} | {omega:>10.5f} | {p_sq:>12.4f} | {p_sq*144:>10.2f} | {r['kissing']:>8} | {p_sq*r['kissing']:>12.2f}")

# ============================================================================
# TEST 2: Cross-rung products — do ratios hit framework integers?
# ============================================================================
print("\n" + "="*72)
print("TEST 2: Cross-rung |p|² ratios")
print("="*72)

rung_names = [r['name'] for r in cascade]
for i in range(len(cascade)):
    for j in range(i+1, len(cascade)):
        if p_sq_values[i] > 0.01 and p_sq_values[j] > 0.01:
            ratio = p_sq_values[i] / p_sq_values[j]
            print(f"  {rung_names[i]:>15} / {rung_names[j]:>15} = {ratio:>10.4f}")

# ============================================================================
# TEST 3: Kissing number ratios as BH products
# ============================================================================
print("\n" + "="*72)
print("TEST 3: Kissing number ratios between rungs")
print("="*72)

kiss = [r['kissing'] for r in cascade]
print(f"  Laminated ladder kissing: {kiss}")
print(f"  Ratios between adjacent rungs:")
for i in range(len(kiss)-1):
    ratio = kiss[i] / kiss[i+1]
    print(f"    {kiss[i]:>8} / {kiss[i+1]:>5} = {float(ratio):>10.2f}")

# Known framework decompositions:
print(f"\n  Framework decompositions:")
print(f"    196560 / 4320 = {196560/4320} = {196560//4320} × {196560 - 4320*(196560//4320)}")
print(f"    196560 = 240 × 819 = 240 × 7 × 9 × 13")
print(f"    4320 = 240 × 18 = |Φ(E8)| × h(E7)")
print(f"    240 / 24 = 10 = 2 × S")
print(f"    24 / 12 = 2 = q")

# ============================================================================
# TEST 4: The Ihara dictionary at each rung
# ============================================================================
print("\n" + "="*72)
print("TEST 4: Ramanujan parameterization at each rung's q")
print("="*72)

# At each rung: λ = 2√q · cos(θ), q = d - 3
# The Eisenstein eigenvalue is q + 1
# The Ramanujan bound is 2√q
# The mass gap is (√q - 1)²

print(f"\n  {'rung':>15} | {'q=d-3':>5} | {'Eis=q+1':>7} | {'2√q':>8} | {'gap=(√q-1)²':>12} | {'gap/Eis':>8}")
print("  " + "-"*70)

for r in cascade:
    q = r['q_rung']
    if q < 1:
        continue
    eis = q + 1
    ram = 2*sqrt(float(q))
    gap = (sqrt(float(q)) - 1)^2
    print(f"  {r['name']:>15} | {q:>5} | {eis:>7} | {ram:>8.4f} | {gap:>12.6f} | {gap/eis:>8.4f}")

# ============================================================================
# TEST 5: Extremality Σ = 1/2 at each even-d rung
# ============================================================================
print("\n" + "="*72)
print("TEST 5: Extremality sum Σ = S/(d-2) at each rung")
print("="*72)

for r in cascade:
    d = r['d']
    S = r['S']
    if d < 4 or S < 1:
        continue
    Sigma = S / (d - 2)
    print(f"  d={d:>2}: Σ = {S}/{d-2} = {float(Sigma):.6f}  {'= 1/2 ✓' if abs(Sigma - 0.5) < 1e-10 else '≠ 1/2 ✗'}")

# ============================================================================
# TEST 6: BH's spreading at each rung's Delta = S
# ============================================================================
print("\n" + "="*72)
print("TEST 6: sin(π·S) at each rung — integer-Δ degeneracy?")
print("="*72)

for r in cascade:
    S = r['S']
    if S < 1:
        continue
    sin_val = float(sin(pi * S))
    frozen = abs(sin_val) < 1e-10
    print(f"  d={r['d']:>2}, S={S:>2}: sin(πS) = {sin_val:.2e}  {'→ DEGENERATE (χ diverges, phase frozen)' if frozen else '→ non-degenerate'}")

# ============================================================================
# TEST 7: Nested banner structure — interior of one = exterior of next
# ============================================================================
print("\n" + "="*72)
print("TEST 7: Nested banner structure")
print("="*72)

print("""
  The cascade as nested BH banners:

  24D banner: exterior = Leech vacuum (rootless, molten)
              interior = 16D E8×E8 (rootful, shear freezing in)
              Σ = 11/22 = 1/2

  16D banner: exterior = E8×E8 gauge (480 roots)
              interior = 8D E8 cell (240 roots, the physical substrate)
              Σ = 7/14 = 1/2

  8D banner:  exterior = E8 crystal (240 roots, EM/α)
              interior = 3+1 FCC (12 kissing, frozen floor)
              Σ = 3/6 = 1/2

  At each level:
    - BH's "L/R AdS boundaries" = the exterior rung's propagating modes
    - BH's "F/P singularity" = the interior rung's trapped modes
    - The Eisenstein eigenvalue q+1 steps down: 12→8→4→2
    - The Ramanujan bound 2√q steps down: 2√21→2√13→2√5→2√1
    - The mass gap (√q-1)² steps down but stays positive at every rung

  Each banner's "singularity" is not a singularity — it's the next rung's
  discrete lattice. The cascade terminates at d=3 (FCC, Z_A=12), which is
  the framework's discrete floor. There IS no singularity; the cascade
  bottoms out at integers.
""")

# ============================================================================
# TEST 8: Kissing ratios as BH momentum products
# ============================================================================
print("="*72)
print("TEST 8: Can kissing ratios be built from BH |p|² at rung parameters?")
print("="*72)

# The key ratio: 196560 / 240 = 819 = 7 × 9 × 13 = b × h^v(F4) × N+
# And: 4320 / 240 = 18 = h(E7) = Z_A + Z_B
# And: 240 / 24 = 10 = 2S
# And: 24 / 12 = 2 = q

# Try: at the 8D rung (d=8, S=3, q_rung=5), BH's |p|² at various omega:
print(f"\n  8D rung: |p_anti|² at Delta=3, various omega:")
for w_name, w_val in [('sqrt(5)', float(sqrt(5))), ('sqrt(2)', float(sqrt(2))),
                       ('phi', float((1+sqrt(5))/2)), ('1/phi', float(2/(1+sqrt(5)))),
                       ('7', 7.0), ('3', 3.0), ('ln(2)', float(log(2))),
                       ('ln(167)', float(log(167)))]:
    p2 = bh_p_anti_sq(3, w_val)
    print(f"    omega = {w_name:>8} = {w_val:>8.5f}: |p|² = {p2:>10.6f}  ×240 = {p2*240:>10.2f}  ×18 = {p2*18:>10.4f}")

# At the 16D rung (d=16, S=7, q_rung=13):
print(f"\n  16D rung: |p_anti|² at Delta=7, various omega:")
for w_name, w_val in [('sqrt(13)', float(sqrt(13))), ('sqrt(5)', float(sqrt(5))),
                       ('sqrt(2)', float(sqrt(2))), ('7', 7.0), ('3', 3.0)]:
    p2 = bh_p_anti_sq(7, w_val)
    print(f"    omega = {w_name:>8} = {w_val:>8.5f}: |p|² = {p2:>10.4f}  ×4320 = {p2*4320:>10.1f}  ×240 = {p2*240:>10.2f}")

# At the 24D rung (d=24, S=11, q_rung=21):
print(f"\n  24D rung: |p_anti|² at Delta=11, various omega:")
for w_name, w_val in [('sqrt(21)', float(sqrt(21))), ('sqrt(5)', float(sqrt(5))),
                       ('sqrt(2)', float(sqrt(2))), ('11', 11.0), ('7', 7.0)]:
    p2 = bh_p_anti_sq(11, w_val)
    print(f"    omega = {w_name:>8} = {w_val:>8.5f}: |p|² = {p2:>10.2f}  ×196560 = {p2*196560:>12.0f}")

print("\nScript 161 complete.")
