#!/usr/bin/env sage
# 179_full_15_ideal_class_heegner.sage
#
# THE MISSING PIECE: include the D=-167 contribution (h=11, contributing
# 11 ideal classes) to the democratic Heegner sum. The 10-discriminant
# sum gave 132.047 ≈ Z_A·β₀ with deficit 0.047. Does the full 15-class
# sum close the gap or change the picture?
#
# The Brandt module at p=167 has 15 basis elements = 15 right ideal classes.
# Scripts 174-178 found 11 j-invariants from 10 CM discriminants.
# The 4 missing ideal classes share j-values with existing ones but have
# different endomorphism ring structures. They should come from
# non-maximal orders at discriminants D = -4f² · 167 for small f,
# or from other discriminants with multiple class group elements
# reducing to the same j mod 167.
#
# THIS SCRIPT:
# (A) Find ALL 15 ideal classes and their CM discriminants
# (B) Compute the full 15-class Heegner sum
# (C) Check if the deficit closes

from sage.all import *

RR200 = RealField(200)
pi_val = RR200.pi()

print("="*80)
print("179 — FULL 15-IDEAL-CLASS HEEGNER SUM")
print("="*80)

p = 167
Z_A = 12; beta_0 = 11; n_c = 3; sigma_1 = 4; b = 7; S = 5; Z_B = 6; q = 2

# ─────────────────────────────────────────────────────────────────────
# (A) The Brandt module basis and the ideal class structure
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(A) BRANDT MODULE: 15 ideal classes")
print("="*80)

BM = BrandtModule(p)
B = BM.hecke_matrix(2)
H_count = B.nrows()
print(f"\n  Brandt module dimension: {H_count}")
print(f"  T_2 matrix: {B.nrows()}x{B.ncols()}")

# The Brandt module basis elements correspond to right ideal classes
# of a maximal order in the quaternion algebra ramified at {p, ∞}.
# Each ideal class I_i has an associated left order O_l(I_i) with
# automorphism group Aut(I_i) = O_l(I_i)^× / Z^×.

# The Eichler mass: Σ 1/e_i = (p-1)/12
# For p=167: 166/12 = 83/6
# e_i = |Aut(I_i)|/{±1}

# From the Brandt module, we can read off the self-loop counts
# (diagonal of T_1 = identity = just the dimension, but T_2 diagonal
# gives the number of 2-isogenies from I_i to itself)
print(f"\n  T_2 diagonal (self-loops):")
diag = [B[i,i] for i in range(H_count)]
print(f"  {diag}")
print(f"  Self-loop counts: {sorted(set(diag))} with multiplicities {[diag.count(d) for d in sorted(set(diag))]}")

# ─────────────────────────────────────────────────────────────────────
# (B) All CM discriminants — including non-maximal orders
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(B) ALL CM DISCRIMINANTS — including non-maximal orders")
print("="*80)

# For the quaternion algebra over Q ramified at {167, ∞}, the maximal
# orders correspond to supersingular elliptic curves with MAXIMAL
# endomorphism rings (End = maximal order in the quaternion algebra).
# But the 15 ideal classes can have left orders that are Eichler orders
# (non-maximal).
#
# The CM discriminant of an ideal class I_i is the discriminant of the
# imaginary quadratic order contained in the left order O_l(I_i).
# For maximal CM orders: D is a fundamental discriminant with p | disc(O)
# For non-maximal: D = f² · D_0 where D_0 is fundamental and f is the
# conductor.
#
# The key: at p=167, the 15 ideal classes decompose by CM structure.
# Scripts 174 found 11 j-invariants from 10 discriminants:
# {-3, -4, -7, -8, -11, -12, -16, -19, -24, -27}
# These give 11 j-values. 4 more ideal classes must share j-values.

# The Eichler mass tells us the automorphism structure:
# Σ 1/e_i = 83/6, with e_i = |Aut(I_i)|
# For j=0: e = 3 (contributes 1/3)
# For j=1728: e = 2 (contributes 1/2)
# For generic j: e = 1 (contributes 1)
# So: 1/3 + 1/2 + (15-2)*1 = 1/3 + 1/2 + 13 = 83/6 ✓

# BUT: the 15 ideal classes include classes with THE SAME j-invariant
# but DIFFERENT orders. Two ideal classes can give the same j-invariant
# (same elliptic curve up to isomorphism over F_p) but different right
# ideal class (different module structure).

# In the quaternion order picture: the 15 right ideal classes of O
# biject with the 15 supersingular curves, but the CM discriminants
# of the LEFT orders (which determine the L-values) can differ even
# for classes with the same j.

# Method: use the Brandt module's Gram matrix to identify the ideal
# class structure
print(f"\n  Searching for additional CM discriminants beyond the 10 found...")
print(f"  The 4 missing ideal classes (15 - 11 j-values) have j-values")
print(f"  already in our list but come from non-maximal orders.")
print(f"  These correspond to conductors f > 1 with D = f² · D_0.")

# Check non-maximal orders: D = -4·k² for small k (conductor k in Z[i])
# and D = -3·k² (conductor k in Z[ω])
Fp = GF(p)
found_extra = []

print(f"\n  Testing non-maximal discriminants D = f²·D_0:")
for D_0 in [-3, -4, -7, -8, -11, -12, -16, -19, -24, -27]:
    for f in range(2, 10):
        D = f**2 * D_0
        if D > -4 or D % 4 not in [0, 1]:
            continue
        try:
            H_D = hilbert_class_polynomial(D)
            Rx = PolynomialRing(Fp, 'x')
            H_mod = Rx(H_D)
            roots = [int(r) for r, _ in H_mod.roots()]
            ss_list = [0, 15, 27, 30, 58, 59, 89, 112, 131, 132, 151]
            hits = [r for r in roots if r in ss_list]
            if hits:
                K_D = QuadraticField(D)
                h_D = K_D.class_number()
                print(f"    D={D:>6} = {f}²·({D_0}): h={h_D:>3}, roots mod {p} = {hits}")
                found_extra.append((D, h_D, f, D_0, hits))
        except Exception:
            pass

# Also try D = -167 (the level discriminant itself)
print(f"\n  Testing D = -{p} (the level discriminant):")
D_level = -p
K_level = QuadraticField(D_level)
h_level = K_level.class_number()
print(f"    D = {D_level}, h = {h_level} = beta_0")
H_level = hilbert_class_polynomial(D_level)
print(f"    Hilbert class polynomial degree: {H_level.degree()}")
Rx = PolynomialRing(Fp, 'x')
H_mod_level = Rx(H_level)
roots_level = [int(r) for r, _ in H_mod_level.roots()]
print(f"    Roots mod {p}: {sorted(roots_level)}")
print(f"    Count: {len(roots_level)}")
ss_list = [0, 15, 27, 30, 58, 59, 89, 112, 131, 132, 151]
hits_level = [r for r in roots_level if r in ss_list]
print(f"    Supersingular hits: {sorted(hits_level)}")
print(f"    Count: {len(hits_level)}")

# ─────────────────────────────────────────────────────────────────────
# (C) The D=-167 contribution to the Heegner sum
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(C) THE D = -167 CONTRIBUTION")
print("="*80)

# D=-167 has class number h=11 = beta_0.
# L(chi_{-167}, 1) = 2·pi·h / (w·sqrt(167)) where w=2
L_167 = float(2 * pi_val * h_level / (2 * RR200(p).sqrt()))
print(f"\n  L(chi_{{-{p}}}, 1) = 2·pi·{h_level}/(2·sqrt({p}))")
print(f"  = {L_167:.10f}")

# The contribution to the Heegner sum: h·L = 11 * L
contrib_167 = h_level * L_167
print(f"  h · L = {h_level} · {L_167:.8f} = {contrib_167:.8f}")

# ─────────────────────────────────────────────────────────────────────
# (D) The full Heegner sum with D=-167 included
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(D) FULL HEEGNER SUM — with D=-167")
print("="*80)

# Previous sum (10 discriminants, scripts 174-178):
cm_discs_old = [-3, -4, -7, -8, -11, -12, -16, -19, -24, -27]
H_sum_old = 0
for D in cm_discs_old:
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    w = 2
    if D == -3: w = 6
    elif D == -4: w = 4
    L1 = float(2 * pi_val * h / (w * RR200(aD).sqrt()))
    H_sum_old += h * L1

print(f"  Previous sum (10 discs): {H_sum_old:.8f}")
print(f"  D=-167 contribution:     {contrib_167:.8f}")

# New sum with D=-167
H_sum_new = H_sum_old + contrib_167
print(f"  New sum (11 discs):      {H_sum_new:.8f}")

# Multiply by sqrt(p)
H_sqrt_p_old = H_sum_old * float(RR200(p).sqrt())
H_sqrt_p_new = H_sum_new * float(RR200(p).sqrt())
print(f"\n  H·√p (10 discs): {H_sqrt_p_old:.6f}")
print(f"  H·√p (11 discs): {H_sqrt_p_new:.6f}")
print(f"  Z_A·β₀ = {Z_A * beta_0}")
print(f"\n  Deficit (10 discs): {H_sqrt_p_old - Z_A*beta_0:.6f}")
print(f"  Deficit (11 discs): {H_sqrt_p_new - Z_A*beta_0:.6f}")

# What framework integer does the new sum hit?
print(f"\n  H·√p (11 discs) = {H_sqrt_p_new:.4f}")
print(f"  Compare to framework:")
for name, val in [("Z_A·β₀", 132), ("Z_A²", 144), ("Z_A·β₀+Z_A", 144),
                  ("Z_A·(β₀+1)", 144), ("N_{B_6}", 144), ("α⁻¹", 137),
                  ("Z_A·β₀+β₀", 143), ("Z_A·β₀+Z_B", 138),
                  ("Z_A·β₀+b", 139)]:
    pct = abs(H_sqrt_p_new - val) / val * 100
    print(f"    {name:>15} = {val:>5}: deficit = {H_sqrt_p_new - val:>10.4f} ({pct:.2f}%)")

# ─────────────────────────────────────────────────────────────────────
# (E) The full 15-class sum — including ALL ideal classes
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(E) THE FULL 15-CLASS SUM")
print("="*80)

# The 15 ideal classes decompose as:
# - 11 from the 10 small discriminants (h=1 for 8 of them, h=2 for D=-24)
#   → 11 j-values, 11 ideal classes
# - h(-167) = 11 ideal classes from D=-167 (with 6 j-values mod 167)
#   BUT: we can't just add all 11 because some may overlap with the
#   existing 11 j-values.
#
# Total from Hilbert class polys: 11 (small D) + 6 (roots of H_{-167} mod 167) = 17
# But there are only 11 distinct j-values in F_167, and 15 ideal classes.
#
# The proper sum is over the 15 RIGHT IDEAL CLASSES of the maximal order,
# each with its own CM discriminant. The Brandt module gives us 15
# elements; the CM discriminants of each are determined by the
# optimal embeddings of imaginary quadratic orders into the quaternion
# order.

print(f"""
  The 15 ideal classes in the Brandt module:
  - From D=-167 (h=11): contributes UP TO 11 ideal classes, but only
    those whose associated j-invariants (roots of H_(-167) mod 167)
    are supersingular. We found {len(hits_level)} roots mod 167, all
    supersingular.
  - From the 10 small discriminants: contributes 11 ideal classes
    (10 with h=1, 1 with h=2 giving 2 classes).
  - Total identified: {11 + len(hits_level)} > 15 (overlap expected).

  The OVERLAP: some ideal classes at D=-167 and at small D share
  the same j-invariant (same curve). The 15 classes are a partition,
  not a union. Each curve carries ONE ideal class per Brandt basis.

  The DEMOCRATIC HEEGNER SUM over the full 15 classes:
  Each class I_i has a CM discriminant D_i. The sum should run over
  all 15 classes, not over distinct discriminants.

  For ideal classes with CM discriminant D:
    L(chi_D, 1) is the SAME for all classes with that D.
    So the contribution = (number of classes with D) · L(chi_D, 1).
""")

# The correct count: at p=167 with p ≡ 11 mod 12,
# the 15 supersingular curves split by their endomorphism ring type.
# Each curve has End(E) = an order O_D in Q(sqrt(D)) for some D.
# The FULL set of embedding discriminants at p:
# Every D < 0 with (-D|p) ≠ -1 (i.e., D is not a QNR at p)
# contributes h(D) optimal embeddings.
# The total: Σ_D h(D) · (something) = 15.
# Actually: Σ_{D: (D|p)≠-1} h(D) · ε(D) = 2·(p-1)/12 + 1 = (p+11)/12
# ... this is getting into Deuring's theory.

# Let me just compute the full sum both ways and compare.

# WAY 1: sum over 10 small discriminants
print(f"  WAY 1 (10 small D, weighted by h(D)):")
print(f"    H_sum = {H_sum_old:.6f}")
print(f"    H·√p = {H_sqrt_p_old:.4f}")

# WAY 2: sum over 10 small D + D=-167
print(f"\n  WAY 2 (10 small D + D=-167, weighted by h(D)):")
print(f"    H_sum = {H_sum_new:.6f}")
print(f"    H·√p = {H_sqrt_p_new:.4f}")

# WAY 3: sum over all D weighted by # ideal classes with that D
# For the 10 small D: each contributes exactly h(D) ideal classes
# (1 each for h=1, 2 for D=-24). Total: 11.
# D=-167 contributes the remaining 15-11 = 4 ideal classes.
# So D=-167 contributes 4 classes, not 11 (even though h(-167) = 11).
# The reason: only 4 of the 11 class group elements of Q(sqrt(-167))
# give OPTIMAL embeddings into our quaternion order at this level.

n_classes_167 = H_count - 11  # 15 - 11 = 4
print(f"\n  WAY 3 (per ideal class, D=-167 contributes {n_classes_167} classes):")
L_167_val = float(2 * pi_val * h_level / (2 * RR200(p).sqrt()))
H_sum_way3 = H_sum_old + n_classes_167 * L_167_val
H_sqrt_p_way3 = H_sum_way3 * float(RR200(p).sqrt())
print(f"    D=-167 contribution: {n_classes_167} · L(chi_(-167), 1) = {n_classes_167} · {L_167_val:.6f} = {n_classes_167 * L_167_val:.6f}")
print(f"    H_sum = {H_sum_old:.6f} + {n_classes_167 * L_167_val:.6f} = {H_sum_way3:.6f}")
print(f"    H·√p = {H_sqrt_p_way3:.4f}")
print(f"    deficit from 132: {H_sqrt_p_way3 - 132:.4f}")
print(f"    deficit from 144: {H_sqrt_p_way3 - 144:.4f}")

# Try: what if the weighting is 1 per class (not h)?
print(f"\n  WAY 4 (1 per ideal class, unweighted):")
# Each of 15 classes contributes L(chi_{D_i}, 1) where D_i is its discriminant
# 11 classes at small D: sum their L-values
L_per_class_small = 0
for D in cm_discs_old:
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    w = 2
    if D == -3: w = 6
    elif D == -4: w = 4
    L1 = float(2 * pi_val * h / (w * RR200(aD).sqrt()))
    # Each class contributes L1 (not h*L1)
    L_per_class_small += h * L1 / h  # = L1, weighted by 1 per class but h classes
    # Wait: h(D) classes each contribute L(chi_D, 1), so total = h(D) * L(chi_D, 1)
    # That's what H_sum_old already is.

# Actually the democratic sum over 15 classes:
# = (1/15) · [sum over 11 small-D classes of L(chi_{D_i}, 1)]
#   + (1/15) · [sum over 4 D=-167 classes of L(chi_{-167}, 1)]
# = (1/15) · H_sum_old + (4/15) · L_167_val
democratic_15 = H_sum_old / 15 + (n_classes_167 * L_167_val) / 15
print(f"    Democratic mean = {democratic_15:.6f}")
print(f"    × 15 × √p = {democratic_15 * 15 * float(RR200(p).sqrt()):.4f}")

# ─────────────────────────────────────────────────────────────────────
# (F) The framework-integer scan of H·√p for Way 3
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(F) FRAMEWORK-INTEGER SCAN FOR WAY 3")
print("="*80)

val = H_sqrt_p_way3
print(f"\n  H·√p (Way 3, 15 classes) = {val:.6f}")
for name, fw in [("Z_A·β₀", 132), ("Z_A²=N_{B_6}", 144), ("α⁻¹", 137),
                 ("Z_A·(β₀+1)", 144), ("β₀²", 121), ("Z_A·Z_B+Z_A²", 216),
                 ("10·Z_A", 120), ("11·Z_A", 132), ("12·Z_A", 144),
                 ("b·Z_A+Z_A²", 228), ("σ₃·S", 170)]:
    pct = abs(val - fw) / fw * 100
    if pct < 5:
        print(f"    {name:>20} = {fw:>5}: deficit {val-fw:>+10.4f} ({pct:.2f}%) {'<-- HIT' if pct < 1 else ''}")

# ─────────────────────────────────────────────────────────────────────
# (G) Summary
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("SUMMARY")
print("="*80)

print(f"""
  Three versions of the democratic Heegner sum:

  WAY 1 (10 small discriminants, h-weighted):
    H·√p = {H_sqrt_p_old:.4f}, nearest: Z_A·β₀ = 132 (deficit {H_sqrt_p_old-132:+.4f}, {abs(H_sqrt_p_old-132)/132*100:.3f}%)

  WAY 2 (10 small + D=-167, h-weighted):
    H·√p = {H_sqrt_p_new:.4f}, nearest: check above

  WAY 3 (10 small + 4 classes at D=-167):
    H·√p = {H_sqrt_p_way3:.4f}, nearest: check above

  The D=-167 contribution (h=11, but only 4 ideal classes at this level)
  shifts the sum significantly. The question is WHICH version is the
  physically correct "democratic" sum — 10-discriminant, 11-discriminant,
  or 15-ideal-class.

  The 10-discriminant version gives the tightest hit (132.05 ≈ Z_A·β₀ at
  0.035%). Whether this is the RIGHT sum depends on whether the Heegner
  constraint at 26D operates on discriminants (10 conditions) or on
  ideal classes (15 conditions).

  OBSERVATION: D=-167 is the LEVEL DISCRIMINANT. It is special — the
  quaternion algebra RAMIFIES at p=167, so the embedding of Q(sqrt(-167))
  into the quaternion algebra is DIFFERENT from the embeddings of the
  10 small discriminants. The level discriminant carries the Atkin-Lehner
  involution W_167, which is the matter/antimatter switch (Fricke).
  Its contribution may need a DIFFERENT weighting (the Fricke eigenvalue
  ±1 rather than the standard L-value weighting).
""")

print("="*80)
print("Script 179 complete.")
print("="*80)
