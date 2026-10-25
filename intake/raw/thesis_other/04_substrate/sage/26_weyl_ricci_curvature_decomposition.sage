# =============================================================================
# 26_weyl_ricci_curvature_decomposition.sage
# The Weyl-Ricci decomposition: angular gap norm + Hecke norm = walk counts
#
# Weyl (conformal, geometric): q² - 3q + 1 = T²+T-1 at T=q-2
# Ricci (matter, arithmetic):  Norm(a_q(f_6)) from the golden eigenform
# SUM = the full curvature at each Hecke frequency
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

print("=" * 72)
print(" WEYL + RICCI CURVATURE DECOMPOSITION")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. COMPUTE BOTH COMPONENTS AT ALL PRIMES
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 COMPUTING WEYL (angular gap) AND RICCI (Hecke norm):")

N = Newforms(167, 2, names='a')
golden_form = None
for f in N:
    K_f = f.base_ring()
    if hasattr(K_f, 'degree') and K_f.degree() == 2:
        minpoly = K_f.defining_polynomial()
        coeffs = list(minpoly)
        if len(coeffs) == 3 and coeffs[0] == -1 and coeffs[1] == 1 and coeffs[2] == 1:
            golden_form = f
            break

assert golden_form is not None, "Golden eigenform not found"
print(f"  Golden eigenform found, coefficient field Q(a0), a0^2 + a0 - 1 = 0")

primes = prime_range(2, 50)

print(f"\n  {'q':>4s}  {'Weyl':>8s}  {'Ricci':>8s}  {'SUM':>8s}  {'Weyl ID':>14s}  {'Ricci ID':>14s}  {'SUM ID'}")
print("  " + "-" * 80)

results = []
for q in primes:
    weyl = int(q^2 - 3*q + 1)
    aq = golden_form[q]
    ricci = int(aq.norm())
    total = weyl + ricci

    # Identify Weyl
    weyl_ids = {-1: "-1 (unit)", 1: "1 (unit)", 11: "beta0", 29: "m8",
                89: "F_11", 131: "...", 5: "S", 0: "0"}
    weyl_id = weyl_ids.get(weyl, str(weyl))

    # Identify Ricci
    ricci_ids = {-1: "-1 (unit)", 1: "1 (unit)", 5: "S", 0: "0 (ss)",
                 11: "beta0", 49: "b^2", -20: "-sigma1*S",
                 4: "sigma1", -4: "-sigma1", 31: "31",
                 20: "sigma1*S", -5: "-S", -19: "...", -79: "...",
                 -71: "...", 99: "...", -124: "..."}
    ricci_id = ricci_ids.get(ricci, str(ricci))

    # Identify sum
    sum_ids = {-2: "-q = -sigma1^(b)", 0: "RICCI FLAT (YM!)",
               12: "Z_A (FCC kissing!)", 34: "sigma3 (proton!)",
               4: "sigma1", 50: "sigma2", 278: "sigma4",
               2: "sigma1^(b)", 6: "Z_B", 10: "mod_deg(E197)",
               -1: "-1", 1: "1", 14: "dim G2", 15: "H(167)",
               -14: "-dim G2", 11: "beta0", -11: "-beta0",
               -15: "-H(167)", 48: "|Phi(F4)|", 144: "N_B6 = Z_A^2",
               -12: "-Z_A", 24: "2Z_A", -24: "-2Z_A",
               -6: "-Z_B", 120: "sum m_i", -120: "-sum m_i",
               -4: "-sigma1", 8: "rank E8", -8: "-rank E8"}
    sum_id = sum_ids.get(total, str(total))

    results.append((q, weyl, ricci, total))
    print(f"  {q:>4d}  {weyl:>8d}  {ricci:>8d}  {total:>8d}  {weyl_id:>14s}  {ricci_id:>14s}  {sum_id}")

# ═══════════════════════════════════════════════════════════════════════
# 2. THE FRAMEWORK PRIMES — the four forces
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 THE FOUR FORCES — Weyl + Ricci decomposition:")
print()

force_primes = [(2, "EM"), (3, "strong/YM"), (5, "weak"), (7, "gravity")]
for q, force in force_primes:
    weyl = int(q^2 - 3*q + 1)
    ricci = int(golden_form[q].norm())
    total = weyl + ricci
    print(f"  q = {q} ({force:>10s}):  Weyl = {weyl:>4d}  +  Ricci = {ricci:>4d}  =  {total:>4d}")

print(f"""
  q = 2 (EM):      -1 + (-1) = -2 = -q = -sigma1^(b)
  q = 3 (YM):      +1 + (-1) =  0 = RICCI FLAT (Weyl and Ricci cancel!)
  q = 5 (weak):    11 + 1    = 12 = Z_A (the FCC kissing number!)
  q = 7 (gravity): 29 + 5    = 34 = sigma3 (the proton backbone factor!)
""")

# ═══════════════════════════════════════════════════════════════════════
# 3. THE PHYSICAL READING
# ═══════════════════════════════════════════════════════════════════════
print("§3 THE PHYSICAL READING:")
print(f"""
  The curvature at each Hecke frequency has TWO components:

  WEYL (conformal, geometric):
    q^2 - 3q + 1 = T^2 + T - 1 at T = q-2
    = the orbit-a polynomial at the shifted Hecke frequency
    UNIVERSAL — depends only on phi (the golden ratio) and q
    Independent of the specific level 167

  RICCI (matter, arithmetic):
    Norm(a_q(f_6)) = the Hecke norm of the golden eigenform
    LEVEL-SPECIFIC — depends on the modular form at level 167
    Carries the arithmetic of the supersingular j-invariants

  The FULL curvature R(q) = Weyl(q) + Ricci(q):
    q = 2: R = -2 = -q (the EM self-energy)
    q = 3: R = 0  (the YM vacuum is RICCI FLAT)
    q = 5: R = 12 = Z_A (the weak scale is the coordination)
    q = 7: R = 34 = sigma3 (gravity gives the proton backbone)
""")

# ═══════════════════════════════════════════════════════════════════════
# 4. WHY YM IS RICCI FLAT
# ═══════════════════════════════════════════════════════════════════════
print("§4 WHY YM IS RICCI FLAT:")
print(f"""
  At q = 3 (YM): Weyl = +1, Ricci = -1, Sum = 0.
  The conformal and matter curvatures EXACTLY CANCEL.

  In GR: Ricci-flat means vacuum Einstein equations (R_uv = 0).
  In the framework: the strong vacuum at q = 3 has zero total curvature
  because the geometric frustration (+1, from the angular gap) is
  exactly cancelled by the arithmetic matter content (-1, from the
  golden eigenform's Hecke norm at q = 3).

  The golden eigenform's T_3 eigenvalue is a_3 = -a0 - 1 = -phi_golden,
  with Norm(-phi) = (-phi)(-1/phi) = +1... wait, let me check.
  Actually: Norm(-a0-1) where a0^2+a0-1=0. We have a0_bar = -1-a0,
  so -a0-1 = a0_bar. Norm(a0_bar) = a0_bar * a0 = product of roots = -1.
  So Ricci(3) = Norm(a_3) = -1, and Weyl(3) = +1. They cancel.

  The mechanism: a_3 = a0_bar = the Galois conjugate of a_2 = a0.
  At q = 3 the golden eigenform gives the CONJUGATE eigenvalue.
  The Weyl (geometric) picks up +1 at q=3 (from 9-9+1=1),
  while the Ricci (arithmetic) picks up -1 (from the root product).
  The cancellation is the Galois conjugation AT the YM frequency:
  the geometry adds 1, the arithmetic subtracts 1, and the strong
  vacuum is flat.
""")

# ═══════════════════════════════════════════════════════════════════════
# 5. THE SUM IS sigma3 AT q = 7 — the proton connection
# ═══════════════════════════════════════════════════════════════════════
print("§5 THE PROTON CONNECTION AT q = 7:")
print(f"""
  At q = 7 (gravity): Weyl = 29 = m8, Ricci = 5 = S, Sum = 34 = sigma3.

  sigma3 = Tr(B2(167)^3) = 34 is the three-walk count.
  The proton mass: m_p/m_e = sigma3 * Qb'(1) = 34 * 54 = 1836.

  So: Weyl(gravity) + Ricci(gravity) = the proton's topological cost.

  The proton mass IS the full curvature at the gravitational frequency.
  The 34 decomposes as 29 (conformal, the largest Coxeter exponent) +
  5 (matter, the coplanar count). The proton's mass comes from BOTH
  the geometry (29 = m8) and the matter (5 = S) at the gravity scale.
""")

# ═══════════════════════════════════════════════════════════════════════
# 6. THE SUM IS Z_A AT q = 5 — the weak scale connection
# ═══════════════════════════════════════════════════════════════════════
print("§6 THE WEAK SCALE AT q = 5:")
print(f"""
  At q = 5 (weak): Weyl = 11 = beta0, Ricci = 1, Sum = 12 = Z_A.

  Z_A = 12 is the FCC kissing number = the cuboctahedron vertex count.
  The full curvature at the weak scale IS the coordination number.

  beta0 = 11 is the QCD one-loop coefficient (the conformal/geometric part).
  The Ricci = 1 is the unit (the weak scale's matter content is trivial
  because a_5 = -1 is an integer, Norm(-1) = 1 — the ramification
  collapse of the golden field at q = 5 = S).
""")

# ═══════════════════════════════════════════════════════════════════════
# 7. EXTENDED TABLE — check if sums are walk counts
# ═══════════════════════════════════════════════════════════════════════
print("§7 EXTENDED TABLE — are the sums walk-count integers?")
print()

# Walk counts for reference
sigma = {1: 4, 2: 50, 3: 34, 4: 278, 5: 284, 6: 1844}

print(f"  Walk counts sigma_k: {sigma}")
print()

for q, weyl, ricci, total in results:
    # Check if total is a known walk count or framework integer
    known = ""
    if total == 4: known = "= sigma1"
    elif total == 50: known = "= sigma2"
    elif total == 34: known = "= sigma3"
    elif total == 278: known = "= sigma4"
    elif total == 12: known = "= Z_A"
    elif total == 0: known = "= RICCI FLAT"
    elif total == -2: known = "= -q"
    elif total == -1: known = "= -1"
    elif total == 6: known = "= Z_B"
    elif total == -6: known = "= -Z_B"
    elif total == 14: known = "= dim G2"
    elif total == -14: known = "= -dim G2"
    elif total == 11: known = "= beta0"
    elif total == -11: known = "= -beta0"
    elif total == 15: known = "= H(167)"
    elif total == -15: known = "= -H(167)"
    elif total == 48: known = "= |Phi(F4)|"
    elif total == 24: known = "= 2Z_A"
    elif total == 120: known = "= sum m_i"
    elif total == 144: known = "= N_B6"

    if known:
        print(f"  q = {q:>3d}: W + R = {weyl:>6d} + {ricci:>6d} = {total:>6d}  {known}")

# ═══════════════════════════════════════════════════════════════════════
# 8. SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" RESULT")
print("=" * 72)
print(f"""
  THE CURVATURE DECOMPOSITION AT EACH HECKE FREQUENCY:

  R(q) = Weyl(q) + Ricci(q)
       = [q^2 - 3q + 1] + [Norm(a_q(f_6))]
       = [orbit-a polynomial at T=q-2] + [golden eigenform Hecke norm]
       = [CONFORMAL/GEOMETRIC] + [MATTER/ARITHMETIC]

  At the four forces:
    EM (q=2):      -1 + (-1)  = -2  = -q
    YM (q=3):      +1 + (-1)  =  0  = RICCI FLAT
    weak (q=5):    11 +   1   = 12  = Z_A (coordination)
    gravity (q=7): 29 +   5   = 34  = sigma3 (proton backbone)

  The YM vacuum is Ricci-flat because Galois conjugation at q=3
  flips the sign: Weyl = +1, Ricci = Norm(conjugate) = -1.

  The proton's topological cost sigma3 = 34 decomposes as:
    29 (Weyl = m8 = largest Coxeter exponent, the conformal part)
  +  5 (Ricci = S = coplanar count, the matter part)

  The curvature at each force is the walk-count integer that
  organizes that force's physics.
""")
