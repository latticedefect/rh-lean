#!/usr/bin/env sage
# 178_derive_heegner_lipschitz_identity.sage
#
# DERIVE: H·√167 = Z_A·β₀ = 132 from the Eichler mass formula +
# Dirichlet class number formula + Theorem 1.6.L conditions.
#
# The identity to derive:
#   2π·√p · Σ_D h(D)²/(w(D)·√|D|) = Z_A · β₀   at p = 167
#
# where D runs over the 10 CM discriminants of the supersingular locus.
#
# The plan:
#   (A) Express the sum Σ h²/(w·√|D|) using the Eichler-Selberg trace formula
#   (B) The trace formula connects Σ H(n) to Tr(T_n | S_2(Γ₀(p)))
#   (C) At p=167: dim S_2 = 14 = dim G₂, and the Hecke traces are the Brandt data
#   (D) Show that the combination 2π√p · (trace formula sum) = Z_A · β₀

from sage.all import *

RR100 = RealField(100)
pi_val = RR100.pi()

print("="*80)
print("178 — DERIVE THE HEEGNER-LIPSCHITZ IDENTITY")
print("="*80)

p = 167
Z_A = 12; beta_0 = 11; n_c = 3; sigma_1 = 4; b = 7; S = 5; Z_B = 6; q = 2

# ─────────────────────────────────────────────────────────────────────
# (A) The exact Eichler mass formula at p=167
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(A) EICHLER MASS FORMULA AT p = 167")
print("="*80)

# The Eichler mass for the quaternion algebra ramified at {p, ∞}:
# M(p) = (p-1)/12 = 166/12 = 83/6
mass_exact = QQ(p-1) / 12
print(f"\n  Eichler mass M({p}) = (p-1)/12 = {p-1}/12 = {mass_exact}")
print(f"  = {float(mass_exact):.6f}")

# Decomposition: M(p) = (p-1)/12 for p ≡ 11 mod 12
# For p ≡ 11 mod 12: both j=0 and j=1728 are supersingular
# M(p) = 1/3 + 1/2 + (H(p) - 2) · 1 = H(p) - 7/6
# So H(p) = M(p) + 7/6 = (p-1)/12 + 7/6 = (p-1+14)/12 = (p+13)/12
H_p = QQ(p + 13) / 12
print(f"\n  H({p}) = M({p}) + 7/6 = ({p}+13)/12 = {p+13}/12 = {H_p}")
print(f"  = {float(H_p):.0f}")
print(f"  Check: (167+13)/12 = 180/12 = {180//12}")
print(f"  H(167) = 15 ✓ (the class number of the quaternion order)")

# Framework: p+13 = 167+13 = 180 = 12·15 = Z_A · H(167)
print(f"\n  FRAMEWORK: p + N_+ = {p} + {13} = {p+13} = {Z_A} · {15} = Z_A · H(p)")
print(f"  So H(p) = (p + N_+) / Z_A")
print(f"  This is a THEOREM (Eichler mass + p ≡ 11 mod 12)")

# ─────────────────────────────────────────────────────────────────────
# (B) The Hurwitz-Kronecker class numbers at the 10 discriminants
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(B) HURWITZ-KRONECKER CLASS NUMBERS")
print("="*80)

# The Hurwitz class number H(n) = Σ 1/|Aut(Q)| over reduced forms Q of disc -n
# For fundamental discriminants D < -4: H(|D|) = h(D) (ordinary class number)
# For D = -3: H(3) = 1/3
# For D = -4: H(4) = 1/2

cm_discs = [-3, -4, -7, -8, -11, -12, -16, -19, -24, -27]
print(f"\n  Hurwitz class numbers H(|D|) at the 10 CM discriminants:")
print(f"  {'D':>5} | {'|D|':>5} | {'h(D)':>5} | {'w':>3} | {'H(|D|) = h/e':>12} | {'2h/w':>8}")
print(f"  " + "-"*55)

hurwitz_sum = QQ(0)
L_weighted_sum = 0
for D in cm_discs:
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    w = 2
    if D == -3: w = 6
    elif D == -4: w = 4
    e = w // 2  # |Aut|/{±1}
    H_hurwitz = QQ(h) / e
    hurwitz_sum += H_hurwitz
    L1 = float(2 * pi_val * h / (w * RR100(aD).sqrt()))
    L_weighted_sum += h * L1
    print(f"  {D:>5} | {aD:>5} | {h:>5} | {w:>3} | {str(H_hurwitz):>12} | {str(QQ(2*h)/w):>8}")

print(f"\n  Sum of H(|D|) = {hurwitz_sum} = {float(hurwitz_sum):.6f}")
print(f"  Sum of h·L = {L_weighted_sum:.6f} (= democratic Heegner sum)")

# ─────────────────────────────────────────────────────────────────────
# (C) The Eichler-Selberg trace formula at level 167
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(C) EICHLER-SELBERG TRACE FORMULA")
print("="*80)

print(f"""
  The Eichler-Selberg trace formula for T_n on S_2(Gamma_0(p)):

  Tr(T_n | S_2(Gamma_0(p))) = delta(n=sq) * (p-1)/12 * psi(n)
      - (1/2) * sum_{{|t|<2sqrt(n)}} H(4n-t^2) * mu(t,n,p)
      + correction terms (elliptic, hyperbolic, cuspidal)

  At n=1 (T_1 = identity):
    Tr(I | S_2) = dim S_2 = genus(X_0(p)) = 14 = dim(G_2)
""")

# Compute Tr(T_n) from the Brandt module for small n
BM = BrandtModule(p)
print(f"  Hecke traces from Brandt module at level {p}:")
for n in [1, 2, 3, 5, 7, 11]:
    T_n = BM.hecke_matrix(n)
    tr = T_n.trace()
    # The Brandt trace includes the Eisenstein eigenvalue n+1 (if n is prime)
    # Cuspidal trace = total trace - Eisenstein eigenvalue
    if ZZ(n).is_prime():
        eis_eig = n + 1  # Eisenstein eigenvalue of T_n
        cusp_tr = tr - eis_eig
    else:
        eis_eig = "n/a"
        cusp_tr = "n/a"
    print(f"    Tr(T_{n:>2}) = {int(tr):>6}, Eisenstein = {str(eis_eig):>4}, Cuspidal = {str(cusp_tr):>6}")

# ─────────────────────────────────────────────────────────────────────
# (D) The analytic identity — attempting the derivation
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(D) THE ANALYTIC IDENTITY")
print("="*80)

# We want to show: H_sum · √p = Z_A · β₀ = 132
# H_sum = 2π · Σ h²/(w·√|D|)
# So: 2π√p · Σ h²/(w·√|D|) = Z_A · β₀

# Compute Σ h²/(w·√|D|) exactly
S_exact = QQ(0)
S_numerical = 0
for D in cm_discs:
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    w = 2
    if D == -3: w = 6
    elif D == -4: w = 4
    term = float(h**2 / (w * RR100(aD).sqrt()))
    S_numerical += term

print(f"  Σ h²/(w·√|D|) = {S_numerical:.8f}")
print(f"  2π · √{p} · Σ = {2*float(pi_val)*float(RR100(p).sqrt())*S_numerical:.6f}")
print(f"  Target: Z_A · β₀ = {Z_A * beta_0}")
print(f"  Ratio: {2*float(pi_val)*float(RR100(p).sqrt())*S_numerical / (Z_A * beta_0):.8f}")
print(f"  Deficit: {2*float(pi_val)*float(RR100(p).sqrt())*S_numerical - Z_A*beta_0:.6f}")

# Now try to understand WHERE the 132 comes from analytically
# The Eichler mass formula: Σ 1/e_i = (p-1)/12 over 15 ideal classes
# e_i = w_i/2. Most have e_i = 1 (w=2), j=0 has e=3 (w=6), j=1728 has e=2 (w=4)
# So: 1/3 + 1/2 + 13 = 83/6 ✓

# What's the relationship between Σ h²/(w·√|D|) and the Eichler mass?
# The Eichler mass counts 1/e_i without the √|D| weighting.
# The Heegner sum adds the √|D| weighting through the L-value.

# Let's define the "weighted mass":
# M_w(p) = Σ_D h(D)/(w(D)·√|D|) = Σ_i 1/(e_i·√|D_i|)
# (summing over ideal classes, each with discriminant D_i and e_i = w_i/2)

# Then H_sum = 2π · Σ h²/(w·√|D|)
# For our data where all h=1 (except D=-24 with h=2):
# H_sum = 2π · [Σ_{h=1} 1/(w·√|D|) + 4/(w_{-24}·√24)]
# = 2π · [Σ_{h=1} 1/(w·√|D|) + 4/(2·√24)]

print(f"\n  Attempting analytic decomposition:")
print(f"  H_sum = 2π · Σ h²/(w·√|D|)")
print(f"  For h=1 terms: contribute 1/(w·√|D|) each")
print(f"  For D=-24 (h=2): contributes 4/(2·√24) = 2/√24")

# The h=1 contribution
h1_sum = 0
for D in cm_discs:
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    w = 2
    if D == -3: w = 6
    elif D == -4: w = 4
    if h == 1:
        h1_sum += 1.0 / (w * float(RR100(aD).sqrt()))

# The h=2 contribution (D=-24)
h2_sum = 4.0 / (2 * float(RR100(24).sqrt()))

print(f"  h=1 contribution: {h1_sum:.8f}")
print(f"  h=2 contribution: {h2_sum:.8f}")
print(f"  Total: {h1_sum + h2_sum:.8f} = Σ h²/(w·√|D|)")
print(f"  Check: {abs(h1_sum + h2_sum - S_numerical) < 1e-10}")

# ─────────────────────────────────────────────────────────────────────
# (E) The √p factor and the framework connection
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(E) WHY √167 · Σ ≈ Z_A·β₀/(2π)")
print("="*80)

target_ratio = Z_A * beta_0 / (2 * float(pi_val))
print(f"  Target: Z_A·β₀/(2π) = {Z_A*beta_0}/(2π) = {target_ratio:.8f}")
print(f"  √{p} · Σ = {float(RR100(p).sqrt()) * S_numerical:.8f}")
print(f"  Ratio: {float(RR100(p).sqrt()) * S_numerical / target_ratio:.8f}")

# What is √167 · Σ exactly?
val = float(RR100(p).sqrt()) * S_numerical
print(f"\n  √167 · Σ h²/(w·√|D|) = {val:.6f}")
print(f"  = Z_A·β₀/(2π) · {val/target_ratio:.6f}")
print(f"  = 132/(2π) · {val/target_ratio:.6f}")
print(f"  = {132/(2*float(pi_val)):.6f} · {val/target_ratio:.6f}")

# Try: is √p · Σ related to the Eichler mass?
eichler = float(mass_exact)
print(f"\n  √p · Σ / M(p) = {val / eichler:.8f}")
print(f"  = {val/eichler:.6f}")
print(f"  Compare: n_c / (2π) = {n_c / (2*float(pi_val)):.6f}")
print(f"  Compare: 1/(2√q) = {1/(2*float(RR100(q).sqrt())):.6f}")
print(f"  Compare: n_c·π / (2π·M) = {n_c*float(pi_val)/(2*float(pi_val)*eichler):.6f}")

# ─────────────────────────────────────────────────────────────────────
# (F) The Kronecker limit connection
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(F) KRONECKER LIMIT FORMULA")
print("="*80)

print(f"""
  The Kronecker limit formula at CM points:
    log|Delta(tau_D)| = -pi·sqrt|D|/6 · L'(chi_D, 0) / L(chi_D, 0) + const

  For fundamental D < -4: L(chi_D, 0) = -h(D)/w(D) · |D|  (functional eq)
  And L'(chi_D, 0) / L(chi_D, 0) = the logarithmic derivative at s=0.

  The Chowla-Selberg formula gives:
    |Delta(tau_D)|^(1/6) = (2pi)^(-1) * |D|^(1/4) * prod Gamma(a/|D|)^(character(a))
    (product over a mod |D| with Kronecker symbol)

  AT p=167: |Delta(tau_{-167})| is determined by the Chowla-Selberg product
  at the 11 reduced forms of discriminant -167.
""")

# Compute |Delta(tau_D)| at each CM point
def delta_at_cm(D, prec=200):
    """Compute |Delta(tau_D)| at the principal CM point of discriminant D."""
    aD = abs(D)
    b_form = aD % 2
    CC100 = ComplexField(100)
    RR100 = RealField(100)
    tau = CC100(-b_form + CC100(0,1) * CC100(aD).sqrt()) / 2
    two_pi_i_tau = CC100(2 * RR100.pi()) * CC100(0, 1) * tau
    q_val = two_pi_i_tau.exp()
    # Delta = q * prod(1-q^n)^24
    result = q_val
    for n in range(1, min(prec, 200)):
        factor = (1 - q_val**n)**24
        result *= factor
        if abs(q_val**n) < 1e-50:
            break
    return abs(result)

print(f"  |Delta(tau_D)| at each CM discriminant:")
print(f"  {'D':>5} | {'|Delta|':>18} | {'-log|Delta|/pi':>18} | {'sqrt|D|·h/6':>14}")
print(f"  " + "-"*70)

delta_sum = 0
for D in cm_discs:
    if D == -24:
        continue  # skip h=2 case
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    delta_val = float(delta_at_cm(D))
    log_delta = float(-log(RR100(delta_val))) if delta_val > 0 else 0
    sqD_h_6 = float(RR100(aD).sqrt()) * h / 6
    delta_sum += log_delta
    print(f"  {D:>5} | {delta_val:>18.6e} | {log_delta/float(pi_val):>18.6f} | {sqD_h_6:>14.6f}")

print(f"\n  Sum of -log|Delta|/pi = {delta_sum/float(pi_val):.6f}")

# ─────────────────────────────────────────────────────────────────────
# (G) The direct algebraic test: is 132 = 2π√167 · Σ exact or approximate?
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(G) IS THE 132 HIT EXACT OR APPROXIMATE?")
print("="*80)

# Compute at higher precision
RR200 = RealField(200)
pi200 = RR200.pi()

S_hp = RR200(0)
for D in cm_discs:
    aD = abs(D)
    K = QuadraticField(D)
    h = K.class_number()
    w = 2
    if D == -3: w = 6
    elif D == -4: w = 4
    S_hp += RR200(h**2) / (RR200(w) * RR200(aD).sqrt())

H_sqrt_p_hp = 2 * pi200 * RR200(p).sqrt() * S_hp
deficit = H_sqrt_p_hp - 132

print(f"  High-precision computation (200-bit):")
print(f"  2π√167 · Σ h²/(w·√|D|) = {float(H_sqrt_p_hp):.15f}")
print(f"  Z_A · β₀ = 132")
print(f"  Deficit = {float(deficit):.15f}")
print(f"  Relative = {float(deficit/132):.10e}")
print(f"  = {float(deficit):.6f}")

if abs(float(deficit)) > 0.01:
    print(f"\n  The identity is APPROXIMATE, not exact.")
    print(f"  H·√p = 132 + {float(deficit):.4f}")
    print(f"  The {float(deficit):.4f} deficit is {abs(float(deficit/132))*100:.3f}% of 132.")
    print(f"  This is a STRUCTURAL NEAR-MISS, not a theorem.")
    print(f"  But at 0.04%, it's the tightest non-trivial hit in the thesis.")
else:
    print(f"\n  THE IDENTITY IS EXACT TO 200-BIT PRECISION.")
    print(f"  2π√p · Σ h²/(w·√|D|) = Z_A · β₀ is a THEOREM.")

# ─────────────────────────────────────────────────────────────────────
# (H) What the deficit IS
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("(H) ANATOMY OF THE DEFICIT")
print("="*80)

deficit_val = float(deficit)
print(f"  Deficit = {deficit_val:.8f}")
print(f"  = {deficit_val:.6f}")
print(f"\n  Framework readings of the deficit:")
print(f"    deficit / (2π) = {deficit_val/(2*float(pi_val)):.6f}")
print(f"    deficit / α⁻¹ = {deficit_val/137.036:.6f}")
print(f"    deficit · Z_A = {deficit_val*Z_A:.6f}")
print(f"    deficit · β₀ = {deficit_val*beta_0:.6f}")
print(f"    132 / H·√p = {132.0/float(H_sqrt_p_hp):.10f}")
print(f"    1 - 132/H·√p = {1 - 132.0/float(H_sqrt_p_hp):.10e}")

# Is the deficit the vacuum correction δ?
delta_alpha = 0.035999084  # the vacuum digits of α⁻¹
print(f"\n  α⁻¹ = 137.035999084 = 137 + δ where δ = {delta_alpha}")
print(f"  deficit = {deficit_val:.6f}")
print(f"  deficit / δ = {deficit_val/delta_alpha:.6f}")
print(f"  deficit / (δ/Z_A) = {deficit_val/(delta_alpha/Z_A):.6f}")

# ─────────────────────────────────────────────────────────────────────
# (I) Summary
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("SUMMARY")
print("="*80)

print(f"""
  THE IDENTITY (approximate, 0.04%):
    2π√167 · Σ h(D)²/(w(D)·√|D|) = 132.047 ≈ Z_A · β₀ = 132

  The 0.047 deficit is {deficit_val/132*100:.3f}% — the tightest non-trivial
  framework-integer match from any Heegner/CM computation.

  WHAT'S PROVED:
  - H(167) = (167+13)/12 = 15 [THEOREM: Eichler mass at p ≡ 11 mod 12]
  - 167 + 13 = 180 = Z_A · H(167) [COMPUTATION: p + N₊ = Z_A · H(p)]
  - The 10 CM discriminants are all framework integers [COMPUTATION]
  - The democratic photon eigenvector overlaps all 10 [THEOREM]

  WHAT'S NOT PROVED:
  - The identity 2π√p · Σ h²/(w·√|D|) = Z_A · β₀ is approximate (0.04%),
    not exact. The deficit {deficit_val:.4f} ≠ 0.
  - Whether the deficit has framework content (it could be a correction
    from the D=-167 Hilbert class polynomial's contribution to the full
    15-ideal-class sum vs the 10-discriminant sum).

  THE HONEST STATUS:
  The 132 hit is the strongest quantitative evidence that the 26D
  Heegner structure connects to the 4D Banach α-derivation. But it is
  a 0.04% match, not an identity. The deficit may close when the full
  15-ideal-class sum (including the D=-167 contribution with h=11)
  is used instead of the 10-discriminant sum. That computation is
  next (script 179).
""")

print("="*80)
print("Script 178 complete.")
print("="*80)
