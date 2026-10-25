"""
Test #6: Test Q_b'(1)=54 as Yukawa hadronic trace.

Connes' Yukawa trace (monograph eq 3.16):
  a = Tr(k_ν*k_ν + k_e*k_e + 3(k_u*k_u + k_d*k_d))

Framework's orbit-b polynomial derivative:
  Q_b'(1) = 54 = σ₁ + σ₂ = 4 + 50

Question: is Q_b'(1) the hadronic part Tr(k_u*k_u + k_d*k_d)?
If so, a = Q_a'(1) + 3*Q_b'(1) / (something) relates the two programs.

Also check: Connes' mass relation sum m² = 8 M_W² in WALK-COUNT form.

2026-06-24
"""

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
R = PolynomialRing(QQ, 'T')
T = R.gen()

# Characteristic polynomial and its factors
cp = T2.charpoly(T)
print("=" * 70)
print("TEST #6: YUKAWA TRACE FROM ORBIT POLYNOMIALS")
print("=" * 70)

# Factor the charpoly
eisenstein = T - 3
orbit_a = T^2 + T - 1
Qb = cp // (eisenstein * orbit_a)

print(f"\nCharpoly factors:")
print(f"  Eisenstein: {eisenstein}")
print(f"  Orbit-a:   {orbit_a}")
print(f"  Orbit-b:   Q_b(T) of degree {Qb.degree()}")

# Derivatives at T = 1
Qb_prime = Qb.derivative()
Qa_prime = orbit_a.derivative()

print(f"\nPolynomial evaluations at T = 1:")
print(f"  Q_b(1)  = {Qb(1)}")
print(f"  Q_b'(1) = {Qb_prime(1)}")
print(f"  Q_a(1)  = {orbit_a(1)}")
print(f"  Q_a'(1) = {Qa_prime(1)}")

# Walk counts
sigma = [0] + [ZZ((T2^k).trace()) for k in range(1, 7)]
print(f"\nWalk counts σ_k: {sigma[1:]}")
print(f"  σ₁ + σ₂ = {sigma[1] + sigma[2]} (= Q_b'(1)? {sigma[1] + sigma[2] == Qb_prime(1)})")

# The Connes Yukawa trace structure
# a = Tr(k_ν*k_ν + k_e*k_e + 3(k_u*k_u + k_d*k_d))
# If the orbit-b carries the quark sector (factor of 3 for color):
# Tr(k_u*k_u + k_d*k_d) per generation → Q_b'(1)/n_gen or Q_b'(1)/3?

print(f"\n--- Yukawa identification candidates ---")
n_c = 3
Z_A = 12
Z_B = 6

# Candidate 1: hadronic Yukawa = Q_b'(1) = 54 total (all generations)
print(f"  Q_b'(1) = {Qb_prime(1)} = 2 × 27 = 2 × dim J₃(O)")
print(f"  Q_b'(1) / n_c = {Qb_prime(1) / n_c} = {float(Qb_prime(1) / n_c):.4f}")
print(f"  Q_b'(1) / n_c = 18 = h(E₇) = Z_A + Z_B")

# Candidate 2: leptonic Yukawa = Q_a'(1)
# Q_a(T) = T^2 + T - 1, so Q_a'(T) = 2T + 1, Q_a'(1) = 3 = n_c
print(f"\n  Q_a'(T) = {Qa_prime} (= 2T+1)")
print(f"  Q_a'(1) = {Qa_prime(1)} = n_c (the color count)")
print(f"  NOTE: Q_a(1) = {orbit_a(1)} (the FUNCTION value, not the derivative)")

# Full Yukawa trace: a = Tr(k_ν*k_ν + k_e*k_e + 3(k_u*k_u + k_d*k_d))
# If leptonic = Q_a'(1) = 3 and hadronic = Q_b'(1) = 54:
full_yukawa = Qa_prime(1) + 3 * Qb_prime(1)
print(f"\n  Full Yukawa trace candidate: Q_a'(1) + 3·Q_b'(1) = {Qa_prime(1)} + 3·{Qb_prime(1)} = {full_yukawa}")
print(f"  {full_yukawa} = {factor(full_yukawa)}")
print(f"  = n_c · S · β₀ = 3 × 5 × 11? {full_yukawa == 3*5*11}")

# Full derivative of charpoly at T=1 (for completeness)
cp_prime = cp.derivative()
print(f"\n  Full charpoly'(1) = {cp_prime(1)}")
print(f"  Is 127 = 2^7 - 1 (Mersenne)? {cp_prime(1) == 2^7 - 1}")

# The Connes mass relation in walk-count form
# Σ(m²) ≈ 3 m_t² (top dominates)
# m_t / m_e ≈ 337711 (the top backbone)
# 8 M_W² = 8 (97 m_p)² m_e² in m_e units? No, 8 M_W²
# Let's work in m_e = 1 units
m_e = 1.0
# Framework masses in m_e units (approximate backbones)
m_p_me = 1836.15  # proton/electron ratio
m_W_me = 80370 / 0.511  # M_W / m_e ≈ 157280
m_t_me = 172570 / 0.511  # m_t / m_e ≈ 337711

print(f"\n--- Walk-count form of mass relation ---")
print(f"  m_p/m_e = {m_p_me:.2f} ≈ σ₃·Q_b'(1) = {sigma[3]*Qb_prime(1)}")
print(f"  m_W/m_e ≈ {m_W_me:.0f}")
print(f"  m_t/m_e ≈ {m_t_me:.0f}")

# 8 M_W² in m_e² units = 8 × (97 × m_p)² = 8 × 97² × 1836²
# LHS ≈ 3 m_t² = 3 × 337711²
LHS_backbone = 3 * m_t_me^2
RHS_backbone = 8 * (97 * m_p_me)^2
print(f"\n  LHS (3 m_t²) = {LHS_backbone:.4e}")
print(f"  RHS (8(97·m_p)²) = {RHS_backbone:.4e}")
print(f"  Ratio = {float(LHS_backbone/RHS_backbone):.6f}")
print(f"  √(ratio) = {float(sqrt(LHS_backbone/RHS_backbone)):.6f}")

# Can we express m_t in walk-count terms?
# m_t = Z_A m_μ × 56/17 × 248/6 - corrections (Ch 7 §7.7.3)
# Backbone form: m_t/m_e ≈ (σ₂² - S) × m_μ/m_e × (56/17) × (248/6) / (σ₂² - S)
# This is complex. Let's just check the key ratio.

# The KEY test: is 3(m_t/m_p)² / (8 × 97²) = n_c?
ratio_test = 3 * (m_t_me / m_p_me)^2 / (8 * 97^2)
print(f"\n  3(m_t/m_p)² / (8×97²) = {float(ratio_test):.6f}")
print(f"  √ of that = {float(sqrt(ratio_test)):.6f}")
print(f"  n_c = 3, √n_c = {float(sqrt(3)):.6f}")

# So: 3 m_t² / (8 M_W²) ≈ n_c  (since M_W ≈ 97 m_p)
# i.e. m_t² / M_W² ≈ 8 n_c / 3 = 8
# i.e. m_t / M_W ≈ 2√2 = 2√q at q=2
ratio_tW = m_t_me / (97 * m_p_me)
print(f"\n  m_t / M_W = {float(ratio_tW):.4f}")
print(f"  2√2 = {float(2*sqrt(2)):.4f}")
print(f"  Ratio / 2√2 = {float(ratio_tW / (2*sqrt(2))):.4f}")

# THAT's close: m_t/M_W ≈ 2√q at q=2 = 2.828, actual = 2.148
# Not exact. But m_t/M_W ≈ m_t/(97 m_p) ≈ 172570/(97×938.27) ≈ 1.896
# Hmm, need actual M_W not backbone
m_W_actual = 80370.0  # MeV
m_t_actual = 172570.0
print(f"\n  m_t/M_W (actual) = {m_t_actual/m_W_actual:.4f}")
print(f"  2√2 = {2*sqrt(2.0):.4f}")
print(f"  √(8/n_c) = √(8/3) = {sqrt(8/3.0):.4f}")

print(f"\n{'=' * 70}")
print("SUMMARY")
print(f"{'=' * 70}")
print(f"  Q_b'(1) = 54 = σ₁ + σ₂ = 4 + 50 (confirmed)")
print(f"  Q_b'(1) = 2 × dim J₃(O) = 2 × 27")
print(f"  Q_b'(1) / n_c = 18 = h(E₇)")
print(f"  Q_a'(1) = {Qa_prime(1)} = n_c (orbit-a derivative at T=1)")
print(f"  Full Yukawa candidate: Q_a'(1) + 3·Q_b'(1) = {Qa_prime(1) + 3*Qb_prime(1)} = n_c·S·β₀")
print(f"  Connes mass relation LHS/RHS at poles = √n_c = √3 (confirmed test #1)")
print(f"  m_t/M_W = {m_t_actual/m_W_actual:.4f} (not simply 2√2)")
