"""
Tower-level Yukawa traces: H(p) × h(-p) at all four framework levels.

The framework isn't one prime — it's a tower {167, 197, 263, 349}.
Each level has its own Brandt matrix B₂(p), its own spectral triple,
its own orbit polynomials. The Yukawa trace at each level should be
computed from that level's own data.

Also test: H(197) × h(-197) = 17 × 10 = 170 — Connes' original
(falsified) Higgs mass prediction in GeV. Coincidence or structural?

2026-06-25
"""

R = PolynomialRing(QQ, 'T')
T = R.gen()

levels = [167, 197, 263, 349]
level_names = ['vacuum/α', 'electron', 'muon', 'tau']

print("=" * 70)
print("TOWER-LEVEL YUKAWA TRACES: H(p) × h(-p) at all framework levels")
print("=" * 70)

for p, name in zip(levels, level_names):
    print(f"\n{'─' * 60}")
    print(f"Level p = {p} ({name})")
    print(f"{'─' * 60}")

    B = BrandtModule(p)
    T2_mat = B.hecke_matrix(2)
    Hp = T2_mat.nrows()

    # Class number of Q(√-p)
    hp = QuadraticField(-p).class_number()

    # Characteristic polynomial and factorization
    cp = T2_mat.charpoly(T)

    # Factor out Eisenstein (T - (q+1)) = (T - 3) for q=2
    eis = T - 3
    if cp % eis == 0:
        cuspidal = cp // eis
    else:
        cuspidal = cp
        print(f"  WARNING: Eisenstein T-3 does not divide charpoly")

    # Check if orbit-a T²+T-1 divides
    orbit_a = T^2 + T - 1
    has_golden = (cuspidal % orbit_a == 0)

    if has_golden:
        Qb = cuspidal // orbit_a
        Qa_prime_at_1 = orbit_a.derivative()(1)
        Qb_prime_at_1 = Qb.derivative()(1)
        Qb_at_1 = Qb(1)
    else:
        Qb = cuspidal
        Qa_prime_at_1 = None
        Qb_prime_at_1 = Qb.derivative()(1)
        Qb_at_1 = Qb(1)

    # Walk counts
    sigma_1 = ZZ(T2_mat.trace())
    sigma_2 = ZZ((T2_mat^2).trace())

    # Full charpoly derivative at T=1
    cp_prime_at_1 = cp.derivative()(1)

    print(f"  H(p) = {Hp}")
    print(f"  h(-p) = {hp}")
    print(f"  H(p) × h(-p) = {Hp * hp}")
    print(f"  σ₁ = {sigma_1}, σ₂ = {sigma_2}, σ₁+σ₂ = {sigma_1 + sigma_2}")
    print(f"  Has golden factor T²+T-1: {has_golden}")

    if has_golden:
        print(f"  Q_a'(1) = {Qa_prime_at_1}")
        print(f"  Q_b'(1) = {Qb_prime_at_1}")
        print(f"  Q_b(1)  = {Qb_at_1}")
        print(f"  Q_b'(1) = σ₁+σ₂? {Qb_prime_at_1 == sigma_1 + sigma_2}")
        yukawa_candidate = Qa_prime_at_1 + 3 * Qb_prime_at_1
        print(f"  Yukawa trace candidate Q_a'(1) + 3·Q_b'(1) = {yukawa_candidate}")
        print(f"  = H(p)×h(-p)? {yukawa_candidate == Hp * hp}")
    else:
        print(f"  Cuspidal Q'(1) = {Qb_prime_at_1}")
        print(f"  Cuspidal Q(1) = {Qb_at_1}")

    print(f"  charpoly'(1) = {cp_prime_at_1}")
    if cp_prime_at_1 != 0:
        fac = factor(abs(cp_prime_at_1))
        print(f"  |charpoly'(1)| = {abs(cp_prime_at_1)} = {fac}")

# Summary table
print(f"\n{'=' * 70}")
print("SUMMARY TABLE")
print(f"{'=' * 70}")
print(f"{'Level':>8} {'H(p)':>6} {'h(-p)':>6} {'HxH':>6} {'s1+s2':>8} {'cpD(1)':>10} {'Golden?':>8}")

for p, name in zip(levels, level_names):
    B = BrandtModule(p)
    T2_mat = B.hecke_matrix(2)
    Hp = T2_mat.nrows()
    hp = QuadraticField(-p).class_number()
    cp = T2_mat.charpoly(T)
    s1 = ZZ(T2_mat.trace())
    s2 = ZZ((T2_mat^2).trace())
    has_g = (cp % (T^2 + T - 1) == 0) if (cp % (T-3) == 0) else False
    if cp % (T-3) == 0:
        cusp = cp // (T-3)
        has_g = (cusp % (T^2+T-1) == 0)
    cp1 = cp.derivative()(1)
    print(f"{p:>8} {Hp:>6} {hp:>6} {Hp*hp:>6} {s1+s2:>8} {cp1:>10} {'YES' if has_g else 'no':>8}")

# The 170 coincidence
print(f"\n{'=' * 70}")
print("THE 170 COINCIDENCE")
print(f"{'=' * 70}")
print(f"  H(197) × h(-197) = 17 × 10 = 170")
print(f"  Connes' original (1996) Higgs mass prediction: ~170 GeV")
print(f"  Framework's corrected Higgs mass: 133 m_p = 125.25 GeV")
print(f"  The 2013 σ scalar corrects 170 → 126 GeV")
print(f"  Is 170 the ELECTRON-LEVEL Yukawa trace = Connes' uncorrected Higgs?")

# Tower chords
print(f"\n{'=' * 70}")
print("TOWER CHORDS")
print(f"{'=' * 70}")
Hps = []
hps = []
products = []
for p in levels:
    B = BrandtModule(p)
    Hp = B.hecke_matrix(2).nrows()
    hp = QuadraticField(-p).class_number()
    Hps.append(Hp)
    hps.append(hp)
    products.append(Hp * hp)

print(f"  H(p) values:   {Hps}  sum = {sum(Hps)}")
print(f"  h(-p) values:  {hps}  sum = {sum(hps)}")
print(f"  H×h products:  {products}  sum = {sum(products)}")
print(f"")
print(f"  Σ H(p) = {sum(Hps)} = {factor(sum(Hps))}")
print(f"  Σ h(-p) = {sum(hps)} = |Φ(F₄)| = {sum(hps) == 48}")
print(f"  Σ H×h = {sum(products)} = {factor(sum(products))}")

# Ratios
print(f"\n  H×h ratios between levels:")
for i in range(len(levels)-1):
    print(f"    {levels[i+1]}/{levels[i]}: {products[i+1]}/{products[i]} = {float(products[i+1]/products[i]):.4f}")
