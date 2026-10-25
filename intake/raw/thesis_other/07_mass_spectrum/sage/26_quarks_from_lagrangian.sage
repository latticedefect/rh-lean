"""
Quark masses from the Lagrangian's pole structure — NOT from φ^n fitting.
2026-06-25

Chapter 10 §10.1: Γ_eff(z) = -z + log P(z) + 122 log z
The orbit-b eigenvalues are the POLES of the matter propagator.
The Krein structure (8⁺,7⁻) splits the propagator into particle/antiparticle.
The Ward identity [W,T₂]=0 protects the pole positions.
The φ⁴ coupling F'''' > 0 (because 8 > 7) stabilises the vacuum at those poles.

Question: do the orbit-b poles, through the resolvent at each cascade rung,
produce the quark masses? Do the golden overflow primes {191,199,251,...}
carry quark Banach data the way lepton primes {197,263,349} carry lepton data?
"""

import math
from sage.all import *

m_e = 0.51099895000  # MeV
phi_f = (1 + math.sqrt(5)) / 2

# ─── §1. The Lagrangian's pole structure at 167 ────────────────────────────

print("=" * 72)
print("§1. ORBIT-B POLES OF THE EFFECTIVE ACTION AT p=167")
print("=" * 72)

Bmod = BrandtModule(167)
T2 = Bmod.hecke_matrix(2)
P = T2.charpoly()

# Factor the charpoly: (T-3)(T²+T-1)·Q_b(T)
R = PolynomialRing(QQ, 'T')
T_var = R.gen()
P_QQ = R(P.list())
factors = P_QQ.factor()

print(f"\n  charpoly(B₂(167)) factors:")
for f, mult in factors:
    print(f"    {f}  (mult {mult})")

# Extract orbit-b factor
eisenstein = T_var - 3
orbit_a = T_var^2 + T_var - 1
Q_b = P_QQ // (eisenstein * orbit_a)
print(f"\n  Q_b(T) = {Q_b}")
print(f"  deg(Q_b) = {Q_b.degree()}")

# Orbit-b eigenvalues (the matter poles)
Q_b_roots = [RR(r) for r, _ in Q_b.roots(RR)]
Q_b_roots.sort(reverse=True)
print(f"\n  Orbit-b eigenvalues (matter poles):")
for i, r in enumerate(Q_b_roots):
    sign = "+" if r > 0 else "-"
    print(f"    λ_{i+1} = {float(r):+.6f}  (Krein {sign})")

# The resolvent at each orbit-b pole
beta_star = 137.036
print(f"\n  Resolvent residues at β* = {beta_star}:")
for i, lam in enumerate(Q_b_roots):
    residue = 1.0 / (beta_star - float(lam))
    print(f"    1/(β* - λ_{i+1}) = {residue:.8f}")

# ─── §2. The propagator and its mass content ──────────────────────────────

print("\n" + "=" * 72)
print("§2. MATTER PROPAGATOR: orbit-b resolvent = quark Green's function")
print("=" * 72)

# The matter propagator is Tr[(zI - B|_orbit-b)^{-1}]
# At z = β*, each pole contributes 1/(β* - λ_i)
# The PRODUCT of these is Q_b(β*) in the denominator

Q_b_at_beta = Q_b(beta_star)
Q_b_prime_at_1 = Q_b.derivative()(1)
Q_b_at_0 = Q_b(0)

print(f"\n  Q_b(β*=137.036) = {float(Q_b_at_beta):.6e}")
print(f"  Q_b'(1) = {Q_b_prime_at_1}  (= σ₁ + σ₂ = 4 + 50 = 54 = 2·dim J₃(O))")
print(f"  Q_b(0)  = {Q_b_at_0}  (= n_c² = 9 = h^∨(F₄))")
print(f"  |det orbit-b sector| = {abs(Q_b_at_0)} = {abs(Q_b_at_0)}")

# Key invariants
print(f"\n  Proton backbone: σ₃ · Q_b'(1) = 34 × 54 = {34*54}")
print(f"  Pion backbone:   σ₄ - S = 278 - 5 = {278-5}")
print(f"  These COME FROM Q_b — the orbit-b polynomial IS the quark sector")

# ─── §3. Each cascade rung's orbit-b structure ────────────────────────────

print("\n" + "=" * 72)
print("§3. ORBIT-B POLYNOMIAL AT EACH CASCADE RUNG")
print("=" * 72)

cascade = [(23, "seed"), (67, "spacetime"), (107, "e-depth"), (167, "vacuum")]

for p, name in cascade:
    B = BrandtModule(p).hecke_matrix(2)
    cp = B.charpoly()
    cp_QQ = R(cp.list())

    # Check if orbit-a divides
    orbit_a_poly = T_var^2 + T_var - 1
    remainder = cp_QQ % orbit_a_poly
    has_golden = (remainder == 0)

    H = B.nrows()
    sigma1 = int(B.trace())
    det_val = int(B.det())

    # Orbit-b: remove Eisenstein and orbit-a if present
    eis = T_var - (2 + 1)  # Eisenstein eigenvalue = q+1 = 3
    if has_golden:
        Qb = cp_QQ // (eis * orbit_a_poly)
        Qb_prime_1 = Qb.derivative()(1)
        Qb_at_0 = Qb(0)
        ob_dim = Qb.degree()
    else:
        Qb_prime_1 = "N/A (no golden)"
        Qb_at_0 = "N/A"
        ob_dim = H - 1  # just remove Eisenstein

    print(f"\n  p = {p} ({name}), H = {H}, σ₁ = {sigma1}, det = {det_val}")
    print(f"    golden eigenvalue present: {has_golden}")
    print(f"    orbit-b dim: {ob_dim}")
    if has_golden:
        print(f"    Q_b'(1) = {Qb_prime_1}")
        print(f"    Q_b(0)  = {Qb_at_0}")

# ─── §4. The golden overflow primes — do they carry quark Banach data? ────

print("\n" + "=" * 72)
print("§4. GOLDEN OVERFLOW PRIMES: candidate quark curves")
print("=" * 72)

print(f"\n  The cascade terminates at 167 (T₅=15).")
print(f"  Golden-φ primes PAST 167 (where T²+T-1 | charpoly):")

overflow_primes = []
for p in prime_range(168, 400):
    B = BrandtModule(p).hecke_matrix(2)
    cp = R(B.charpoly().list())
    if cp % orbit_a_poly == 0:
        overflow_primes.append(p)

for p in overflow_primes:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    cp = R(B.charpoly().list())
    Qb = cp // ((T_var - 3) * orbit_a_poly)
    Qb_prime_1 = Qb.derivative()(1)
    det_val = int(B.det())

    # Check Banach resolvent at backbone 137
    eigs = [RR(e) for e in B.eigenvalues()]
    resolvent = sum(float(lam) / (137.0 - float(lam)) for lam in eigs)

    print(f"\n  p = {p}, H = {H}, det = {det_val}")
    print(f"    Q_b'(1) = {Qb_prime_1}")
    print(f"    resolvent at β=137: {resolvent:.6f}")
    print(f"    α⁻¹ candidate = 137 + resolvent = {137 + resolvent:.6f}")

# ─── §5. Test: do overflow primes' Banach polynomials hit quark masses? ───

print("\n" + "=" * 72)
print("§5. BANACH POLYNOMIALS AT OVERFLOW PRIMES → quark masses?")
print("=" * 72)

print(f"\n  For leptons, the mass comes from a degree-(H(p)+1) Banach polynomial")
print(f"  at the lepton's own prime. Does the same work for quarks at overflow primes?")

# The lepton Banach form: solve det(αI - B₂(p)) polynomial for α,
# then m = backbone × m_e with the Banach root giving the correction
# For quarks: the backbone is a walk count on 167, but the CORRECTION
# might come from a Banach iteration at an overflow prime

pdg_quarks = {'u': 2.16, 'd': 4.67, 's': 93.4, 'c': 1275, 'b': 4180, 't': 172570}

# What mass ratios do the overflow primes produce through their Q_b'(1)?
print(f"\n  Overflow prime mass-ratio candidates (via Q_b'(1) × σ₃(p) / anchor):")
for p in overflow_primes[:6]:
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    cp = R(B.charpoly().list())
    Qb = cp // ((T_var - 3) * orbit_a_poly)
    Qb_prime_1 = int(Qb.derivative()(1))
    sigma3_p = int((B^3).trace())
    det_p = int(B.det())

    # Various mass candidates
    ratio1 = abs(sigma3_p * Qb_prime_1)  # proton-like backbone
    mass1 = ratio1 * m_e if ratio1 < 5000 else ratio1 * m_e / 1000

    print(f"\n  p = {p}: H={H}, σ₃={sigma3_p}, Q_b'(1)={Qb_prime_1}, det={det_p}")
    print(f"    σ₃·Q_b'(1) = {sigma3_p}·{Qb_prime_1} = {sigma3_p * Qb_prime_1}")

    # Check if any ratio of p's invariants hits a quark mass ratio
    for qname, qmass in pdg_quarks.items():
        target_ratio = qmass / m_e
        # Does any simple combination of p's invariants hit this?
        for combo_name, combo_val in [
            (f"Q_b'(1)", Qb_prime_1),
            (f"sigma3", sigma3_p),
            (f"|det|", abs(det_p)),
            (f"H", H),
            (f"sigma3·H", sigma3_p * H),
        ]:
            if combo_val > 0:
                ratio_check = target_ratio / combo_val
                if 0.8 < ratio_check < 1.2:
                    dev = abs(combo_val * m_e - qmass) / qmass * 100
                    print(f"    → {qname} quark: {combo_name}={combo_val} × m_e = {combo_val*m_e:.1f} MeV "
                          f"(PDG {qmass}, dev {dev:.1f}%)")

# ─── §6. The Krein at overflow primes ──────────────────────────────────────

print("\n" + "=" * 72)
print("§6. KREIN SIGNATURES AT OVERFLOW PRIMES")
print("=" * 72)

for p in overflow_primes[:6]:
    B = BrandtModule(p).hecke_matrix(2)
    eigs = [RR(e) for e in B.eigenvalues()]
    n_pos = sum(1 for e in eigs if e > 0)
    n_neg = sum(1 for e in eigs if e < 0)
    prod = n_pos * n_neg
    is_sq = ZZ(prod).is_square()
    sq_tag = f"= {isqrt(prod)}² PERFECT" if is_sq else "not square"

    print(f"  p={p:4d}  ({n_pos:2d}⁺,{n_neg:2d}⁻)  n₊·n₋={prod:4d}  {sq_tag}  "
          f"index={n_pos-n_neg:+d}")

print(f"\n  Compare: at 167, (8,7), product 56 = dim(E₇ fund)")
print(f"  The perfect-square status at overflow primes tells us whether they")
print(f"  are in the Ward/gravity regime (balanced) or the φ⁴/matter regime (broken)")

print("\n\nDONE — exploratory, not conclusive")
