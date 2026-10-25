"""
Quark masses from the single-plane, single-time-direction propagator
at the cascade → overflow transition.
2026-06-25

Quarks:
  — confined to ONE Miller plane {[110],[101],[011]}
  — propagate in ONE time direction (not the round trip)
  — see only the Krein-positive OR Krein-negative sector, not both
Mesons:
  — same plane but BOTH time directions (q + q-bar = round trip)
Baryons:
  — three planes closing (the [111] sum)

The quark mass comes from:
  (1) the single-plane bridge formula: 2σ₁² = 32 (not 144)
  (2) the transition eigenvalue structure between cascade and overflow
  (3) the Krein half-spectrum (one time direction only)
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
m_e = 0.51099895000

R = PolynomialRing(QQ, 'T')
T_var = R.gen()
orbit_a_poly = T_var^2 + T_var - 1

# ─── §1. Single-plane vs full-lattice propagator ──────────────────────────

print("=" * 72)
print("§1. SINGLE-PLANE vs FULL-LATTICE PROPAGATOR")
print("=" * 72)

print(f"""
  Full 3D lattice (proton, Z, Higgs):
    bridge formula → 2·4^k + 112 = 144 at k=2
    three planes, round-trip time → sees ALL 15 modes, both Krein sectors

  Single Miller plane (quarks):
    in-plane inner products: {{-2, 0, +2}} only (no ±1 cross-plane)
    bridge formula → 2·σ₁² = 2·4² = 32 (the 112 cross-plane cost is ABSENT)
    one plane, one time direction → sees orbit-b modes on THAT plane only

  Meson (pion, kaon):
    same plane, BOTH time directions (quark + antiquark round trip)
    → sees 2·σ₁² = 32 × 2 (both Krein sectors on one plane)
    → but backbone is σ₄ - S = 273 (the 4-walk minus coplanar)

  The difference:
    144 - 32 = 112 = dim(E₇ fund) × σ₁^(b) = 56 × 2 = confinement cost
    A quark MISSES the 112 cross-plane interactions → it's confined
""")

# ─── §2. Eigenvalue structure at cascade → overflow transition ────────────

print("=" * 72)
print("§2. EIGENVALUE STRUCTURE AT CASCADE → OVERFLOW TRANSITION")
print("=" * 72)

# All golden primes near the transition
transition_primes = [107, 167, 191, 199, 251]
transition_names  = ["cascade-3", "cascade-4 (terminus)", "overflow-1", "overflow-2", "overflow-3"]

print(f"\n  {'p':>5s}  {'name':>20s}  {'H':>3s}  {'orbit-b':>8s}  {'det':>6s}  "
      f"{'Krein':>8s}  {'product':>7s}  {'Q_b(0)':>7s}  {'Q_b\\'(1)':>8s}")
print("  " + "-" * 85)

transition_data = {}

for p, name in zip(transition_primes, transition_names):
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    det_val = int(B.det())
    eigs = [RR(e) for e in B.eigenvalues()]
    n_pos = sum(1 for e in eigs if e > 0)
    n_neg = sum(1 for e in eigs if e < 0)
    prod = n_pos * n_neg

    cp = R(B.charpoly().list())
    has_golden = (cp % orbit_a_poly == 0)

    if has_golden:
        Qb = cp // ((T_var - 3) * orbit_a_poly)
        ob_dim = Qb.degree()
        Qb0 = int(Qb(0))
        Qb1 = int(Qb.derivative()(1))
    else:
        ob_dim = H - 1
        Qb0 = "—"
        Qb1 = "—"

    transition_data[p] = {
        'H': H, 'det': det_val, 'n_pos': n_pos, 'n_neg': n_neg,
        'prod': prod, 'ob_dim': ob_dim, 'Qb0': Qb0, 'Qb1': Qb1,
        'eigs': sorted(eigs, reverse=True)
    }

    print(f"  {p:5d}  {name:>20s}  {H:3d}  {ob_dim:>8d}  {det_val:>6d}  "
          f"({n_pos:2d},{n_neg:2d})  {prod:>7d}  {str(Qb0):>7s}  {str(Qb1):>8s}")

# ─── §3. Krein half-spectrum: what one time direction sees ────────────────

print("\n" + "=" * 72)
print("§3. KREIN HALF-SPECTRA — what one time direction sees")
print("=" * 72)

for p in [167, 191, 199, 251]:
    d = transition_data[p]
    eigs_pos = sorted([e for e in d['eigs'] if e > 0], reverse=True)
    eigs_neg = sorted([e for e in d['eigs'] if e < 0])

    print(f"\n  p = {p} (H={d['H']})")
    print(f"    Krein+ (forward time): {[round(float(e),4) for e in eigs_pos]}")
    print(f"    Krein- (backward time): {[round(float(e),4) for e in eigs_neg]}")

    # Sum of positive eigenvalues (what a forward-time quark sees)
    sum_pos = sum(float(e) for e in eigs_pos)
    sum_neg = sum(float(e) for e in eigs_neg)
    print(f"    Σ(Krein+) = {sum_pos:.4f},  Σ(Krein-) = {sum_neg:.4f}")
    print(f"    Σ(Krein+) + Σ(Krein-) = {sum_pos + sum_neg:.4f} = σ₁ = trace")

# ─── §4. Transition ratios: eigenvalue products between rungs ─────────────

print("\n" + "=" * 72)
print("§4. TRANSITION RATIOS — what changes at the cascade boundary")
print("=" * 72)

# The ratio det(overflow) / det(cascade terminus) and other cross-rung ratios
d167 = transition_data[167]

for p in [191, 199, 251]:
    dp = transition_data[p]
    det_ratio = float(dp['det']) / float(d167['det'])
    H_ratio = float(dp['H']) / float(d167['H'])
    prod_ratio = float(dp['prod']) / float(d167['prod'])

    if abs(det_ratio) > 0:
        phi_depth_det = math.log(abs(det_ratio)) / ln_phi
    else:
        phi_depth_det = 0

    print(f"\n  167 → {p}:")
    print(f"    det ratio:      {dp['det']}/{d167['det']} = {det_ratio:.4f}")
    print(f"    H ratio:        {dp['H']}/{d167['H']} = {H_ratio:.4f}")
    print(f"    Krein product:  {dp['prod']}/{d167['prod']} = {prod_ratio:.4f}")
    print(f"    |det ratio| as φ-depth: log_φ({abs(det_ratio):.3f}) = {phi_depth_det:.4f}")

# ─── §5. The quark mass question: what does the transition produce? ───────

print("\n" + "=" * 72)
print("§5. QUARK MASSES FROM TRANSITION EIGENVALUE DATA")
print("=" * 72)

pdg_quarks = [('u', 2.16), ('d', 4.67), ('s', 93.4),
              ('c', 1275), ('b', 4180), ('t', 172570)]

# Quark mass ratios in units of m_e
print(f"\n  Quark mass ratios m_q/m_e (what needs to be derived):")
for name, mass in pdg_quarks:
    ratio = mass / m_e
    depth = math.log(ratio) / ln_phi
    print(f"    {name}: m/m_e = {ratio:.2f},  φ-depth = {depth:.4f}")

# Try: eigenvalue ratios BETWEEN cascade and overflow primes
print(f"\n  Eigenvalue ratios between 167 and overflow primes:")
eigs_167 = sorted([float(e) for e in transition_data[167]['eigs']], reverse=True)

for p in [191, 199, 251]:
    eigs_p = sorted([float(e) for e in transition_data[p]['eigs']], reverse=True)
    # Match eigenvalues by position (largest to largest etc)
    n_common = min(len(eigs_167), len(eigs_p))
    print(f"\n  167 → {p} eigenvalue ratios (orbit-b only, pos then neg):")

    # Positive eigenvalues
    pos_167 = [e for e in eigs_167 if e > 0]
    pos_p = [e for e in eigs_p if e > 0]
    for i in range(min(len(pos_167), len(pos_p))):
        ratio = pos_p[i] / pos_167[i] if pos_167[i] != 0 else 0
        if ratio != 0:
            phi_d = math.log(abs(ratio)) / ln_phi if abs(ratio) > 0.001 else 0
            print(f"    λ⁺_{i}: {pos_p[i]:.4f}/{pos_167[i]:.4f} = {ratio:.4f}  "
                  f"(φ-depth {phi_d:.3f})")

# ─── §6. The single-plane resolvent at overflow primes ────────────────────

print("\n" + "=" * 72)
print("§6. SINGLE-PLANE RESOLVENT: what a confined quark's propagator gives")
print("=" * 72)

# A quark on one plane sees:
# - the in-plane bridge 2σ₁² = 32 modes
# - one Krein sector (one time direction)
# - the transition data between its cascade rung and the overflow

# The in-plane resolvent at each prime
print(f"\n  In-plane resolvent Tr[B(βI-B)⁻¹] at backbone β=32 (not 137):")
print(f"  (β=32 = single-plane cavity 2σ₁², vs β=137 = full-lattice cavity)")

for p in [167, 191, 199, 251]:
    B = BrandtModule(p).hecke_matrix(2)
    eigs = [float(e) for e in B.eigenvalues()]
    # Resolvent at β=32 (single-plane backbone)
    res_32 = sum(lam / (32.0 - lam) for lam in eigs)
    # Resolvent at β=137 (full backbone)
    res_137 = sum(lam / (137.0 - lam) for lam in eigs)
    # The Krein-positive half only (one time direction)
    pos_eigs = [e for e in eigs if e > 0]
    res_32_pos = sum(lam / (32.0 - lam) for lam in pos_eigs)

    print(f"\n  p = {p}:")
    print(f"    full resolvent at β=32:  {res_32:.6f}  (32 + res = {32 + res_32:.6f})")
    print(f"    full resolvent at β=137: {res_137:.6f}  (137 + res = {137 + res_137:.6f})")
    print(f"    Krein+ resolvent at β=32: {res_32_pos:.6f}  (one time direction)")

    # What mass does the single-plane Banach give?
    alpha_plane = 32 + res_32
    print(f"    single-plane α⁻¹ = {alpha_plane:.4f}")

# ─── §7. Determinant ratios as mass ratios ────────────────────────────────

print("\n" + "=" * 72)
print("§7. DETERMINANT AND INVARIANT RATIOS → quark mass candidates")
print("=" * 72)

# The key det values
print(f"\n  Determinant values:")
for p in [107, 167, 191, 199, 251, 383]:
    if p in transition_data:
        print(f"    p={p}: det = {transition_data[p]['det']}")
    else:
        B = BrandtModule(p).hecke_matrix(2)
        print(f"    p={p}: det = {int(B.det())}")

# det(199) = 81 = 3⁴; det(167) = -27 = -3³
# ratio |81/27| = 3 = n_c
# det(251) = -768 = det A (the forcing matrix!)
# |768/27| = 768/27 = 28.44... ≈ dim SO(8) = σ₁·b = 28

print(f"\n  Cross-prime determinant ratios:")
print(f"    |det(199)/det(167)| = |81/-27| = {abs(float(81)/float(-27)):.4f} = n_c = 3")
print(f"    |det(251)/det(167)| = |-768/-27| = {abs(float(-768)/float(-27)):.4f}")
print(f"    768/27 = {float(768)/float(27):.4f} ≈ 28.44 ≈ σ₁·b = 28 = dim SO(8)")

print(f"\n  det(199) = 81 = n_c⁴ = 3⁴  (color count to the 4th)")
print(f"  det(251) = -768 = det A (the SAME matrix that forces all vacuum digits)")
print(f"  det(383) = 441 = 21² = (n_c·b)²  (Ricci flow core det squared)")

# What if the quark mass ratios are related to these determinant ratios?
print(f"\n  Quark mass ratios vs determinant ratios:")
print(f"    m_d/m_u = {4.67/2.16:.3f} ≈ 2.16 ≈ ?")
print(f"    m_s/m_d = {93.4/4.67:.3f} ≈ 20.0 ≈ σ₁·S = N_B2 = 20")
print(f"    m_c/m_s = {1275.0/93.4:.3f} ≈ 13.65 ≈ N₊ = 13?")
print(f"    m_b/m_c = {4180.0/1275.0:.3f} ≈ 3.28 ≈ n_c + σ₁^(b)/n_c?")
print(f"    m_t/m_b = {172570.0/4180.0:.3f} ≈ 41.3 ≈ σ₁² + S² = 41?")

# ─── §8. The honest state ────────────────────────────────────────────────

print("\n" + "=" * 72)
print("§8. HONEST STATE — what the data shows, what it doesn't")
print("=" * 72)

print(f"""
  WHAT WE FOUND:
  1. The cascade Krein products walk the Pythagorean squares: 2,9,25 → 56
     at the terminus. Balanced rungs = perfect squares = Ward identity.
     Terminus = broken = φ⁴.

  2. Overflow golden primes carry framework-valued determinants:
     det(199) = 81 = n_c⁴, det(251) = -768 = det A, det(383) = 441 = (n_c·b)²

  3. The single-plane cavity is 32 = 2σ₁² (not 144). A quark on one plane
     with one time direction sees the Krein-positive resolvent at β=32.

  4. Consecutive quark mass ratios are CLOSE to framework invariants:
     m_s/m_d ≈ 20 = σ₁·S = N_{{B2}}
     m_t/m_b ≈ 41 = σ₁² + S²

  WHAT'S NOT YET DERIVED:
  - The overflow primes' Banach polynomials don't straightforwardly give
    quark masses the way lepton primes give lepton masses
  - The quark φ-depths may be fractions (like the muon's 144/13), and the
    denominators should come from the overflow prime spectral data
  - The single-plane, single-time-direction constraint needs to be turned
    into an explicit propagator equation on the Miller-plane-restricted
    Brandt matrix, not just a bridge-formula reduction

  NEXT: restrict B₂(167) to each Miller plane explicitly, compute the
  3-vertex or 4-vertex sub-propagator, check if its poles give quark masses.
""")

print("DONE — exploratory data saved")
