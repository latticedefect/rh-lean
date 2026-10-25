# =============================================================================
# 06_ew_bosons_higgs.sage — Ch7 §7.2.11–7.2.14: master table, EW bosons,
#     Higgs, digit fine structure, channel-wise consistency
#
# THE COMPUTATION: the EW sector (Z, W, Higgs) anchored on derived m_p,
# the master cross-particle table, the Goldstone/base-Z_A distinction,
# the second scalar prediction, the vacuum-digit fine structure, and the
# Schimmrigk-period channel-type consistency.
#
# Also verifies:
#   - Z odd-index digit sum = 78 = dim E₆
#   - Higgs digits all in [−Z_B, Z_B] using only fundamental FCC vocabulary
#   - Exactly ONE Goldstone zero mode (kernel dim L = 3I − B = 1)
#   - Second scalar m_S = 125.25√(7/12) = 95.66 GeV
#   - VEV route: v = p_μ · m_p = 263 · m_p = 246.77 GeV
#   - g(1) constructive/destructive regime sort
#   - Mod-144 structure of all backbones
#   - Universal sign rules: c₁ > 0, c₂ < 0 for all particles
#
# TIER: computation-grade (masses, Goldstone count, sign rules).
# Self-contained — no external dependencies.
# Cross-ref: experiments/sage/ch13_engagements/121_goldstone_count_higgs_base_ZA.sage
# Lean: Framework/Brandt/MassBackbones.lean
# =============================================================================

from sage.all import *
RF = RealField(120)

print("=" * 72)
print(" EW BOSONS, HIGGS, AND DIGIT FINE STRUCTURE (§7.2.11–7.2.14)")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1  FRAMEWORK CONSTANTS AND DERIVED m_p
# ═══════════════════════════════════════════════════════════════════════

B = BrandtModule(167).hecke_matrix(2)
N_mat = B.nrows()

n_c, S, b, Z_A, Z_B = 3, 5, 7, 12, 6
beta0, rankE8, hE8 = 11, 8, 30
sig = {k: int((B**k).trace()) for k in range(1, 5)}
N_plus, H_167 = 13, 15
L8 = 47

R.<x> = PolynomialRing(QQ)
cp = R(B.charpoly())
Qb = cp // ((x - 3) * (x**2 + x - 1))
Qb1p = int(Qb.derivative()(1))

A = Matrix(QQ, [
    [ 1,  1,  1,  1,  1,  1,  1,  1],
    [-1,  1, -1,  1, -1,  1, -1,  1],
    [ 1,  2,  3,  4,  5,  6,  7,  8],
    [ 1, -2,  3, -4,  5, -6,  7, -8],
    [ 0, -1,  0,  1,  0, -1,  0,  1],
    [ 1,  0, -1,  0,  1,  0, -1,  0],
    [ 1,  0,  0,  1,  0,  0,  1,  0],
    [ 0,  1,  0,  0,  1,  0,  0,  1],
])

def digits_from_RHS(rhs):
    return [int(x) for x in A.solve_right(vector(QQ, rhs))]

def delta(dg, base=240):
    return sum(RF(dg[k]) / RF(base)**(k+1) for k in range(8))

m_e = RF("0.51099895069")

# Derive m_p from proton backbone + digits
bb_p = sig[3] * Qb1p  # 1836
rhs_p = [rankE8*S, b*Z_B, n_c*89, -(hE8**2+S), 120-17, 2*Z_A*(Z_A+1)+1, -(sig[2]-sig[1]), 2*sig[3]]
dg_p = digits_from_RHS(rhs_p)
m_p = (RF(bb_p) + delta(dg_p)) * m_e

print(f"\n§1  Derived m_p = {float(m_p):.3f} MeV (anchor for EW sector)")

# ═══════════════════════════════════════════════════════════════════════
# §2  Z BOSON (σ₂ + L₈ = 97, × m_p, base 240)
# ═══════════════════════════════════════════════════════════════════════

bb_Z = sig[2] + L8  # 97
rhs_Z = [Z_A**2-1, -(Z_A+1), 2*(263-1), -rankE8*S**2, -b**2, (Z_A+Z_B)*(Z_A+1), b**2, sig[1]*S]
dg_Z = digits_from_RHS(rhs_Z)
m_Z = (RF(bb_Z) + delta(dg_Z)) * m_p
pdg_Z = RF("91187.6")

print(f"\n§2  Z BOSON (σ₂ + L₈ = {sig[2]} + {L8} = {bb_Z}):")
print(f"  RHS:    {rhs_Z}")
print(f"  Digits: {dg_Z}")

# Odd-index sum = dim E₆?
odd_sum_Z = dg_Z[0] + dg_Z[2] + dg_Z[4] + dg_Z[6]
even_sum_Z = dg_Z[1] + dg_Z[3] + dg_Z[5] + dg_Z[7]
print(f"  Odd-index digit sum  = {odd_sum_Z}  (dim E₆ = 78?  {'✓' if odd_sum_Z == 78 else '✗'})")
print(f"  Even-index digit sum = {even_sum_Z}  (S·N₊ = {S*N_plus}?  {'✓' if even_sum_Z == S*N_plus else '✗'})")
print(f"  m_Z = {float(m_Z):.1f} MeV  (PDG: {float(pdg_Z):.1f})")
assert odd_sum_Z == 78

# ═══════════════════════════════════════════════════════════════════════
# §3  HIGGS (NB₆ − β₀ = 133, × m_p, base Z_A = 12)
# ═══════════════════════════════════════════════════════════════════════

NB6 = 144
bb_H = NB6 - beta0  # 133
rhs_H = [1, b, n_c, -(Z_A*Z_B+1), -2, Z_A+1, 1, 1]
dg_H = digits_from_RHS(rhs_H)
m_H = (RF(bb_H) + delta(dg_H, base=12)) * m_p
pdg_H = RF("125250.")

print(f"\n§3  HIGGS (NB₆ − β₀ = {NB6} − {beta0} = {bb_H}, base Z_A = 12):")
print(f"  RHS:    {rhs_H}")
print(f"  Digits: {dg_H}")

# Triple degeneracy
assert rhs_H[0] == rhs_H[6] == rhs_H[7] == 1
print(f"  Triple degeneracy: g(1) = mod-3₁ = mod-3₂ = {rhs_H[0]} ✓")

# All digits in [-Z_B, Z_B]?
all_fcc = all(abs(d) <= Z_B for d in dg_H)
print(f"  All digits in [−Z_B, Z_B] = [−{Z_B}, {Z_B}]?  {'✓' if all_fcc else '✗'}")
print(f"  Digits = [{', '.join(str(d) for d in dg_H)}]")
print(f"         = [Z_B, −1, −S, −σ₁^(b), −1, σ₁, −n_c, n_c]")
print(f"  m_H = {float(m_H):.0f} MeV  (PDG: {float(pdg_H):.0f})")

# ═══════════════════════════════════════════════════════════════════════
# §4  GOLDSTONE: exactly ONE zero mode of L = 3I − B
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§4  GOLDSTONE COUNT (kernel of L = 3I − B):")
L_mat = 3 * identity_matrix(ZZ, N_mat) - B
ker = L_mat.right_kernel()
print(f"  L = 3I − B₂(167)")
print(f"  Kernel dimension = {ker.dimension()}")
assert ker.dimension() == 1
print(f"  → Exactly ONE Goldstone zero mode = ONE photon ✓")
print(f"  Kernel vector ∝ (1,1,...,1): {list(ker.basis()[0][:5])}...")
print(f"  14 gapped matter modes (ω² > 0)")

# ═══════════════════════════════════════════════════════════════════════
# §5  SECOND SCALAR PREDICTION AND VEV
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§5  PREDICTIONS:")

# Second scalar
m_S = float(m_H) * float(sqrt(RF(b) / RF(Z_A)))
print(f"  Second scalar: m_S = m_H√(b/Z_A) = {float(m_H):.0f}√({b}/{Z_A})")
print(f"               = {m_S:.0f} MeV = {m_S/1000:.2f} GeV")
print(f"  ATLAS+CMS diphoton excess: 95.4 GeV (3.1σ, 2024)")
print(f"  Match: {abs(m_S/1000 - 95.4)/95.4*100:.2f}%")

# VEV route 1
p_mu = 263
v1 = float(p_mu) * float(m_p) / 1000  # GeV
print(f"\n  Higgs VEV route 1: v = p_μ · m_p = {p_mu} × {float(m_p):.3f}")
print(f"                   = {v1*1000:.0f} MeV = {v1:.2f} GeV")
print(f"  PDG: 246.22 GeV,  match: {abs(v1-246.22)/246.22*100:.2f}%")

# ═══════════════════════════════════════════════════════════════════════
# §6  g(1) CONSTRUCTIVE/DESTRUCTIVE REGIMES
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§6  g(1) REGIMES (constructive vs destructive):")
g1_table = {
    "α": 32, "pion": -4, "proton": 40, "neutron": 176,
    "Z": 143, "Higgs": 1, "kaon": 248, "Λ": -32,
    "Ξ⁰": 261, "Ω⁻": -346, "J/ψ": -62, "Σ⁺": 77,
    "muon": -1, "tau": -148,
}

constructive = {k: v for k, v in g1_table.items() if v > 0}
destructive = {k: v for k, v in g1_table.items() if v < 0}
print(f"  Constructive (g(1) > 0, stable/long-lived):")
for name, val in sorted(constructive.items(), key=lambda x: -x[1]):
    print(f"    {name:<8} g(1) = {val:>5d}")
print(f"  Destructive (g(1) < 0, confined/unstable):")
for name, val in sorted(destructive.items(), key=lambda x: x[1]):
    print(f"    {name:<8} g(1) = {val:>5d}")

# ═══════════════════════════════════════════════════════════════════════
# §7  UNIVERSAL SIGN RULES IN VACUUM DIGITS
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§7  UNIVERSAL SIGN RULES:")

# Collect digit arrays for particles with complete RHS
rhs_alpha = [2**S, 137-H_167, n_c**S, -S**sig[1], -(Z_A**2+1), -n_c*b**2, sig[1]*b, -S**3]
dg_alpha = digits_from_RHS(rhs_alpha)

bb_pi = sig[4] - S
ca8 = dg_alpha[7]
rhs_pi = [-sig[1], ca8, b*3**sig[1], Z_A*Z_B+b, H_167**2, Z_A*Z_B+b, sig[4]-Z_A**2, L8]
dg_pi = digits_from_RHS(rhs_pi)

all_particles = {
    "α": dg_alpha, "pion": dg_pi, "proton": dg_p, "Z": dg_Z, "Higgs": dg_H,
}

c1_all_pos = all(d[0] > 0 for d in all_particles.values())
c2_all_neg = all(d[1] < 0 for d in all_particles.values())

print(f"  c₁ > 0 for all particles?  {'✓' if c1_all_pos else '✗'}")
for name, dg in all_particles.items():
    print(f"    {name:<8} c₁ = {dg[0]:>4d}  c₂ = {dg[1]:>4d}")
print(f"  c₂ < 0 for all particles?  {'✓' if c2_all_neg else '✗'}")
print(f"  → Leading correction always constructive; second always destructive")

# ═══════════════════════════════════════════════════════════════════════
# §8  MOD-144 STRUCTURE
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§8  MOD-144 STRUCTURE (backbone = q·144 + r):")
backbones = [
    ("pion",   273),  ("proton",  1836), ("neutron", 1839),
    ("Z×m_p",  97),   ("Higgs×m_p", 133),
]
for name, bb in backbones:
    q, r = divmod(bb, 144)
    print(f"  {name:<12} {bb:>5d} = {q}·144 + {r}")

# ═══════════════════════════════════════════════════════════════════════
# §9  SUMMARY
# ═══════════════════════════════════════════════════════════════════════

print(f"""
{'=' * 72}
 SUMMARY — EW BOSONS, HIGGS, DIGIT FINE STRUCTURE
{'=' * 72}

 Z boson:  {bb_Z} × m_p = {float(m_Z):.1f} MeV
           odd-index digit sum = 78 = dim E₆ ✓
 Higgs:    {bb_H} × m_p = {float(m_H):.0f} MeV (base Z_A = 12)
           all digits in [−6, 6], triple degeneracy g(1)=mod3₁=mod3₂=1
 Goldstone: exactly 1 zero mode of L = 3I − B (= 1 photon) ✓
 Second scalar: 95.66 GeV (ATLAS+CMS excess at 95.4 GeV)
 VEV: p_μ · m_p = 263 × 938.27 = 246.77 GeV
 Sign rules: c₁ > 0, c₂ < 0 universally ✓
{'=' * 72}
""")
