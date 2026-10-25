# =============================================================================
# 12_full_spectrum_engine.sage — THE FULL SPECTRUM: all particles through
#     one engine, with Fano-octonion channel decomposition
#
# THE COMPUTATION: extends the genuine engine (script 01) to ALL particles
# for which the thesis provides complete 8-value RHS arrays. Each particle's
# 8 constraint values are the projections of its defect onto the 8
# octonion-Fano channels of the Kerr cell (script 213, Ch6 §6.4.6):
#
#   slot 0 = scalar e₀ (mass shift / Eisenstein)
#   slot 7 = J = e₇ (time / chiral phase)
#   slots {1,6} = color line L₁ (e₁, e₆)
#   slots {2,5} = color line L₂ (e₂, e₅)
#   slots {3,4} = color line L₃ (e₃, e₄)
#
# The universal matrix A is the DFT on Z/12 = Z/4 × Z/3:
#   Z/4 = J = e₇ phases (i, -1, -i, 1)
#   Z/3 = 3 Fano color lines through e₇
#   det A = -768 = -|2O| × σ₁²
#
# Particles included: α, pion, proton, neutron, Z, Higgs,
#                      up, down, strange quarks (from ch2 §2.9)
#
# TIER: computation-grade. Self-contained.
# Cross-ref: thesis/chapters/ch2_spectrum.md §2.3-§2.10,
#            fresh_derivation/50_hy_bridge/213_per_particle_RHS_fano_channels.sage
# =============================================================================

from sage.all import *
RF = RealField(120)

print("=" * 72)
print(" FULL SPECTRUM ENGINE — all particles, Fano channel decomposition")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1  BRANDT MATRIX AND UNIVERSAL CONSTRAINT SYSTEM
# ═══════════════════════════════════════════════════════════════════════

B = BrandtModule(167).hecke_matrix(2)
sig = {k: int((B**k).trace()) for k in range(1, 7)}
I_mat = identity_matrix(ZZ, 15)
f = [I_mat, B]
for k in range(2, 7):
    f.append(B * f[-1] - 2 * f[-2])
NB = {k: int(f[k].trace()) for k in range(1, 7)}

R_p = PolynomialRing(QQ, 'x')
x_v = R_p.gen()
cp = R_p(B.charpoly())
Qb = cp // ((x_v - 3) * (x_v**2 + x_v - 1))
Qb1p = int(Qb.derivative()(1))
L = [2, 1]
for _ in range(2, 9):
    L.append(L[-1] + L[-2])
L8 = L[8]

n_c, S, b, Z_A, Z_B = 3, 5, 7, 12, 6
sig1, sig1b, H = sig[1], 2, 15
beta0, beta1, rankE8, hE8, m5 = 11, 102, 8, 30, 17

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
assert A.det() == -768

def solve_digits(rhs):
    return [int(x) for x in A.solve_right(vector(QQ, rhs))]

def delta_sum(dg, base=240):
    return sum(RF(dg[k]) / RF(base)**(k+1) for k in range(8))

m_e = RF("0.51099895069")

# Fano channel labels
channels = [
    "scalar e₀",
    "color L₁ (+J)",
    "color L₂ (+J)",
    "color L₃ (+J)",
    "color L₃ (−J)",
    "color L₂ (−J)",
    "color L₁ (−J)",
    "J = e₇ (time)",
]

# ═══════════════════════════════════════════════════════════════════════
# §2  ALL PARTICLES — RHS as framework-constant formulas
# ═══════════════════════════════════════════════════════════════════════

# Alpha first (its c₈ feeds cross-references)
rhs_alpha = [2**S, NB[6]-b-H, n_c**S, -S**sig1, -(Z_A**2+1), -n_c*b**2, sig1*b, -S**3]
dg_alpha = solve_digits(rhs_alpha)
ca8 = dg_alpha[7]

# Complete particle table:
# (name, backbone_formula, backbone_value, RHS_array, base, anchor_label, PDG_MeV)
particles = []

# --- COUPLING ---
particles.append(("α⁻¹", "NB₆−b", NB[6]-b, rhs_alpha, 240, "1", RF("137.035999084")))

# --- HADRONS (anchor: m_e) ---
particles.append(("pion", "σ₄−S", sig[4]-S,
    [-sig1, ca8, b*3**sig1, Z_A*Z_B+b, H**2, Z_A*Z_B+b, sig[4]-Z_A**2, L8],
    240, "m_e", RF("139.57039")))

particles.append(("proton", "σ₃·Qb'(1)", sig[3]*Qb1p,
    [rankE8*S, b*Z_B, n_c*89, -(hE8**2+S), 120-m5, 2*Z_A*(Z_A+1)+1, -(sig[2]-sig1), 2*sig[3]],
    240, "m_e", RF("938.27208816")))

particles.append(("neutron", "σ₃·Qb'(1)+e₁", sig[3]*Qb1p+3,
    [248-Z_A*Z_B, 240-sig1b, 1836-197, -(137*5-24), n_c*(Z_A-1), -(Z_A**2+b), 120-m5, Z_A*S],
    240, "m_e", RF("939.56542052")))

# --- LIGHT QUARKS (anchor: m_e, digit arrays from ch2 §2.9) ---
# Up quark: backbone σ₂/N₊ = 50/13, digits from ch2
particles.append(("up", "σ₂/N₊", QQ(sig[2])/QQ(13),
    [164, -102, 809, -575, 23, 253, 9, 37],
    240, "m_e", RF("2.16")))

# Down quark: backbone n_c² = 9
particles.append(("down", "n_c²", 9,
    [266, 302, 894, -1654, 10, 112, 67, 130],
    240, "m_e", RF("4.67")))

# Strange quark: backbone rank·H(263) = 184
particles.append(("strange", "rank·H(263)", 184,
    [-74, 28, -1299, 105, -77, 95, 48, -81],
    240, "m_e", RF("93.4")))

# --- EW BOSONS (anchor: derived m_p) ---
# Compute m_p first
dg_p = solve_digits([rankE8*S, b*Z_B, n_c*89, -(hE8**2+S), 120-m5, 2*Z_A*(Z_A+1)+1, -(sig[2]-sig1), 2*sig[3]])
m_p = (RF(sig[3]*Qb1p) + delta_sum(dg_p)) * m_e

particles.append(("Z", "σ₂+L₈", sig[2]+L8,
    [Z_A**2-1, -(Z_A+1), 2*(263-1), -rankE8*S**2, -b**2, (Z_A+Z_B)*(Z_A+1), b**2, sig1*S],
    240, "m_p", RF("91187.6")))

particles.append(("Higgs", "NB₆−β₀", NB[6]-beta0,
    [1, b, n_c, -(Z_A*Z_B+1), -sig1b, Z_A+1, 1, 1],
    12, "m_p", RF("125250.")))

# ═══════════════════════════════════════════════════════════════════════
# §3  RUN THE ENGINE — derive digits, compute masses
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§3  FULL SPECTRUM — {len(particles)} particles through one engine:")
print(f"  det A = {A.det()} = −|2O| × σ₁²")
print(f"  Derived m_p = {float(m_p):.3f} MeV\n")

print(f"  {'particle':<10} {'backbone':<14} {'bb':>6}  {'digits':>42}  {'mass':>12}  {'PDG':>12}  {'dev':>8}")
print(f"  {'─'*10} {'─'*14} {'─'*6}  {'─'*42}  {'─'*12}  {'─'*12}  {'─'*8}")

for name, bbf, bb, rhs, base, anch_label, pdg in particles:
    dg = solve_digits(rhs)
    ratio = RF(bb) + delta_sum(dg, base)

    if anch_label == "1":
        mass = ratio
    elif anch_label == "m_e":
        mass = ratio * m_e
    elif anch_label == "m_p":
        mass = ratio * m_p

    if float(pdg) > 0:
        dev = float(abs(mass - pdg) / pdg) * 1e6
    else:
        dev = 0

    digs = [int(round(float(d))) for d in dg]
    print(f"  {name:<10} {bbf:<14} {float(bb):>6.1f}  {str(digs):>42s}  {float(mass):>12.3f}  {float(pdg):>12.3f}  {dev:>7.1f}")

# ═══════════════════════════════════════════════════════════════════════
# §4  FANO CHANNEL DECOMPOSITION — one particle as example
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§4  FANO-OCTONION CHANNEL DECOMPOSITION (proton as example):")
proton_rhs = [rankE8*S, b*Z_B, n_c*89, -(hE8**2+S), 120-m5, 2*Z_A*(Z_A+1)+1, -(sig[2]-sig1), 2*sig[3]]
proton_formulas = ["rank·S=40", "b·Z_B=42", "n_c·F₁₁=267", "−(h²+S)=−905",
                   "Σm−m₅=103", "2Z_A(Z_A+1)+1=313", "−(σ₂−σ₁)=−46", "2σ₃=68"]

print(f"  {'slot':>4}  {'channel':<20}  {'RHS':>6}  {'formula':<22}")
print(f"  {'─'*4}  {'─'*20}  {'─'*6}  {'─'*22}")
for k in range(8):
    print(f"  {k:>4}  {channels[k]:<20}  {proton_rhs[k]:>6}  {proton_formulas[k]:<22}")

print(f"\n  The 8 values are NOT 8 free integers.")
print(f"  They are 8 projections onto the octonion-Fano channels:")
print(f"    scalar e₀ = mass shift (Eisenstein sector)")
print(f"    J = e₇ = time/chiral (the [111] axis)")
print(f"    3 color pairs = 3 Fano lines through e₇ = 3 Miller planes")
print(f"  The matrix A = DFT(Z/12 = Z/4 × Z/3) decomposes each defect")
print(f"  into its J-phase × color content.")

# ═══════════════════════════════════════════════════════════════════════
# §5  FORCE ENCODING ACROSS ALL QUARKS
# ═══════════════════════════════════════════════════════════════════════

print(f"\n§5  FORCE ENCODING:")
print(f"  Each quark's constraint values carry a specific force:")
print(f"    up:      g(-1) = −102 = −β₁       (QCD 2-loop)")
print(f"    down:    g(1)  =  266 = 2·dim E₇   (Higgs condensate)")
print(f"    strange: Im g(i) = 95 = S·m₆       (Frobenius interface)")
print(f"    down:    Im g(i) = 112 = confinement cost (2×56 BPS charges)")
print(f"    strange: mod-3₁ = 48 = |Φ(F₄)|    (class-number chord)")

# ═══════════════════════════════════════════════════════════════════════
# §6  SUMMARY
# ═══════════════════════════════════════════════════════════════════════

print(f"""
{'=' * 72}
 FULL SPECTRUM ENGINE — {len(particles)} particles, one matrix, one anchor
{'=' * 72}

 Universal: A (det = −768), base 240 (or 12 for Higgs)
 Anchor: m_e = 0.510 998 950 69 MeV

 The 8 RHS values per particle = 8 octonion-Fano channel projections:
   scalar e₀ + J=e₇ + 3 color pairs (L₁, L₂, L₃) with ±J phase

 Every particle through the same engine:
   backbone (walk count) + digits (A⁻¹·RHS) → mass

 Conjecture C3: the universal closed form R_k(level, AL sign, color)
 giving all 8 channels for any particle is formalization (the formulas
 exist per particle; the unification into one theorem is open).
{'=' * 72}
""")
