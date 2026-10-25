#!/usr/bin/env sage
# 195_rge_flow_and_gauge_intersections.sage
# Direction A: does N_{B_k}/240 trace the RG flow?
# Direction B: Heegner intersections for individual SM gauge bosons.
# Both in one script.

from sage.all import *

p = 167; q = 2; H = 15
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
eigs = [float(e) for e in B.eigenvalues()]

# Bass-Hashimoto Chebyshev polynomials
Rx = PolynomialRing(QQ, 'x')
x = Rx.gen()
p_cheb = [Rx(1), x]
for k in range(2, 25):
    p_cheb.append(x * p_cheb[-1] - q * p_cheb[-2])

NB = {}
for k in range(25):
    NB[k] = int(round(sum(float(p_cheb[k](e)) for e in eigs)))

print("="*72)
print("195 — DIRECTION A: RGE FLOW + DIRECTION B: GAUGE INTERSECTIONS")
print("="*72)

# ═══════════════════════════════════════════════════════════════
# DIRECTION A: RGE FLOW
# ═══════════════════════════════════════════════════════════════
print("\nDIRECTION A: RGE FLOW")

# SM one-loop beta coefficients
b1 = QQ(-41) / 10  # U(1)_Y
b2 = QQ(19) / 6    # SU(2)_L
b3 = 7             # SU(3)_c

# At GUT (k=6): all three couplings unify.
# sin²θ_W(GUT) = 3/8.
# The RGE running: g_i⁻²(μ) = g_i⁻²(M_GUT) - b_i/(8π²) · ln(μ/M_GUT)
# The ratio g_Y²/g_2² runs as:
# g_Y²/g_2² = g_Y²(GUT)/g_2²(GUT) · exp[(b1-b2)/(8π²) · 2·ln(μ/M_GUT)]
# At GUT: g_Y²/g_2² = 3/5 (the SU(5) normalization).

# If k is an analog of log(μ), then N_{B_k}/240 at different k should
# trace the running of some coupling ratio.
# At k=6: ratio = 3/5 (GUT scale).
# At lower k: closer to the IR (electroweak).
# At higher k: closer to the UV (above GUT).

# The coupling ratios at each k:
# Define r(k) = N_{B_k} / 240 as the "running coupling" at depth k.
# The SM running of sin²θ from GUT to EW:
# sin²θ(M_Z) ≈ 0.231, sin²θ(GUT) = 3/8 = 0.375

print(f"\n  Walk-count 'coupling' r(k) = N_{{B_k}}/240:")
print(f"  If r(k) traces RGE, lower k = IR (EW scale), k=6 = UV (GUT scale).")
print(f"\n  {'k':>3} | {'N_{{B_k}}':>8} | {'r(k)':>10} | {'sin²θ = r/(1+r)':>16}")
print(f"  " + "-"*50)

for k in range(2, 10):
    nbk = NB[k]
    r = float(QQ(nbk) / 240)
    if r > 0 and r < 10:
        sin2 = r / (1 + r)
        print(f"  {k:>3} | {nbk:>8} | {r:>10.6f} | {sin2:>16.6f}")
    else:
        print(f"  {k:>3} | {nbk:>8} | {r:>10.6f} | {'(out of range)':>16}")

# The key test: does r/(1+r) at some k give 0.231?
print(f"\n  Looking for sin²θ_W(M_Z) ≈ 0.231:")
for k in range(2, 10):
    r = float(QQ(NB[k]) / 240)
    if r > 0:
        sin2 = r / (1 + r)
        if abs(sin2 - 0.231) < 0.02:
            print(f"  k={k}: sin²θ = {sin2:.6f} (close to 0.231!)")

# Alternative: sin²θ_W(M_Z) = 34/147 comes from different walk counts
# σ₃ = 34 (depth 3) and n_c·b² = 147 (structural, not a walk count)
# Not from the same r(k)/(1+r(k)) formula.
sin2_fw = float(QQ(34)/147)
print(f"\n  Framework sin²θ_W = σ₃/(n_c·b²) = 34/147 = {sin2_fw:.6f}")
print(f"  This uses σ₃ = 34 (walk trace, NOT non-backtracking) and")
print(f"  n_c·b² = 147 (structural product, NOT a walk count).")
print(f"  Different objects from N_{{B_k}}/240.")

# ═══════════════════════════════════════════════════════════════
# DIRECTION B: GAUGE BOSON HEEGNER INTERSECTIONS
# ═══════════════════════════════════════════════════════════════
print(f"\n{'='*72}")
print("DIRECTION B: GAUGE BOSON HEEGNER INTERSECTIONS")
print(f"{'='*72}")

# E₈ → SU(3) × E₆: 240 = 6 + 72 + 162
# The walk counts decompose by eigenvalue sector:
# photon (λ=3): contributes 3^k to σ_k
# orbit-a (λ={1/φ,-φ}): contributes (1/φ)^k + (-φ)^k = (-1)^k L_k (Lucas)
# orbit-b (12 wild eigenvalues): contributes the rest

phi = (1 + float(sqrt(5))) / 2
photon_k = {}
orbita_k = {}
orbitb_k = {}
for k in range(11):
    photon_k[k] = 3.0**k
    orbita_k[k] = (1/phi)**k + (-phi)**k
    orbitb_k[k] = sum(e**k for e in eigs) - photon_k[k] - orbita_k[k]

print(f"\n  Three-sector decomposition of walk counts:")
print(f"  {'k':>3} | {'photon 3^k':>12} | {'orbit-a':>12} | {'orbit-b':>12} | {'total σ_k':>12}")
print(f"  " + "-"*60)
for k in range(8):
    print(f"  {k:>3} | {photon_k[k]:>12.1f} | {orbita_k[k]:>12.4f} | {orbitb_k[k]:>12.4f} | {photon_k[k]+orbita_k[k]+orbitb_k[k]:>12.1f}")

# The gauge-matter intersection for each sector:
# Photon coupling: the photon's walk count / 240
# Cuspidal coupling: orbit-b's walk count / 240
print(f"\n  Sector walk counts / 240 at k=6:")
print(f"    Photon: 3^6/240 = {3**6}/240 = {float(QQ(3**6)/240):.6f} = {QQ(3**6)/240}")
print(f"    Orbit-a: {orbita_k[6]:.4f}/240 = {orbita_k[6]/240:.6f}")
print(f"    Orbit-b: {orbitb_k[6]:.4f}/240 = {orbitb_k[6]/240:.6f}")
print(f"    Total σ₆/240 = {(photon_k[6]+orbita_k[6]+orbitb_k[6])/240:.6f}")

# The non-backtracking count N_{B_6} = 144 decomposes across sectors too.
# p_6(λ) for each eigenvalue:
p6 = p_cheb[6]
p6_photon = float(p6(3))
p6_orbita = float(p6(1/phi)) + float(p6(-phi))
p6_orbitb = sum(float(p6(e)) for e in eigs) - p6_photon - p6_orbita

print(f"\n  Non-backtracking p_6(λ) decomposition:")
print(f"    Photon p_6(3): {p6_photon:.1f}")
print(f"    Orbit-a p_6: {p6_orbita:.4f}")
print(f"    Orbit-b p_6: {p6_orbitb:.4f}")
print(f"    Total N_{{B_6}}: {p6_photon + p6_orbita + p6_orbitb:.1f}")

# The photon's contribution to N_{B_6}:
print(f"\n  PHOTON'S contribution to N_{{B_6}}:")
print(f"    p_6(3) = {p6_photon:.0f}")
print(f"    p_6(3) = 3^6 - 10·3^4 + 24·3^2 - 8 = {3**6 - 10*3**4 + 24*3**2 - 8}")
print(f"    = 729 - 810 + 216 - 8 = {729-810+216-8}")
print(f"    = 127")

# The orbit-a contribution:
p6_orbita_exact = float(p6(1/phi)) + float(p6(-phi))
print(f"\n  ORBIT-A contribution to N_{{B_6}}:")
print(f"    p_6(1/φ) + p_6(-φ) = {p6_orbita:.4f}")

# The orbit-b contribution:
print(f"\n  ORBIT-B contribution to N_{{B_6}}:")
print(f"    Σ p_6(λ_b) = {p6_orbitb:.4f}")
print(f"    = N_{{B_6}} - photon - orbit-a = 144 - {p6_photon:.0f} - {p6_orbita:.4f}")
print(f"    = {144 - p6_photon - p6_orbita:.4f}")

# The sector decomposition of 144:
print(f"\n  SECTOR DECOMPOSITION OF 144:")
print(f"    Photon:  {p6_photon:>8.1f}")
print(f"    Orbit-a: {p6_orbita:>8.4f}")
print(f"    Orbit-b: {p6_orbitb:>8.4f}")
print(f"    Total:   {p6_photon+p6_orbita+p6_orbitb:>8.1f}")
print(f"")
print(f"    Photon / 240 = {p6_photon/240:.6f}")
print(f"    Matter (a+b) / 240 = {(p6_orbita+p6_orbitb)/240:.6f}")
print(f"    Photon/Total = {p6_photon/144:.6f}")
print(f"    Matter/Total = {(p6_orbita+p6_orbitb)/144:.6f}")

# The SU(3) decomposition
# Color-neutral roots = 72 = E₆ roots. Under E₆ → SM:
# 72 → 8(gluons) + 2(W Cartan+Z) + 1(photon Cartan) + 61(heavy GUT bosons)
# Actually 72 = dim(E₆) - rank(E₆) + rank(E₆) roots...
# E₆ has 72 roots and rank 6. So 72 roots, not 78 generators.
# Under SU(3)×E₆: the 72 E₆ roots are ALL color-neutral.
# These include the electroweak bosons and the GUT bosons.

print(f"\n  THE E₈ ROOT COUPLING DICTIONARY:")
print(f"  Total roots: 240 = |Φ(E₈)|")
print(f"  Color-neutral (E₆): 72 = Z_A·Z_B = α_s⁻²")
print(f"  Color-charged (SU(3)+mixed): 168 = 240-72")
print(f"  SU(3) roots: 6 = Z_B")
print(f"  N_{{B_6}} = 144 = 240·(3/5) — the cavity walks")
print(f"  Photon in cavity: p_6(3) = 127")
print(f"  Cuspidal in cavity: 144-127 = 17 = H(197) = electron class number!")

electron_cn = 144 - 127
print(f"\n  *** The cuspidal contribution to N_{{B_6}} is {electron_cn} = H(197) ***")
print(f"  *** The electron class number appears as the matter sector's ***")
print(f"  *** share of the α cavity. ***")
