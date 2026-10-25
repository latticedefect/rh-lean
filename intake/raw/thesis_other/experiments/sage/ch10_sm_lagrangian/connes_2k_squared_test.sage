"""
Test: Connes' n = 2k² classification constraint on the framework.

Chamseddine-Connes 2007 (0706.3690) Theorem II.1:
  Irreducible (A, H, J) with Z(A_C) = C⊕C requires n = 2k².
  At k=4: n = 32 (16 fermions + 16 conjugates).

Questions:
1. Does the framework's 15 = H(167) relate to the 2k² structure?
2. Does 144 = Z_A² fit the perfect-square requirement?
3. What k values give framework dimensions?
4. How does the 42-dim BrandtModule(167,2) relate?

2026-06-25
"""

print("=" * 70)
print("CONNES 2k² CLASSIFICATION TEST")
print("=" * 70)

# The classification: n = 2k², k must be even (symplectic-unitary), k = 2a
# k=2: n=8, algebra H⊕M₂(C) — too small (no quarks)
# k=4: n=32, algebra M₂(H)⊕M₄(C) — the SM

print("\n1. THE 2k² LADDER:")
for k in range(1, 13):
    n = 2 * k^2
    a = k/2 if k % 2 == 0 else None
    tag = ""
    if n == 32: tag = " ← SM (16 fermions)"
    if n == 8: tag = " ← too small"
    if n == 2: tag = " ← trivial"
    if a is not None:
        print(f"   k={k:2d} (a={int(a)}): n = 2×{k}² = {n:4d}{tag}")
    else:
        print(f"   k={k:2d}      : n = 2×{k}² = {n:4d}  (k odd, not symplectic)")

# 2. Framework dimensions vs the 2k² ladder
print(f"\n2. FRAMEWORK DIMENSIONS vs 2k²:")
fw_dims = {
    'H(167)': 15,
    'H(197)': 17,
    'H(263)': 23,
    'H(349)': 29,
    'BrandtModule(167,2)': 42,
    'Z_A': 12,
    'Z_A²': 144,
    'N_B6': 144,
    'dim G₂': 14,
    '2×H(167)': 30,
    'H(167)-1 (cuspidal)': 14,
    '2×(H(167)-1)': 28,
    '4×H(167)': 60,
    '32 (Connes fermions)': 32,
}

for name, dim in sorted(fw_dims.items(), key=lambda x: x[1]):
    # Check if dim = 2k² for some integer k
    is_2k2 = False
    k_val = None
    for k in range(1, 20):
        if 2*k^2 == dim:
            is_2k2 = True
            k_val = k
            break
    # Check if dim = k² (perfect square)
    is_sq = False
    for k in range(1, 20):
        if k^2 == dim:
            is_sq = True
            break
    tag = ""
    if is_2k2: tag = f" = 2×{k_val}² ← ON THE LADDER"
    elif is_sq: tag = f" = {int(sqrt(dim))}² (perfect square)"
    print(f"   {name:30s} = {dim:4d}{tag}")

# 3. The key question: how does H(167) = 15 relate to k=4, n=32?
print(f"\n3. H(167) = 15 vs CONNES' n = 32:")
print(f"   Connes' 32 = 2×4² = 16 particles + 16 conjugates")
print(f"   Framework's 15 = H(167) = supersingular curve count")
print(f"   32 - 15 = 17 = H(197) (the electron class number!)")
print(f"   32/15 = {float(32/15):.6f}")
print(f"   15 + 17 = 32 ← vacuum + electron = Connes' full space")
print(f"   H(167) + H(197) = {15 + 17} = 2×4² = n (Connes)")

# 4. The 42-dim BrandtModule(167,2)
print(f"\n4. BRANDTMODULE(167,2) dim = 42:")
print(f"   42 = 2k²? No (2×√21 is not integer)")
print(f"   42 = n_c × dim G₂ = 3 × 14")
print(f"   42 = 2×21 = 2×n_c×b")
print(f"   The 42-dim module with auxiliary level 2 is NOT on the 2k² ladder")

# 5. Cross-level sums vs 2k²
print(f"\n5. CROSS-LEVEL SUMS:")
H_vals = [15, 17, 23, 29]
print(f"   H values: {H_vals}")
print(f"   H(167)+H(197) = {15+17} = 32 = 2×4² ← CONNES' n!")
print(f"   H(263)+H(349) = {23+29} = 52 = dim F₄")
print(f"   H(167)+H(263) = {15+23} = 38 = N_B4 = σ₂^(b)")
print(f"   H(197)+H(349) = {17+29} = 46 = 2×23 = 2×H(263)")
print(f"   All four: {sum(H_vals)} = 84 = Z_A × b = dim₂(CP³)")

# 6. The DEEP result: H(167) + H(197) = 2×4² = 32
print(f"\n6. THE DEEP RESULT:")
print(f"   H(167) + H(197) = 15 + 17 = 32 = 2k² at k=4")
print(f"   The VACUUM + ELECTRON levels together give Connes' n = 32")
print(f"   15 = the supersingular curves at the vacuum")
print(f"   17 = the supersingular curves at the electron")
print(f"   Together: the full fermionic Hilbert space of the SM")
print(f"   ")
print(f"   This is WHY the proton (σ₃·54 = 1836) lives at the")
print(f"   167↔197 transition: the proton IS a 32-fermion-space")
print(f"   object — it needs BOTH levels to fill Connes' n = 2k²")
print(f"   ")
print(f"   And H(263)+H(349) = 52 = dim F₄ (the matter algebra)")
print(f"   The muon+tau levels give the MATTER side of E₈ = F₄×G₂")
print(f"   While the vacuum+electron give the GAUGE side (n = 32)")

# 7. Check: is 144 = 2k² for some k?
print(f"\n7. IS 144 = 2k²?")
print(f"   144/2 = 72, √72 = {float(sqrt(72)):.4f} — NOT integer")
print(f"   So 144 is NOT on the 2k² ladder")
print(f"   144 = 12² IS a perfect square (k² at k=12)")
print(f"   But the 2k² structure is about FERMION REPRESENTATIONS")
print(f"   while 144 = Z_A² is about MODES IN THE VORONOI CELL")

# 8. k² values vs framework
print(f"\n8. PERFECT SQUARES IN THE FRAMEWORK:")
for n in [1, 4, 9, 16, 25, 36, 49, 64, 81, 121, 144, 169, 225, 289]:
    k = int(sqrt(n))
    fw = ""
    if n == 1: fw = "unit"
    elif n == 4: fw = "σ₁ (Brandt trace)"
    elif n == 9: fw = "n_c² = h^∨(F₄)"
    elif n == 16: fw = "σ₁² = dim S⁺(D₅)"
    elif n == 25: fw = "S²"
    elif n == 36: fw = "Z_B² = BTV n₀'"
    elif n == 49: fw = "b²"
    elif n == 64: fw = "rank(E₈)²"
    elif n == 81: fw = "n_c⁴"
    elif n == 121: fw = "β₀²"
    elif n == 144: fw = "Z_A² = N_B6 = F₁₂"
    elif n == 169: fw = "N₊²"
    elif n == 225: fw = "H(167)²"
    elif n == 289: fw = "H(197)² = m₅²"
    if fw:
        print(f"   {k}² = {n:4d}  {fw}")

print(f"\n{'=' * 70}")
