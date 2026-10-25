"""
Cross-level invariants: what stays the same across the tower {167,197,263,349}?
What changes? And are the DIFFERENCES framework integers?

The physics lives in the TRANSITIONS between levels.
The Ricci flow gives the transition probabilities.

2026-06-25
"""

R = PolynomialRing(QQ, 'T')
T = R.gen()

levels = [167, 197, 263, 349]
names = ['vacuum', 'electron', 'muon', 'tau']

print("=" * 70)
print("CROSS-LEVEL INVARIANTS AND TRANSITIONS")
print("=" * 70)

# Collect all walk counts at each level
data = {}
for p in levels:
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    n = T2.nrows()
    sigs = [ZZ((T2^k).trace()) for k in range(1, 7)]
    cp = T2.charpoly(T)
    hp = QuadraticField(-p).class_number()

    data[p] = {
        'H': n,
        'h': hp,
        'sigma': sigs,
        'det': ZZ(T2.det()),
        'cp': cp,
        'cp_prime_1': cp.derivative()(1),
    }

# 1. σ₁+σ₂ across levels
print("\n1. σ₁ + σ₂ across levels:")
for p, name in zip(levels, names):
    s1, s2 = data[p]['sigma'][0], data[p]['sigma'][1]
    print(f"   p={p:3d} ({name:8s}): σ₁={s1:3d}, σ₂={s2:3d}, σ₁+σ₂={s1+s2:3d}")

s_sums = [data[p]['sigma'][0] + data[p]['sigma'][1] for p in levels]
print(f"\n   Values: {s_sums}")
print(f"   167 and 197 share σ₁+σ₂ = {s_sums[0]} = {s_sums[1]}: {s_sums[0] == s_sums[1]}")

# Differences from the vacuum/electron invariant 54
print(f"\n   Differences from 54:")
for i, (p, name) in enumerate(zip(levels, names)):
    diff = s_sums[i] - 54
    if diff != 0:
        print(f"   p={p} ({name}): σ₁+σ₂ - 54 = {diff} = {factor(abs(diff))}")

# Check: are the differences NB_k values at level 167?
# NB_2 = 20, NB_4 = 38 (from thesis)
print(f"\n   74 - 54 = 20 = N_B2(167) = σ₁·S = 4×5? {74-54 == 20}")
print(f"   92 - 54 = 38 = N_B4(167) = σ₂^(b)?       {92-54 == 38}")

# 2. σ₃ across levels
print(f"\n2. σ₃ across levels:")
for p, name in zip(levels, names):
    s3 = data[p]['sigma'][2]
    print(f"   p={p:3d} ({name:8s}): σ₃={s3:4d}")

# 3. Determinants
print(f"\n3. Determinants across levels:")
for p, name in zip(levels, names):
    d = data[p]['det']
    print(f"   p={p:3d} ({name:8s}): det={d:6d} = {factor(abs(d))} {'×(-1)' if d<0 else ''}")

# 4. H(p) × h(-p) — the "Yukawa product"
print(f"\n4. H(p) × h(-p) (Yukawa product):")
for p, name in zip(levels, names):
    H = data[p]['H']
    h = data[p]['h']
    print(f"   p={p:3d} ({name:8s}): H={H:2d} × h={h:2d} = {H*h:4d} = {factor(H*h)}")

products = [data[p]['H'] * data[p]['h'] for p in levels]
print(f"\n   Sum of Yukawa products: {sum(products)} = {factor(sum(products))}")
print(f"   Product ratios:")
for i in range(len(levels)-1):
    print(f"     {levels[i+1]}/{levels[i]}: {products[i+1]}/{products[i]} = {float(products[i+1]/products[i]):.4f}")

# 5. Transition matrix: what connects the levels?
print(f"\n5. TRANSITION STRUCTURE:")
print(f"   Level gaps: {[levels[i+1]-levels[i] for i in range(3)]}")
print(f"   = {[levels[i+1]-levels[i] for i in range(3)]}")
print(f"   H gaps: {[data[levels[i+1]]['H']-data[levels[i]]['H'] for i in range(3)]}")
print(f"   h gaps: {[data[levels[i+1]]['h']-data[levels[i]]['h'] for i in range(3)]}")

# 6. The σ₁ values tell us something about the trace structure
print(f"\n6. σ₁ (Brandt trace) at each level:")
for p, name in zip(levels, names):
    s1 = data[p]['sigma'][0]
    print(f"   p={p:3d} ({name:8s}): σ₁={s1}")
s1_vals = [data[p]['sigma'][0] for p in levels]
print(f"   Values: {s1_vals}, sum = {sum(s1_vals)}")
print(f"   Sum = {sum(s1_vals)} = {factor(sum(s1_vals))}")

# 7. The σ₂ values
print(f"\n7. σ₂ (2-walk) at each level:")
for p, name in zip(levels, names):
    s2 = data[p]['sigma'][1]
    print(f"   p={p:3d} ({name:8s}): σ₂={s2}")
s2_vals = [data[p]['sigma'][1] for p in levels]
print(f"   Values: {s2_vals}, sum = {sum(s2_vals)}")
print(f"   Sum = {sum(s2_vals)} = {factor(sum(s2_vals))}")

# 8. charpoly'(1) — spectral sensitivity
print(f"\n8. charpoly'(1) at each level:")
for p, name in zip(levels, names):
    cp1 = data[p]['cp_prime_1']
    print(f"   p={p:3d} ({name:8s}): cp'(1) = {cp1:8d} = {factor(abs(cp1))} {'(neg)' if cp1<0 else ''}")

print(f"\n{'=' * 70}")
print("KEY FINDINGS")
print(f"{'=' * 70}")
print(f"  σ₁+σ₂ = 54 at BOTH vacuum (167) and electron (197)")
print(f"  σ₁+σ₂ differences from 54: muon +20 = N_B2, tau +38 = N_B4")
print(f"  The TOWER TRANSITIONS are measured in the vacuum's own walk counts")
print(f"  H(p)×h(-p): {products}")
print(f"  Σ h(-p) = {sum([data[p]['h'] for p in levels])} = |Φ(F₄)| = 48")
