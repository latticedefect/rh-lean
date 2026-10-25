"""
13_e8_moments_framework_ids.sage
Identify the E8 root-pair moments as framework constants.
Check factorizations. 2026-06-29.
"""

moments = {2: 120, 4: 144, 6: 240, 8: 624, 10: 2160}

n_c = 3; sigma_1 = 4; S = 5; Z_B = 6; b = 7; rank_E8 = 8; Z_A = 12
beta_0 = 11; N_plus = 13; H_167 = 15

print("E8 root-pair moments and framework identifications")
print(f"  {'k':>3s}  {'M_k':>6s}  {'factorization':>20s}  {'framework'}")
print(f"  {'-'*60}")

for k, m in sorted(moments.items()):
    f = factor(m)
    # Check framework products
    ids = []
    if m == S * Z_A * 2: ids.append(f"S·Z_A·2 = {S}·{Z_A}·2")
    if m == Z_A**2: ids.append(f"Z_A² = {Z_A}²")
    if m == 240: ids.append(f"|Φ(E₈)| = 240")
    if m == sigma_1 * 156: ids.append(f"σ₁·#E₁₉₇(F₁₆₇) = 4·156")
    if m == Z_A * S * 2 * n_c * b: ids.append(f"Z_A·S·2·n_c·b")
    if m % Z_A == 0: ids.append(f"{m//Z_A}·Z_A")
    if m % 144 == 0: ids.append(f"{m//144}·144")
    if m % 240 == 0: ids.append(f"{m//240}·240")
    if m % 48 == 0: ids.append(f"{m//48}·|Φ(F₄)|")

    id_str = "; ".join(ids[:3]) if ids else "—"
    print(f"  {k:3d}  {m:6d}  {str(f):>20s}  {id_str}")

# Ratios between consecutive moments
print(f"\nRatios M_{{k+2}}/M_k:")
ks = sorted(moments.keys())
for i in range(len(ks)-1):
    k1, k2 = ks[i], ks[i+1]
    ratio = QQ(moments[k2]) / QQ(moments[k1])
    print(f"  M_{k2}/M_{k1} = {moments[k2]}/{moments[k1]} = {ratio} = {float(ratio):.4f}")

# The resolvent Tr[B(βI-B)^{-1}] = Σ σ_k/β^k uses trace powers σ_k = Tr(B^k)
# The E8 moments M_k = Σ_β (α·β)^k are DIFFERENT from σ_k = Tr(B^k)
# σ_k lives on the 15-vertex Brandt graph; M_k lives on the 240-root E8 lattice
# They're connected by the 15×16 partition: M_k involves ALL 240 roots,
# σ_k involves the 15 block-coarsened eigenvalues

M_bm = BrandtModule(167)
B = M_bm.hecke_matrix(2)
print(f"\nBrandt walk counts σ_k = Tr(B₂(167)^k):")
for k in [2, 4, 6, 8, 10]:
    Bk = B**k if k > 1 else B
    if k == 1: Bk = B
    sigma_k = int(sum(Bk[i,i] for i in range(15)))
    print(f"  σ_{k} = {sigma_k}")
    # Ratio to E8 moment
    if moments.get(k):
        print(f"  M_{k}/σ_{k} = {moments[k]}/{sigma_k} = {QQ(moments[k])/QQ(sigma_k)}")

print(f"\nDone.")
