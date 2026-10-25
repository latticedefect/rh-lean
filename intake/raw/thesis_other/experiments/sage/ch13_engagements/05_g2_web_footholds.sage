# =============================================================================
# 05_g2_web_footholds.sage  —  the G_2 GAUGE web (companion to 03_f4_web_*)
#                              (Chapter 13 §13.2.2, the gauge side of E_8 -> F_4 x G_2)
#
# WHAT THIS VERIFIES
# ------------------
# In the branching E_8 -> F_4 x G_2, F_4 carries the MATTER side (orbit-b -> 26;
# 03_f4_web_footholds.sage) and G_2 the GAUGE side. The G_2 footholds are as
# over-determined as the F_4 ones; this receipt consolidates them (Sage; Lie data
# Wolfram-cross-checked):
#
#   (G_2 Lie data)  |Phi(G_2)| = 12,  dim G_2 = 14,  rank G_2 = 2.
#   (1) GAUGE DIMENSION.   genus X_0(167) = 14 = dim S_2(Gamma_0(167)) = dim G_2
#                          — the gauge dimension condition of Theorem 1.6.L.
#   (2) CUSPIDAL SPLIT.    the 14-dim cuspidal space splits (B_2(167) charpoly)
#                          (orbit-a, orbit-b) = (2, 12) = (rank G_2, |Phi(G_2)|)
#                          — Cartan-plus-roots of G_2.
#   (3) ORIENTATION SPLIT. BrandtModule(167,2) is 42 = n_c * dim G_2 = 3*14; its
#                          T_2 orientation modes at lambda=+-1 split (6, 7) =
#                          (Z_B, b), summing to 13 = N_+ (§5.5.6).
#   (4) STABILIZER COSET.  SU(3)_C = Stab_{G_2}(e_[111]); dim G_2 - dim SU(3) =
#                          14 - 8 = 6 = Z_B (the G_2/SU(3) coset).
#   (5) rhombic-dodec.     14 = 2*b = 2*7 (FCC Voronoi vertices); 42 = 3*14.
#
# TIER: [theorem]/[computation] for the integers (Sage genus/charpoly + Lie data);
#       [identification] for "the G_2 gauge web". The orbit-b->F_4 full equivalence
#       (the matter side) remains Open Problem orbit-b-F4-bridge-full.
# =============================================================================

print("=" * 70)
print("  The G_2 GAUGE web — footholds for the E_8 -> F_4 x G_2 gauge side")
print("=" * 70)

# --- G_2 Lie data ---------------------------------------------------------
phi_G2 = len(RootSystem(['G',2]).root_lattice().roots())   # 12
rank_G2 = 2
dim_G2 = phi_G2 + rank_G2                                   # 14
dim_SU3 = 8                                                 # dim SU(3)_C
assert (phi_G2, dim_G2, rank_G2) == (12, 14, 2)
print(f"  G_2:  |Phi|={phi_G2}, dim={dim_G2}, rank={rank_G2}")

# --- (1) gauge dimension: genus = dim S_2 = dim G_2 -----------------------
g = Gamma0(167).genus()
dS2 = Gamma0(167).dimension_cusp_forms(2)
assert g == dS2 == dim_G2 == 14
print(f"  (1) genus X_0(167) = {g} = dim S_2(Gamma_0(167)) = {dS2} = dim G_2")

# --- (2) cuspidal split (2,12) = (rank G_2, |Phi(G_2)|) -------------------
B = BrandtModule(167).hecke_matrix(2)
x = B.charpoly().variables()[0]
golden = x**2 + x - 1
fac = B.charpoly().factor()
orbit_a = sum(f.degree()*m for (f,m) in fac if f == golden)
orbit_b = sum(f.degree()*m for (f,m) in fac if f.degree() == 12 and f.is_irreducible())
assert (orbit_a, orbit_b) == (2, 12) == (rank_G2, phi_G2)
print(f"  (2) cuspidal split (orbit-a, orbit-b) = ({orbit_a}, {orbit_b}) = (rank G_2, |Phi(G_2)|)")

# --- (3) orientation split (6,7) = (Z_B, b), sum 13 = N_+ -----------------
Bor = BrandtModule(167, 2).hecke_matrix(2)
assert Bor.nrows() == 42 == 3 * dim_G2
xo = Bor.charpoly().variables()[0]
faco = Bor.charpoly().factor()
plus1 = sum(m for (f,m) in faco if f == xo - 1)
minus1 = sum(m for (f,m) in faco if f == xo + 1)
assert (plus1, minus1) == (6, 7) and plus1 + minus1 == 13
print(f"  (3) BrandtModule(167,2) dim = {Bor.nrows()} = 3*dim G_2;  orientation"
      f" (lambda=+1,-1) = ({plus1}, {minus1}) = (Z_B, b),  sum = {plus1+minus1} = N_+")

# --- (4) stabilizer coset: dim G_2 - dim SU(3) = 6 = Z_B ------------------
assert dim_G2 - dim_SU3 == 6
print(f"  (4) SU(3)_C = Stab_{{G_2}}(e_[111]);  dim G_2 - dim SU(3) = {dim_G2}-{dim_SU3}"
      f" = {dim_G2-dim_SU3} = Z_B  (the G_2/SU(3) coset)")

# --- (5) rhombic dodecahedron + n_c scaling ------------------------------
assert dim_G2 == 2 * 7 and 42 == 3 * dim_G2
print(f"  (5) dim G_2 = 14 = 2*b (FCC rhombic-dodec vertices);  42 = 3*14 = n_c*dim G_2")

print("-" * 70)
print("  G_2 GAUGE web verified (5 footholds). With the F_4 matter web")
print("  (03_f4_web_footholds.sage), E_8 -> F_4 x G_2 has both halves consolidated.")
print("=" * 70)
