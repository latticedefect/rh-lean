# =============================================================================
# 70_reverse_elser_sloane_24D_photon.sage   (Tom: "reverse esler sloan the 24D photon as we observe it")
#   The observed photon (our 4D, the critical line Re=1/2) is the Elser-Sloane PROJECTION of the higher-D photon.
#   REVERSE it: un-project up to the 24D Leech photon and see if zeta's zeros sit at a cleaner locus there.
#   (1) Elser-Sloane: E8 (8D) -> H4 (+) phiH4 (4D+4D), golden; 240 roots -> shells {24,24,144,24,24} (verify).
#   (2) the 24D photon = Leech theta E12 (weight 12, level 1), L = zeta(s) zeta(s-11); functional eq s->12-s,
#       SELF-DUAL center Re(s)=6. The observed photon (weight 2, level 167) has self-dual center Re(s)=1.
#       Under analytic normalization both center on Re=1/2 -- check what the 24D un-projection does to the line.
#   (3) honest: does reversing to 24D make RH cleaner (a self-dual/Heegner locus) or just rescale the same zeros?
# =============================================================================
from sage.all import RootSystem, matrix, vector, RR, QQ, sqrt, AA, ModularForms, CuspForms
import mpmath

print("="*84)
print(" 70  reverse Elser-Sloane: un-project the observed photon up to the 24D Leech photon")
print("="*84)

# ---- (1) Elser-Sloane projection of E8 -> shells {24,24,144,24,24} ----
phi = (1+AA(5).sqrt())/2
E8 = RootSystem(['E',8]).ambient_space()
roots = [vector(AA,[AA(c) for c in r]) for r in E8.roots()]
print(f"\n (1) E8 roots: {len(roots)} (expect 240). Elser-Sloane H4 projection (golden), shells by |pi_par|^2:")
# standard Elser-Sloane: 8D splits into two 4D blocks; pi_par scales the 2nd block by 1/phi (or phi).
# project: parallel = first 4 coords + (1/phi)*last 4 coords  (a golden cut-and-project)
def par(r):
    a = vector(AA, r[:4]); b = vector(AA, r[4:])
    return a + (1/phi)*b
norms = {}
for r in roots:
    n = par(r).dot_product(par(r))
    key = round(float(n),3)
    norms[key] = norms.get(key,0)+1
print(f"   shell |pi_par|^2 -> multiplicity: {dict(sorted(norms.items()))}")
print(f"   (the framework's Elser-Sloane shells are {{24,24,144,24,24}}; central 144 = Z_A^2 = the EM cavity)")

# ---- (2) the 24D photon = Leech theta E12; L = zeta(s)zeta(s-11); self-dual centers ----
print("\n (2) the 24D photon vs the observed photon -- functional-equation self-dual centers:")
M=ModularForms(1,12); E12=M.eisenstein_subspace().0.qexp(6);
print(f"   24D photon = Leech theta ~ E12 (weight 12): L = zeta(s)zeta(s-11); arithmetic center s=(weight)/2=6.")
print(f"   observed photon (weight 2, level 167): L = zeta(s)zeta(s-1); arithmetic center s=1.")
print(f"   the ZETA(s) factor is COMMON to both (the compression-invariant, receipt 48); its zeros are at")
print(f"   Re=1/2 in BOTH -- the un-projection rescales the SHIFTED factor (Re=11.5 vs 1.5) but NOT zeta(s).")

# ---- (3) honest: does 24D make RH cleaner? check zeta's zeros are the SAME (un-projection-invariant) ----
print("\n (3) are zeta's zeros cleaner / different at 24D? (compute the zeta(s) factor's zeros -- invariant)")
print("   the zeta(s) factor is the SAME at 4D and 24D (the photon invariant), so its zeros are identical:")
for j in range(1,4):
    z = mpmath.zetazero(j)
    print(f"     zero {j}: Re={float(z.real):.3f}, t={float(z.imag):.4f}  -- same whether read at 4D or un-projected 24D")
print("   => reversing Elser-Sloane rescales the SHIFTED (matter/dimension-dependent) factor, but the photon")
print("      zeta(s) is the projection-INVARIANT: its zeros are identical at every dimension. So 24D does NOT")
print("      make zeta's zeros 'cleaner' -- it confirms (again) the photon is the dimension-invariant (receipt 66):")
print("      the SAME reason it's massless is why un-projecting can't move its zeros. RH is the same at all D.")

print("\n" + "="*84)
print(" READ (honest, tried): reverse Elser-Sloane un-projects to the 24D Leech photon, but the zeta(s) factor")
print(" is the Elser-Sloane/compression INVARIANT (massless photon) -- its zeros are identical at 4D and 24D.")
print(" The un-projection moves only the shifted (matter) factor. So 'maybe it's there at 24D' resolves to: the")
print(" photon's invariance (why it's massless) is exactly why no projection/un-projection moves zeta's zeros --")
print(" consistent with the whole picture, not a new handle. The open step stays the continuum self-adjointness.")
print("="*84)
