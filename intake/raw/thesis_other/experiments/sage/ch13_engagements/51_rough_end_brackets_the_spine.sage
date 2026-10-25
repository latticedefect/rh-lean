# 51  the rough end (Δ) BRACKETS the smooth ζ-spine (E₁₂) — the lattice-theta positivity, rigorous.
# Existing route (notes/reiman.md): "can the two rough ends bracket the smooth ζ-spine?" Concrete form:
# the Leech theta Θ_Λ = E₁₂ − (65520/691)Δ is a LATTICE theta ⇒ its coefficients are VECTOR COUNTS ≥ 0.
# So E₁₂'s coefficients (the ζ-spine, σ₁₁) are BRACKETED BELOW by (65520/691)·τ (the rough/matter end Δ):
#     (65520/691)(σ₁₁(n) − τ(n)) = #{Leech vectors of norm 2n} ≥ 0  ⇒  σ₁₁(n) ≥ τ(n), and 691 | (σ₁₁(n)−τ(n)).
# This is a genuine POSITIVITY relating the smooth ζ-spine and the rough matter end. Test it, then ask the
# honest zero-level question: does coefficient-bracketing constrain ζ's ZEROS, or only its coefficients?
from sage.all import EisensteinForms, CuspForms, ModularForms, QQ, sigma, prime_range, Integer
PR=40
M=ModularForms(1,12); E12=M.eisenstein_subspace().0.qexp(PR); E12=E12/E12[0]; Delta=CuspForms(1,12).0.qexp(PR)
c=QQ(65520)/QQ(691); Theta=E12-c*Delta
print("="*82); print(" 51  the rough end Δ brackets the smooth ζ-spine E₁₂ — lattice positivity (rigorous)"); print("="*82)
print("\n (1) Θ_Λ = E₁₂ − (65520/691)Δ is the LEECH theta ⇒ coefficients = vector counts ≥ 0:")
allnn = all(Theta[n]>=0 for n in range(1,PR)) and all(Theta[n] in ZZ for n in range(PR))
print(f"     all coefficients ≥ 0 and integral for n<{PR}? {allnn}")
print(f"     coeffs (norm-2n vector counts): {[int(Theta[n]) for n in range(2,10)]}")
print("\n (2) the bracket: (65520/691)(σ₁₁(n) − τ(n)) = #Leech vectors ≥ 0  ⇒  σ₁₁(n) ≥ τ(n), 691 | (σ₁₁−τ):")
print("   n    σ₁₁(n) (ζ-spine)     τ(n) (matter Δ)    σ₁₁−τ ≥0?   691|(σ₁₁−τ)?   (65520/691)(σ₁₁−τ)=count")
print("   "+"-"*90)
tau=Delta
for n in range(2,9):
    s=int(sigma(n,11)); t=int(tau[n]); diff=s-t; cnt=int(c*diff)
    print(f"   {n}   {s:>16}   {t:>14}      {diff>=0!s:>5}        {diff%691==0!s:>5}        {cnt}")
print("\n (3) the honest zero-level question:")
print("   * The bracket σ₁₁(n) ≥ τ(n) (with 691 | σ₁₁−τ) is a genuine POSITIVITY — the rough end Δ bounds the")
print("     smooth ζ-spine E₁₂ from below, at the level of FOURIER COEFFICIENTS (vector counts). REAL constraint. ✓")
print("   * BUT it is a coefficient/value bound, not a statement about ζ's L-function ZEROS. ζ(s)'s zeros come from")
print("     the σ₁₁ Dirichlet series' analytic continuation; the coefficient bracket constrains the a_n, not the")
print("     location of the zeros. (Θ_Λ is also not a Hecke eigenform — no Euler product to carry the bracket to zeros.)")
print("   * So 'the rough end brackets the spine' is TRUE at the coefficient level (lattice positivity) and is the")
print("     deepest such bracket — but the COMPRESSION fixed point (receipt 49: d2, ζ²) is where the zero-level lives,")
print("     and the bracket does not by itself transfer to that zero-level. The gap is exactly value→zero = RH.")
print("="*82)
print(" SYNTHESIS of the route (notes/reiman.md option 2 + this session's compression breakthrough):")
print("   matter ends d4(167)+d24(Δ) on the line (Deligne) → bracket the ζ-spine at the COEFFICIENT level (lattice")
print("   positivity, this receipt) → the compression drives the off-line factor onto Re=½ at the d2 fixed point")
print("   (receipt 49, photon=ζ²). Three genuine constraints converging on ζ — coefficient bracket + on-line ends +")
print("   compression fixed point — but the final value→zero (local→global/adelic) step is unclosed. That step IS RH.")
print("="*82)
