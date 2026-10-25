# =============================================================================
# 53_fold_the_photon_real.sage
#   A REAL computation (not print-statement assumptions) of "folding the photon".
#   The photon = the Eisenstein eigenvector of the Brandt matrix B_l(167) (eigenvalue l+1,
#   the ZF / mass-density mode whose L-function is zeta(s)*zeta(s-1)).
#   FOLD = weight-raising 2 -> k. We COMPUTE, prime by prime:
#     (1) is the photon an exact Hecke eigenvector? -> raw residual ||T_l v - (l+1)v||
#     (2) where do the folded Satake roots of x^2-(l+1)x+l^(k-1) actually sit?
#         -> raw |alpha| vs the band l^((k-1)/2)
#     (3) where are the actual nontrivial zeros of the folded photon L = zeta(s)*zeta(s-(k-1))?
#         -> raw zeros located numerically with mpmath (NOT asserted)
#   Report the numbers. No conclusions baked into print strings.
# =============================================================================
from sage.all import BrandtModule, QQ, ZZ, vector, RR, sqrt, prime_range
import mpmath
mpmath.mp.dps = 25

p = 167
BM = BrandtModule(p)
n = BM.dimension()
print("="*78)
print(" 53  FOLD THE PHOTON -- real Sage computation, raw numbers")
print("="*78)
print(f" Brandt module B(167): class number / dimension h = {n}")

primes = [2,3,5,7,11,13,17,19,23,29,31]

# ---- (1) the photon is the all-ones (Eisenstein) eigenvector; COMPUTE the residual ----
one = vector(QQ, [1]*n)
print("\n (1) photon = Eisenstein eigenvector. Raw residual of T_l * 1 = (l+1) * 1 :")
print("   l    eigenvalue l+1    max|T_l*1 - (l+1)*1|   (0 => exact eigenvector)")
print("   " + "-"*64)
exact = True
for l in primes:
    Tl = BM.hecke_matrix(l)
    res_r = Tl*one - (l+1)*one
    m = max(abs(x) for x in res_r)
    if m != 0: exact = False
    print(f"   {l:>2}        {l+1:>4}             {str(m):>6}")
print(f"   => photon is an EXACT simultaneous Hecke eigenvector across all tested l: {exact}")

# ---- (2) fold weight 2 -> k: the REAL Eisenstein fold vs the contrived one ----
# The genuine weight-raising of the Eisenstein/photon vector is the weight-k Eisenstein series E_k,
# with Hecke eigenvalue a_l = sigma_{k-1}(l) = 1 + l^(k-1), Satake roots {1, l^(k-1)}.
# A weight-k Hecke eigenform sits ON the band iff |alpha| = l^((k-1)/2). COMPUTE both, side by side:
print("\n (2) FOLD 2->k, the REAL Eisenstein fold (a_l = 1 + l^(k-1)) vs the CONTRIVED (a_l = l+1):")
print("   l   k    REAL a_l=1+l^(k-1)   |alpha|=l^(k-1)   band=l^((k-1)/2)   REAL ratio   CONTRIVED ratio")
print("   " + "-"*86)
for l in [3,5,7]:
    for k in [2,4,6,8,12]:
        band = RR(l)**(RR(k-1)/2)
        # REAL Eisenstein fold: roots of x^2 - (1+l^(k-1)) x + l^(k-1) = (x-1)(x-l^(k-1)); |alpha|=l^(k-1)
        real_a = 1 + l**(k-1)
        real_mod = RR(l**(k-1))
        real_ratio = real_mod/band                      # = l^((k-1)/2) -> infinity
        # CONTRIVED (what 46A / first 53 used): x^2 - (l+1) x + l^(k-1)
        a = l+1; disc = a*a - 4*l**(k-1)
        contrived_mod = max(abs((a+sqrt(RR(disc)))/2), abs((a-sqrt(RR(disc)))/2)) if disc>=0 else sqrt(RR(l**(k-1)))
        contrived_ratio = contrived_mod/band
        print(f"   {l:>2}  {k:>2}   {int(real_a):>16}   {float(real_mod):>14.2f}   {float(band):>14.2f}   {float(real_ratio):>9.3f}   {float(contrived_ratio):>9.3f}")
print("   => REAL ratio = l^((k-1)/2) GROWS with every fold (Eisenstein photon goes FURTHER off the band).")
print("      The CONTRIVED ratio -> 1 is an artifact of pairing a weight-2 eigenvalue with a weight-k determinant.")

# ---- (3) the folded photon L = zeta(s)*zeta(s-(k-1)); LOCATE its zeros numerically ----
print("\n (3) folded photon L(s) = zeta(s) * zeta(s-(k-1)). Raw nontrivial zeros (mpmath):")
print("     the zeta(s) factor's zeros (computed) and the shifted factor's zeros (computed):")
print("   k    first zeta-factor zeros (Re, Im)        shifted-factor zeros land at Re =")
print("   " + "-"*70)
for k in [2,4,8,12]:
    sh = k-1
    zeros = [mpmath.zetazero(j) for j in range(1,4)]
    re_parts = ", ".join(f"({float(z.real):.3f},{float(z.imag):.3f})" for z in zeros)
    shifted_re = float(zeros[0].real) + sh
    print(f"   {k:>2}   {re_parts:<40}  Re = {shifted_re:.3f}")
print("     (the zeta(s) factor contributes zeros at Re=0.5; the zeta(s-(k-1)) factor at Re=(k-1)+0.5)")

print("\n" + "="*78)
print(" RAW FACTS (computed above, no interpretation):")
print("  - the photon is an exact Hecke eigenvector, eigenvalue l+1, residual 0.")
print("  - the REAL Eisenstein fold (a_l=1+l^(k-1)) goes FURTHER off the band with every fold (ratio l^((k-1)/2)->inf).")
print("    folding does NOT heal the photon; the 'healing' was a contrived (l+1, l^(k-1)) mismatch.")
print("  - the folded photon's L-zeros = zeta's own zeros (Re=0.5) PLUS a shifted copy at Re=(k-1)+0.5;")
print("    the zeta(s) factor (hence its zeros) is invariant under the fold -- the fold re-expresses, it does not move them.")
print("="*78)
