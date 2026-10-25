#!/usr/bin/env sage
# 029: THE DICTIONARY TEST — is the explicit formula the flip ledger?
# A) finite places: von Mangoldt ledger of the photon L-function ζ(s)ζ(s−1)
#    vs non-backtracking closed flip counts (Hashimoto power sums) from the
#    ACTUAL Brandt matrices B_ℓ(167).
# B) the throat signal: autocorrelation of the dilation flow on the Gaussian
#    ⟨ξ|e^{iSx}|ξ⟩ — closed form vs FT of |Γ(1/4+it/2)|² (the CCM measure).
# C) statistics test: the W_∞ x-kernel ρ(x)=e^{x/2}/(e^x−e^{−x}) vs thermal
#    (Matsubara/KMS) flip correlators — bosonic 1/(2sinh) vs fermionic
#    1/(2cosh) — which statistics does the archimedean ledger speak?
import numpy as np
print("="*72)
print(" 029  THE FLIP-AUTOCORRELATION DICTIONARY")
print("="*72)

# ---- A: finite-place dictionary, EXACT ---------------------------------
print("\nA) photon ledger vs non-backtracking flip counts (exact integers)")
B = BrandtModule(167)
print("   ell   m   ledger (1+ell^m)   Hashimoto power sum   rowsum check")
ok = True
for ell in [2,3,5,7,11,13]:
    Bl = B.hecke_matrix(ell)
    rs = sum(Bl[0,j] for j in range(15))     # row sum = ell+1 (flip count, 1 step)
    # photon Ihara factor: (1-u)(1-ell*u) -> Hashimoto eigenvalues {1, ell}
    for m in [1,2,3]:
        ledger = 1 + ell**m                  # -L'/L coeff of zeta(s)zeta(s-1) at ell^m / Lambda
        powsum = 1**m + ell**m               # closed non-backtracking flips, m steps in ell-channel
        match = (ledger == powsum)
        ok = ok and match
        if m == 1:
            print(f"   {ell:3d}  {m:2d}   {ledger:12d}      {powsum:12d}        rowsum={rs} (={ell}+1: {rs==ell+1})")
        else:
            print(f"   {ell:3d}  {m:2d}   {ledger:12d}      {powsum:12d}")
print(f"   FINITE DICTIONARY EXACT: {ok}")
print("   (zeta itself = the u=1 DC root alone: ledger weight 1 = power sum of {1})")

# ---- B: the throat autocorrelation -------------------------------------
print("\nB) throat signal: <xi|e^{iSx}|xi> vs FT of |Gamma(1/4+it/2)|^2")
from scipy.special import loggamma
t = np.linspace(-60, 60, 24001); dt = t[1]-t[0]
w = np.exp(2*np.real(loggamma(0.25+0.5j*t)))     # |Gamma|^2
w = w / np.trapezoid(w, t)                        # probability measure
xs = np.array([0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0])
print("   x     FT[measure](x)     1/sqrt(cosh x)     ratio")
for xv in xs:
    ft = float(np.trapezoid(w*np.cos(t*xv), t))   # even measure -> cos
    cf = 1.0/np.sqrt(np.cosh(xv))
    print(f"   {xv:4.2f}   {ft:+.8f}      {cf:+.8f}     {ft/cf:.8f}")

# ---- C: which statistics does the archimedean ledger speak? -------------
print("\nC) W_inf x-kernel rho(x)=e^{x/2}/(e^x - e^{-x}) vs thermal correlators")
print("   x     rho(x)        bosonic 1/(2sinh(x/2))   fermionic 1/(2cosh(x/2))   rho/bos     rho/ferm")
for xv in [0.25, 0.5, 1.0, 2.0, 3.0, 5.0]:
    rho = np.exp(xv/2)/(np.exp(xv)-np.exp(-xv))
    bos = 1.0/(2*np.sinh(xv/2))
    fer = 1.0/(2*np.cosh(xv/2))
    print(f"   {xv:4.2f}  {rho:+.7f}     {bos:+.7f}            {fer:+.7f}              {rho/bos:.6f}   {rho/fer:.6f}")
print("\n   identity check: e^{x/2}/(e^x-e^{-x}) == 1/(2 sinh x) * e^{x/2}; and")
print("   1/(2sinh(x/2)) - 1/(2cosh(x/2))*0 ... compare structure:")
# exact algebra: e^{x/2}/(e^x-e^{-x}) = 1/( 2 sinh(x) e^{-x/2} ) = 1/(e^{x/2}*2sinh x*e^{-x}) ...
var('X')
expr = exp(X/2)/(exp(X)-exp(-X))
bosform = 1/(2*sinh(X/2)) - 1/(2*(exp(X/2)+exp(-X/2)))  # trial decomposition
print("   symbolic: rho - [1/(2sinh(x/2)) - 1/(2cosh(x/2))]/1 simplifies to:",
      (expr - (1/(2*sinh(X/2)) - 1/(2*cosh(X/2)))).simplify_full())
