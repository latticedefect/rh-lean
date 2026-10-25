#!/usr/bin/env sage
# 24_semilocal_prolate_vs_pi7.sage   --  DATA ONLY (no conclusions in this file)
#
# Phase C: locate the framework's Pi_7 Krein structure relative to the prolate
# operator that gives zeta's zeros (Phase B), and pin the cuspidal/Eisenstein
# question with concrete numbers.
#
# Pi_7 (ch.11 sec 11.2.5): S = symmetrized B_2(167), Krein form [x,y]=<x,Sy>,
# signature (8,7), kappa=sign(S); the orbit-a golden pair straddles the boundary.
#
# Where is zeta in B_2(167)?  The EISENSTEIN eigenvalue a_q = q+1 = sigma_1(q)
# is the Dirichlet datum of zeta(s)*zeta(s-1); so zeta lives in the Eisenstein
# sector.  The CUSPIDAL spectrum (the 14 modes carrying the (8,7) Krein structure)
# are Hecke eigenvalues of weight-2 newforms, whose L-functions have their OWN
# zeros.  We tabulate L_f(1/2 + i*gamma_n) at zeta's zeros gamma_n to show the
# cuspidal L-functions do NOT vanish there (the cuspidal data is blind to zeta's
# zeros -- cf. script 12 for the Ihara object), while the prolate operator that
# DOES give zeta's zeros (Phase B) is built from the Eisenstein/theta data.
#
# Run:  sage 24_semilocal_prolate_vs_pi7.sage

import numpy as np

print("=" * 74)
print(" PHASE C: Pi_7 (cuspidal Krein) vs the Eisenstein prolate that sees zeta")
print("=" * 74)

# ----- Pi_7 : signature and the orbit-a Krein straddle -----------------
print("\n[1] Pi_7 from B_2(167): signature and orbit-a Krein straddle")
print("-" * 70)
BM = BrandtModule(167)
B = BM.hecke_matrix(2).change_ring(QQ)
evs = sorted([float(e) for e in B.eigenvalues()], reverse=True)
npos = sum(1 for e in evs if e > 0); nneg = sum(1 for e in evs if e < 0)
print(f"  eigenvalues of B_2(167): {[round(e,4) for e in evs]}")
print(f"  signature (n_+, n_-) = ({npos}, {nneg})   [rank E8 = 8, b = 7]")
# orbit-a golden pair = roots of x^2+x-1 = {1/phi, -phi}
phi = (1 + np.sqrt(5)) / 2
print(f"  orbit-a golden pair: +1/phi = {1/phi:+.4f} (Krein-positive), "
      f"-phi = {-phi:+.4f} (Krein-negative)  -> straddles 0")
print(f"  Eisenstein (photon) eigenvalue = q+1 = 3 (Krein-positive, the sigma_1 datum of zeta*zeta(s-1))")

# ----- the cuspidal newforms and their L at zeta's zeros ---------------
print("\n[2] cuspidal L-functions L_f(1/2 + i*gamma_n) at zeta's zeros gamma_n")
print("-" * 70)
from mpmath import zetazero
gammas = [float(zetazero(n).imag) for n in range(1, 7)]
nfs = Newforms(167, 2, names='a')
print(f"  level-167 wt-2 newform orbits: {[f.hecke_eigenvalue_field().degree() for f in nfs]} "
      f"(dim-2 golden orbit-a, dim-12 orbit-b)")
for j, f in enumerate(nfs):
    L = f.lseries()
    print(f"\n  orbit {j} (deg {f.hecke_eigenvalue_field().degree()}):  "
          f"|L_f(1/2 + i*gamma_n)| at the first zeta zeros --")
    print(f"    {'gamma_n':>10s} {'|L_f(1/2+i gamma)|':>20s}")
    for g in gammas:
        val = L(CDF(0.5, g))
        print(f"    {g:>10.4f} {abs(val):>20.6f}")

# ----- where zeta's zeros DO sit: the Eisenstein L = zeta(s) zeta(s-1) --
print("\n[3] reference: zeta itself vanishes at gamma_n (Eisenstein sector), |zeta(1/2+i gamma)|")
print("-" * 70)
from mpmath import zeta as mpzeta
print(f"    {'gamma_n':>10s} {'|zeta(1/2+i gamma)|':>20s}")
for g in gammas:
    print(f"    {g:>10.4f} {float(abs(mpzeta(complex(0.5, g)))):>20.3e}")

print("\n[4] cross-reference to Phase B (python3.12 23_...):")
print("    the prolate operator k=E(h) -> Xi reproduced gamma_n to ~1e-7,")
print("    built from the Eisenstein/theta data (local factors (1-p^-s)^-1),")
print("    NOT from the cuspidal Brandt eigenvalues above.")
