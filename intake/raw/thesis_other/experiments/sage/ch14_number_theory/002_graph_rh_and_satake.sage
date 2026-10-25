#!/usr/bin/env sage
"""
002_graph_rh_and_satake.sage — Chapter 14

Computes:
  (A) Cuspidal eigenvalues of B_ell(167) and the Ramanujan bound 2*sqrt(ell)
      at primes ell <= 29.
  (B) Ihara zeros u_j and Re(s_j) under u = q^{-s} at q = 2.
  (C) Normalized Satake parameters alpha_ell at unramified primes.
  (D) Spectral gap lambda_Eis - max|lambda_cusp|.

References:
  Deligne 1974, Pub. Math. IHES 43, Theoreme 8.2 (p. 302).
  Jacquet-Langlands 1970, LNM 114, Ch. 14.
  Ihara 1966, J. Math. Soc. Japan 18(3).
  Bass 1992, Int. J. Math. 3(6).
"""
from sage.all import *

p = 167
q = 2
test_primes = prime_range(2, 30)

BM = BrandtModule(p)

# ============================================================================
# (A) Ramanujan bound at each prime ell
# ============================================================================

print("(A) Hecke eigenvalues of B_ell(167) and Ramanujan bound 2*sqrt(ell)")
print()
print("   ell  2*sqrt(ell)  max|a_cusp|  #cusp")
print("  ----  -----------  -----------  -----")

for ell in test_primes:
    B_ell = BM.hecke_matrix(ell)
    eigs = [float(e) for e in B_ell.eigenvalues()]
    cusp = [e for e in eigs if abs(e - (ell + 1)) > 0.01]
    bound = 2 * float(sqrt(ell))
    mx = max(abs(e) for e in cusp) if cusp else 0.0
    print(f"  {ell:4d}  {bound:11.6f}  {mx:11.6f}  {len(cusp):5d}")

# ============================================================================
# (B) Ihara zeros at q = 2
#     For each cuspidal eigenvalue lambda of B_2(167), the Ihara roots are
#       u = (lambda +/- sqrt(lambda^2 - 4q)) / (2q).
# ============================================================================

B2 = BM.hecke_matrix(q)
all_eigs = sorted([float(e) for e in B2.eigenvalues()])
cusp_eigs = [e for e in all_eigs if abs(e - (q + 1)) > 1e-6]

print()
print(f"(B) Ihara zeros at q = {q}")
print(f"    Target: |u| = 1/sqrt({q}) = {1/float(sqrt(q)):.15f}")
print()
print("    j      lambda_j               |u_j|             Re(s_j)   ||u|-1/sqrt(q)|")
print("  ---      --------  ------------------  ------------------  ----------------")

for j, lam in enumerate(cusp_eigs):
    disc = lam**2 - 4*q
    re_u = lam / (2*q)
    im_u = float(sqrt(abs(disc))) / (2*q) if disc < 0 else 0.0
    u_abs = float(sqrt(re_u**2 + im_u**2))
    target = 1 / float(sqrt(q))
    residual = abs(u_abs - target)
    re_s = -float(log(u_abs)) / float(log(q)) if u_abs > 0 else float('nan')
    print(f"  {j+1:3d}  {lam:+12.8f}  {u_abs:18.15f}  {re_s:18.15f}  {residual:16.2e}")

# Eisenstein for comparison
lam_eis = float(q + 1)
disc_eis = lam_eis**2 - 4*q
u1_eis = (lam_eis + float(sqrt(disc_eis))) / (2*q)
u2_eis = (lam_eis - float(sqrt(disc_eis))) / (2*q)
print(f"\n  Eisenstein: lambda = {lam_eis:.1f}, u = {u1_eis:.6f} and {u2_eis:.6f}")

# ============================================================================
# (C) Satake parameters at unramified primes
#     alpha_ell + beta_ell = a_ell / sqrt(ell),  alpha_ell * beta_ell = 1.
#     |alpha_ell| computed for each cuspidal eigenvalue a_ell.
# ============================================================================

print()
print("(C) Satake parameters |alpha_ell| at unramified primes")
print()
print("   ell  #cusp   min|alpha|   max|alpha|  max||alpha|-1|")
print("  ----  -----  -----------  -----------  --------------")

for ell in test_primes:
    if ell == p:
        continue
    B_ell = BM.hecke_matrix(ell)
    eigs = [float(e) for e in B_ell.eigenvalues()]
    cusp = [e for e in eigs if abs(e - (ell + 1)) > 0.01]

    alpha_abs_list = []
    for a_ell in cusp:
        s = a_ell / float(sqrt(ell))
        d = s**2 - 4
        if d < 0:
            alpha_abs_list.append(float(sqrt((s/2)**2 + (-d)/4)))
        else:
            alpha_abs_list.append(abs((s + float(sqrt(d))) / 2))

    if alpha_abs_list:
        mn = min(alpha_abs_list)
        mx = max(alpha_abs_list)
        max_dev = max(abs(a - 1.0) for a in alpha_abs_list)
        print(f"  {ell:4d}  {len(cusp):5d}  {mn:11.9f}  {mx:11.9f}  {max_dev:14.2e}")

# ============================================================================
# (D) Spectral gap
# ============================================================================

gap = (q + 1) - max(abs(e) for e in cusp_eigs)
deligne_lower = (float(sqrt(q)) - 1)**2

print()
print("(D) Spectral gap at q = 2")
print(f"    lambda_Eis          = {q+1}")
print(f"    max|lambda_cusp|    = {max(abs(e) for e in cusp_eigs):.10f}")
print(f"    gap                 = {gap:.10f}")
print(f"    (sqrt(q)-1)^2       = {deligne_lower:.10f}")
