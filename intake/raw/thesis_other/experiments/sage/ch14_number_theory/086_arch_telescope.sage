#!/usr/bin/env sage
# =============================================================================
# 086 (the path's step 3 OPENED — the shot's mechanism): THE ARCHIMEDEAN
# TELESCOPE, EXACT — 058A's vanishing-ladder identity at the infinite
# place, verified in integer arithmetic; the Gamma-pole tower's binomial
# ledger; CCM 2024 Thm 5.2 composed and engine-verified as the
# d_n == 0 telescope. Prereq DISCHARGED: CCM 2024 (Connes-Consani-
# Moscovici, "Zeta zeros and prolate wave operators") READ IN FULL —
# the digest:
#
#   * Thm 3.1(i): U(h0) = 2^{-3/4} pi^{-1/2} L_inf(1/2 - is), L_inf(z)
#     = pi^{-z/2}Gamma(z/2): THE DICTIONARY ENTRY — the Gaussian ground
#     state's multiplicative Fourier transform IS the archimedean Euler
#     factor on the critical line; the Gamma-pole ladder and the
#     prolate structure are ONE OBJECT through the Hardy-Titchmarsh
#     transform. The canonical measure dm = (2pi)^{-3/2}
#     |Gamma(1/4 + is/2)|^2 ds (= the throat measure 071b verified
#     EXACTLY on MP5 — the framework already owns this object).
#   * Prop 3.3/3.4: the Jacobi ladder of (S, xi_inf): a_n =
#     (1/2) sqrt((2n+1)(2n+2)); spectral metric ~ the invariant metric
#     of R*_+ (Prop 3.4) — the dilation geometry in the coefficients.
#   * Sec 3.6 + Prop 3.6: F_mu(E(psi_ell^pm)) = P_ell^pm(s) * Xi(s):
#     the zeros = the spectrum of multiplication-by-s on the quotient
#     H_{<=1}/span — the E-map (codim-2 conditions f(0)=f'(0)=0, OUR
#     domain) realizes the zeros as the quotient spectrum.
#   * Thm 4.6: the semilocal Sonin spaces are S-STABLE (theta_S
#     hilbertian isomorphism) — the UV sector does not change as
#     places are added; only the inner product (de Branges norm) moves.
#   * Thm 5.2 (THE SHOT'S MECHANISM): the coefficients a_n are
#     UNIQUELY FORCED by the sl(2,R) metaplectic relations (c = 1/4);
#     the discrepancies d_n VANISH IDENTICALLY precisely for the pair
#     (S, xi_inf); the moment problem is determinate; the unique
#     measure is |Gamma(1/4 + is/2)|^2. THE READING: d_n == 0 is the
#     058A telescope AT THE ARCHIMEDEAN PLACE — the exact vanishing
#     that kills every higher-order term, now on the Gamma-pole tower.
#
# THE PENCIL (this receipt's own derivation, then engine-verified):
#   The characteristic function of dm is EXACTLY phi(x) = sech(x)^{1/2}
#   (the Fourier pair int |Gamma(a+it)|^2 e^{ixt} dt = 2pi Gamma(2a)
#   (2cosh(x/2))^{-2a} at a = 1/4, constants closing to phi(0) = 1).
#   Hence:
#   (T1) the moments are EXACT RATIONALS c_{2n} = A_n / 2^n with A_n
#        the integer sequence A126156 (CCM Prop 5.2) — computable to
#        any order from the symbolic Taylor of sech(x)^{1/2}: the
#        ARCH PLACE'S LEDGER IS INTEGER ARITHMETIC.
#   (T2) sech(x)^{1/2} = e^{-x/4} (1 + e^{-2x})^{-1/2}... precisely
#        (2cosh x)^{-1/2}*sqrt(2) = e^{-x/2}(1+e^{-2x})^{-1/2}*sqrt(2)
#        — in the e^{-x} ladder the weights are BINOMIAL binom(-1/2,k):
#        **the archimedean E-ladder has binomial-(-1/2) weights where
#        the finite places had geometric (1-1/p)p^{-w} (058A) — the
#        1/2-power IS the metaplectic double cover (071b's factor 2),
#        deciding the tower's statistics at infinity.**
#   (T3) THE TELESCOPE IDENTITY (= d_n == 0, = CCM Thm 5.2, = 058A at
#        infinity): the Hankel/Jacobi ladder of these rational moments
#        collapses EXACTLY to a_n^2 = (2n+1)(2n+2)/4 — equivalently
#        the second difference of a_n^2 is the CONSTANT 2 (the sl_2
#        linearity; every higher correction cancels identically).
#        Verified below in EXACT QQ arithmetic — no floats in the
#        identity.
#
# REGISTERED:
#   E-1: c_2 = 1/2 and the A126156 integers (1, 7, 139, 5473, 357721,
#        34988647, ...) reproduced EXACTLY from the sech^{1/2} Taylor.
#   E-2: a_n^2 == (2n+1)(2n+2)/4 in QQ for n = 0..NMAX — THE TELESCOPE:
#        any deviation at any order = the kill (a non-canonical
#        residue, the anti-RH direction with a number).
#   E-3: the FT bridge verified analytically at 30 dps (one x-point)
#        — the |Gamma|^2 <-> sech^{1/2} pair, the only analytic step.
#   E-4 (registered OBSERVATION, no claim): 085 measured the crossing
#        pinned at k0 = c - 1/2 at every c; the even metaplectic
#        component has LOWEST WEIGHT 1/2 (CCM Sec 5: L^2(R)^ev = the
#        weight-1/2 irreducible). The -1/2 offset <-> the metaplectic
#        lowest weight is the named candidate mechanism — test: the
#        ODD component (weight 3/2) should pin its crossing at
#        k0 = c - 3/2 — the discriminator for receipt 087.
#   THE POSE (step 3's remaining half, receipt 087): with the
#   mechanism (d_n == 0) exact, the two measured numbers (integer flow
#   1; slope 4/pi^2) must be PRODUCED from this arithmetic side — the
#   W_lambda Jacobi spectral flow at the crease (CCM Prop 3.5
#   coefficients) vs 085's universal numbers. Needs CM 2022 (PNAS,
#   "The UV prolate spectrum matches the zeros of zeta") for the exact
#   normalization — PULL TARGET (added to TODO_PULL).
# HONESTY (032-class): Part A composes a PUBLISHED theorem (CCM Thm
# 5.2) with an exact engine verification and the 058A identification —
# theorem-grade by citation + computation-grade verification +
# identification-grade reading (the telescope naming). Nothing here is
# RH evidence; the yield is the MECHANISM standing exactly at infinity.
# =============================================================================
import json, os, functools
print = functools.partial(print, flush=True)
import mpmath as mp

OUT = os.path.join(os.path.dirname(__file__), "_out")
NMAX = 12

print("="*74)
print("086: THE ARCHIMEDEAN TELESCOPE — d_n == 0 in exact arithmetic")
print("="*74)

# ---------------- T1/E-1: the exact moments from sech(x)^{1/2} ----------------
x = var('x')
ORD = 2*NMAX + 6
phi = taylor(sech(x)**(QQ(1)/2), x, 0, ORD)
cm = {}
for n in range(0, NMAX+3):
    coeff = phi.coefficient(x, 2*n)
    cm[2*n] = QQ((-1)**n * coeff * factorial(2*n))
A_int = [cm[2*n]*2**n for n in range(0, 8)]
print("\n[E-1] moments c_{2n} = (-1)^n (2n)! [x^{2n}] sech^{1/2}:")
print("   c_0..c_6 = %s, %s, %s, %s" % (cm[0], cm[2], cm[4], cm[6]))
print("   integers c_{2n} 2^n  : %s" % A_int)
assert cm[0] == 1 and cm[2] == QQ(1)/2, (cm[0], cm[2])
assert A_int[1:7] == [1, 7, 139, 5473, 357721, 34988647], A_int
print("   == A126156 (CCM Prop 5.2) EXACT — the arch ledger is integer"
      " arithmetic.")

# ---------------- E-3: the FT bridge (the one analytic step) -------------------
mp.mp.dps = 30
def dm_density(s):
    return (2*mp.pi)**mp.mpf('-1.5')*abs(mp.gamma(mp.mpf('0.25')+1j*s/2))**2
for xv in (mp.mpf('0.7'),):
    ft = mp.quad(lambda s: dm_density(s)*mp.cos(xv*s), [-mp.inf, 0, mp.inf])
    tgt = mp.sech(xv)**mp.mpf('0.5')
    dev = abs(ft - tgt)
    print("\n[E-3] FT bridge at x = %.1f: int e^{ixs} dm = %.25f" % (float(xv), float(ft)))
    print("      sech(x)^{1/2}          = %.25f   dev %.1e" % (float(tgt), float(dev)))
    assert dev < mp.mpf(10)**(-22), dev

# ---------------- T3/E-2: THE TELESCOPE — exact Hankel -> Jacobi ---------------
# orthonormal three-term recurrence with b_n = 0 (even measure):
# a_n^2 = D_{n+1} D_{n-1} / D_n^2, D_n = det Hankel (c_{i+j})_{0..n}.
print("\n[E-2] THE TELESCOPE IDENTITY: a_n^2 == (2n+1)(2n+2)/4 in QQ:")
def hankel_det(n):
    Mm = matrix(QQ, n+1, n+1,
                lambda i, j: cm[i+j] if (i+j) % 2 == 0 else QQ(0))
    return Mm.det()
D = {n: hankel_det(n) for n in range(-1, NMAX+2)}
D[-1] = QQ(1)
ok = True
for n in range(0, NMAX+1):
    an2 = D[n+1]*D[n-1]/D[n]**2
    law = QQ((2*n+1)*(2*n+2))/4
    flag = "EXACT" if an2 == law else "DEV = %s" % (an2-law)
    if an2 != law: ok = False
    print("   n=%2d : a_n^2 = %-22s law (2n+1)(2n+2)/4 = %-12s %s"
          % (n, an2, law, flag))
assert ok
# the sl_2 linearity (= d_n == 0): second difference of a_n^2 == 2
d2 = [(D[n+2]*D[n]/D[n+1]**2) - 2*(D[n+1]*D[n-1]/D[n]**2)
      + (D[n]*D[n-2]/D[n-1]**2) for n in range(1, NMAX)]
assert all(v == 2 for v in d2), d2
print("   second difference of a_n^2 == 2 EXACTLY (n = 1..%d): the sl_2"
      " linearity — d_n == 0, EVERY higher term cancels identically."
      % (NMAX-1))
print("""
   THE READING (the shot's mechanism): the Gamma-pole tower of
   L_inf(1/2 - is) — entering as the BINOMIAL-(-1/2) ladder
   sech^{1/2} = sqrt(2) e^{-x/2} SUM_k binom(-1/2,k) e^{-2kx}... —
   TELESCOPES EXACTLY: the Jacobi ladder of the arithmetic measure
   collapses to the metaplectic form a_n^2 = (2n+1)(2n+2)/4 with zero
   discrepancy at every order (CCM Thm 5.2, here verified in integer
   arithmetic). 058A at the finite places: geometric weights, SUM E = 0.
   At infinity: binomial-(-1/2) weights (the metaplectic DOUBLE COVER —
   071b's factor 2 — sets the tower's statistics), d_n == 0. THE
   TELESCOPE HOLDS AT EVERY PLACE.""")

# ---------------- the binomial ledger display (T2) ------------------------------
print("[T2] the two towers, side by side (the place-uniform telescope):")
print("   finite place p (058A): rungs w >= 0, weights (1-1/p) p^{-w};"
      " det-class SUM E_w = 0")
bn = [binomial(QQ(-1)/2, k) for k in range(0, 6)]
print("   arch place (this receipt): rungs k >= 0, weights"
      " binom(-1/2, k) = %s ..." % bn)
print("   (the 1/2-power = the metaplectic half — the square-root cover"
      " replacing the geometric series at the place where the clock is"
      " continuous.)")

# ---------------- E-4: the registered observation ------------------------------
print("""
[E-4] REGISTERED OBSERVATION (no claim): 085 pinned the crossing at
   k0 = c - 1/2 at every Shannon number; the even metaplectic component
   (this receipt's representation, CCM Sec 5) has LOWEST WEIGHT 1/2.
   Candidate mechanism: the -1/2 offset = the metaplectic lowest
   weight. DISCRIMINATOR (registered for 087): the ODD component
   (lowest weight 3/2) should pin ITS crossing at k0 = c - 3/2 —
   testable on the odd-sector plunge. If it does, the crossing offsets
   ARE the metaplectic weights and the counting crease is the
   double cover's signature in the counting coordinate.

THE POSE (receipt 087, the shot's second half): with the mechanism
   exact, produce 085's two numbers — the INTEGER FLOW (dN/dc = 1) and
   the CANONICAL SLOPE (4/pi^2) — from THIS arithmetic side: the
   W_lambda Jacobi flow at the crease (CCM Prop 3.5 coefficients,
   normalization from CM 2022 PNAS — pull target). Kill branch
   unchanged: a continuous non-canonical residue in the surviving part
   = the anti-RH direction with a number. Rail unchanged: c-stability
   of the surviving constant (the Frullani discipline).""")

json.dump(dict(moments={str(2*n): str(cm[2*n]) for n in range(0, NMAX+1)},
               A126156=[int(v) for v in A_int[:6]],
               an2_law="(2n+1)(2n+2)/4 EXACT n=0..%d" % NMAX,
               second_diff_2="EXACT", ft_bridge_dev=float(dev)),
          open(os.path.join(OUT, "086_arch_telescope.json"), "w"),
          indent=1, default=str)
print("[JSON -> _out/086_arch_telescope.json]")
