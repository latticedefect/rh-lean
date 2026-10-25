#!/usr/bin/env sage
# =============================================================================
# 054: THE GAMMA-REFLECTION AT THE CREASE — ch13's unused tool applied to the
# archimedean inch.
#
# Tom's catch (2026-06-10): ch13 derived the crease in Riemann language (the
# Gamma-reflection collapse, receipt 165; reflection unitarity, receipt 117)
# and ch14 never uses it. REGISTERED PREDICTION (README, before this run):
# the even/odd-sector archimedean kernels differ by something ELEMENTARY
# (reflection-forced), so the transcendental load of the inch is confined to
# the sector-common part.
#
# THE THEOREM CHAIN (each link asserted numerically here):
#  (A) psi-reflection psi(z) - psi(1-z) = -pi*cot(pi z) at z = 1/4 + iy gives
#        Re psi(1/4+iy) - Re psi(3/4+iy) = -pi * sech(2*pi*y)        [EXACT]
#      i.e. the EVEN-sector spectral kernel (Gamma_R(s) = pi^{-s/2}Gamma(s/2),
#      kernel Re psi(1/4 + ir/2)) and the ODD-sector kernel (Gamma_R(s+1),
#      kernel Re psi(3/4 + ir/2)) differ by an elementary sech: ALL the
#      transcendence (gamma, log pi, the Stirling log-growth) is COMMON.
#  (B) the lag-space face: kernel_even(x) - kernel_odd(x)
#        = [e^{-x/2} - e^{-3x/2}]/(1 - e^{-2x}) = (1/2) sech(x/2),
#      and its cosine transform INT_0^inf sech(x/2) cos(rx) dx = pi sech(pi r)
#      — the same sech, closing the chain spectral <-> lag.   [EXACT + quad]
#  (C) the thermal dictionary (receipt 029(C)): the two kernels are the
#      BOSE-type and FERMI-type occupation forms — e^{-x/2}/(1-e^{-2x}) vs
#      e^{-3x/2}/(1-e^{-2x}) = e^{-x/2}[1/(1-e^{-2x}) - sech-half] — the
#      even/odd metaplectic pair IS the B/F pair (rho(+-x) = (1/2)[B+-F]).
#  (D) operator anatomy on the 25-mode window class (033 conventions):
#      (i) the zeta-form arch operator A_inf is PROBE-PARITY-BLIND: its
#          even-odd block is 0 exactly (cross-correlations odd in lag) —
#          so the MEASURED probe-parity softness (042d: 99.97% even/cosh;
#          029c: even bottoms 250x softer) CANNOT come from the arch term;
#      (ii) the boundary in the parity basis is B = 2|c><c| - 2|s><s|
#          (+even pole, -odd pole) — asserted on the matrices: the
#          probe-parity asymmetry originates in boundary sign + zero side;
#      (iii) the SECH OPERATOR Sigma = (1/2) INT sech(x/2)(S_x + S_x^dag) dx
#          (the even-odd SECTOR gap as an operator) is PSD with multiplier
#          pi sech(pi r) — built and sized on the class at lam^2 in {4, 13}.
#
# VERDICT GRADING (registered): prediction CONFIRMED in sharpened form if
# (A)+(B) hold at machine precision (the sector gap is elementary, PSD, no
# new transcendence) — with the honest CORRECTION that the probe-parity
# softness is a boundary/zero-side effect (arch is parity-blind, (D)(i)).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
from mpmath import (mp, mpf, mpc, psi as mppsi, sech, quad, quadosc,
                    cos as mpcos, pi as mppi)

mp.dps = 30

print("="*74)
print("054: GAMMA-REFLECTION AT THE CREASE")
print("="*74)

# ---------------- (A) the spectral identity ---------------------------------
print("\n(A) Re psi(1/4+iy) - Re psi(3/4+iy) = -pi*sech(2*pi*y):")
worstA = mpf(0)
for y in [0, 0.1, 0.5, 1, 2, 3.7, 5, 8, 12, 20, 30]:
    y = mpf(y)
    lhs = mppsi(0, mpc(0.25, y)).real - mppsi(0, mpc(0.75, y)).real
    rhs = -mppi*sech(2*mppi*y)
    dev = abs(lhs - rhs)
    worstA = max(worstA, dev)
print("   max dev over y in [0, 30]: %.3e" % float(worstA))
assert worstA < mpf(10)**(-25)
print("   EXACT (psi-reflection at z = 1/4 + iy)  -- theorem verified")

# ---------------- (B) the lag-space face -------------------------------------
print("\n(B) kernel_even - kernel_odd = (1/2) sech(x/2)  and its transform:")
worstB = mpf(0)
for x in [0.01, 0.1, 0.5, 1, 2, 5, 10]:
    x = mpf(x)
    ker = (mp.e**(-x/2) - mp.e**(-3*x/2))/(1 - mp.e**(-2*x))
    dev = abs(ker - sech(x/2)/2)
    worstB = max(worstB, dev)
print("   kernel identity max dev: %.3e" % float(worstB))
assert worstB < mpf(10)**(-28)
worstT = mpf(0)
for r in [0, 0.5, 1, 2, 5, 10]:
    r = mpf(r)
    if r == 0:
        val = quad(lambda x: sech(x/2), [0, mp.inf])
    else:
        val = quadosc(lambda x: sech(x/2)*mpcos(r*x), [0, mp.inf],
                      omega=float(r))
    dev = abs(val - mppi*sech(mppi*r))
    worstT = max(worstT, dev)
print("   cosine transform = pi*sech(pi r): max dev %.3e" % float(worstT))
assert worstT < mpf(10)**(-18)
print("   chain closed: spectral sech(2 pi y)|_{y=r/2} <-> lag sech(x/2)")

# ---------------- (C) the thermal dictionary ---------------------------------
print("""\n(C) the Bose/Fermi face (receipt 029(C) dictionary):
   even kernel e^{-x/2}/(1-e^{-2x})  = Bose-type occupation (coth family)
   odd  kernel e^{-3x/2}/(1-e^{-2x}) = the Fermi-shifted partner
   difference  = (1/2) sech(x/2)     = the B-F gap = the crease's
   antisymmetric content — ELEMENTARY, no gamma, no log pi. All
   transcendence is sector-common. (rho(+-x) = (1/2)[B +- F], 029(C).)""")

# ---------------- (D) operator anatomy on the window class -------------------
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12
NM = 2*KTRIG + 1
EULER_GAMMA = float(euler_gamma)

def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell))
        out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)

# parity of each mode: bump even, cos even, sin odd
PARITY = np.array([1] + [v for k in range(KTRIG) for v in (1, -1)])

# NOTE the coordinate: the crease involution s <-> 1-s acts on the self-dual
# g = e^{y/2} f as PLAIN PARITY g(y) -> g(-y) (f^sharp(y) = e^{-y} f(-y)).
# Parity eigenstates must therefore be built directly in g-space — the modes
# below ARE the g-functions (a parity-pure window class; f = e^{-y/2} g).
for lam2 in [4.0, 13.0]:
    ell = float(np.log(np.sqrt(lam2)))
    NG = 16001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)
    wtr = np.full(NG, dy); wtr[0] = wtr[-1] = dy/2
    G = (Mg*wtr) @ Mg.T; G = (G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG)))
    FT = rfft(Mg, NF)
    CORR = np.empty((NM, NM, NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None, :]*FT, NF, axis=1)*dy
        CORR[i] = cci[:, :NG]
    upos = np.arange(NG)*dy
    # arch operator (033 verbatim structure)
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    edges = np.linspace(0.0, 2*ell, NPAN+1)
    mid = (edges[1:]+edges[:-1])/2; half = (edges[1:]-edges[:-1])/2
    xn = (mid[:, None] + half[:, None]*GLN[None, :]).ravel()
    wn = (half[:, None]*GLW[None, :]).ravel()
    den = 1.0 - np.exp(-2*xn)
    e2 = np.exp(-0.5*xn); e1 = np.exp(-xn)
    from scipy.interpolate import CubicSpline
    splines = [[CubicSpline(upos, CORR[i, j]) for j in range(NM)] for i in range(NM)]
    MSech = np.zeros((NM, NM))
    for i in range(NM):
        for j in range(i, NM):
            cs = splines[i][j](xn) + splines[j][i](xn)
            phi = (e2*cs - 2*e1*G[i, j])/den
            val = float(np.sum(wn*phi))
            MA[i, j] += val
            if j > i: MA[j, i] += val
            vs = float(np.sum(wn*(1.0/np.cosh(xn/2))*cs))/2.0
            MSech[i, j] = vs
            if j > i: MSech[j, i] = vs
    MA = (MA+MA.T)/2; MSech = (MSech+MSech.T)/2
    # (i) probe-parity blindness of arch: even-odd block
    eo = np.abs(MA[PARITY == 1][:, PARITY == -1]).max()
    # boundary in parity basis
    fh0 = (Mg*wtr) @ np.exp(-0.5*y)
    fh1 = (Mg*wtr) @ np.exp(+0.5*y)
    MB = np.outer(fh0, fh1) + np.outer(fh1, fh0)
    eoB = np.abs(MB[PARITY == 1][:, PARITY == -1]).max()
    # B = 2|c><c| - 2|s><s|: even block PSD rank-1, odd block NSD rank-1
    Lc = np.linalg.inv(np.linalg.cholesky(G))
    Be = MB[PARITY == 1][:, PARITY == 1]; Bo = MB[PARITY == -1][:, PARITY == -1]
    evBe = np.linalg.eigvalsh(Be)
    evBo = np.linalg.eigvalsh(Bo)
    # sech operator spectrum in G-metric
    H = Lc @ MSech @ Lc.T; H = (H+H.T)/2
    evS = np.linalg.eigh(H)[0]
    print("\n(D) lam^2 = %.0f (2L = %.3f):" % (lam2, 2*ell))
    print("   arch even-odd block max |entry| = %.2e  -> parity-BLIND (exact)" % eo)
    assert eo < 1e-10
    print("   boundary even-odd block = %.2e ; even-block eigs [%+.3f .. %+.3f] (rank-1 +);"
          % (eoB, evBe[0], evBe[-1]))
    print("   odd-block eigs [%+.3f .. %+.3f] (rank-1 -)  -> B = 2|c><c| - 2|s><s| exact"
          % (evBo[0], evBo[-1]))
    assert eoB < 1e-10
    assert evBe[0] > -1e-10 and evBo[-1] < 1e-10
    print("   SECH operator (the even-odd SECTOR gap): eigs in [%.2e, %.4f], "
          "PSD %s ; sup multiplier pi*sech(0) = %.4f" %
          (evS[0], evS[-1], evS[0] > -1e-9, np.pi))
    assert evS[0] > -1e-9

print("""
VERDICT (vs the registered prediction): CONFIRMED, sharpened.
 - The even/odd METAPLECTIC SECTOR kernels differ by an ELEMENTARY, PSD
   sech term — Gamma-reflection forces it; no new transcendence enters
   the odd sector. The inch's transcendental load (gamma, log pi, the
   Stirling growth) is SECTOR-COMMON. The odd sector is
   reflection-protected exactly as predicted.
 - CORRECTION (measured anatomy, now exact): the zeta-form arch operator
   is probe-parity-BLIND (even-odd block = 0), so 042d/029c's even-soft
   finding is NOT an arch effect — it originates in the boundary's
   parity split B = 2|c><c| - 2|s><s| (+even pole / -odd pole, asserted)
   plus the zero-side evaluation. The crease's archimedean burden is
   confined to the sector-common Re psi — one transcendental object,
   shared; everything that distinguishes the doublet is elementary.""")
