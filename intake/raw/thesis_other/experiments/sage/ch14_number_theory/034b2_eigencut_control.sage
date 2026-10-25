#!/usr/bin/env sage
# =============================================================================
# 034b2: EIGENCUT CONTROL for the 034b over-capture verdict.
#
# 034b found the span-projection deficiency Delta(nu) FLAT (~ -3e-4 grid
# bias) at every probe frequency, while the true functional A2 = Z rises to
# 0.55 in-band — the E-span captures everything (over-complete chirp
# family + 1e-8 eigencut). CONTROL: sweep the EB Gram eigencut over eight
# decades. If the span-projection object had a regime seeing the
# arithmetic, Delta(nu) would track Z(nu) at some intermediate cut; the
# over-capture verdict predicts instead a two-phase curve: ~0 (over-
# capture) until the cut guts the span, then a rise toward the FULL window
# trace 2L||h||^2 (under-capture) with no Z-shaped regime between.
# Probes nu in {4, 14, 25, 40}: sub-band, gamma_1, mid-band, high-band.
# Z(nu) reference from 034b's JSON. Lambda = 8 build (034 conventions).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.linalg import null_space

OUT = os.path.join(os.path.dirname(__file__), "_out")
ELL = 0.52
PROBE_NUS = [4.0, 14.0, 25.0, 40.0]
CUTS = [1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-8, 1e-10]

def bump(t):
    return np.where(np.abs(t) < 1.0,
                    np.exp(1.0 - 1.0/np.maximum(1.0 - t*t, 1e-300)), 0.0)

ref = json.load(open(os.path.join(OUT, "034b_absorption_curve.json")))
Zmap = {float(n): z for n, z in zip(ref["nus"], ref["Z"])}

Lam, NX, NG = 8.0, 1600, 3201
L = float(np.log(Lam))
X = 1.4*Lam + 1.0
x = np.linspace(-X, X, NX); dx = x[1] - x[0]
Px = (np.abs(x) <= Lam).astype(float)
D = x[:, None] - x[None, :]
with np.errstate(invalid='ignore', divide='ignore'):
    B = np.where(np.abs(D) < 1e-12, 2*Lam, np.sin(2*np.pi*Lam*D)/(np.pi*D))*dx
M = Px[:, None]*B*Px[None, :]
Rv = np.eye(NX)[::-1]
M = (M + M.T)/2; M = (M + Rv @ M @ Rv)/2
Me = (M + Rv @ M)/2
ev, evec = np.linalg.eigh((Me + Me.T)/2)
V = evec[:, ev > 0.5]
V = (V + V[::-1, :])/2
nv = np.sqrt((V*V).sum(axis=0))
V = V[:, nv > 1e-8]/nv[nv > 1e-8]
i0 = NX//2
V0 = V @ null_space(np.vstack([V[i0, :], V.sum(axis=0)*dx]))

yw = np.linspace(-L, L, NG); dyw = yw[1] - yw[0]
K2 = int(np.floor(np.log2(Lam)))
nmax = int(np.ceil(2*L/np.log(2))) + 2
cols = []
for m in range(-K2, nmax+1):
    xx = (2.0**m)*np.exp(yw)
    inside = np.abs(xx) <= X
    idx = np.clip((xx + X)/dx, 0, NX-1)
    lo = np.floor(idx).astype(int); fr = idx - lo
    hi = np.clip(lo+1, 0, NX-1)
    samp = (1-fr)[:, None]*V0[lo, :] + fr[:, None]*V0[hi, :]
    samp[~inside, :] = 0.0
    cols.append(np.exp(yw/2)[:, None]*samp)
Wmat = np.concatenate(cols, axis=1)
G_EB = (Wmat*dyw).T @ Wmat
evg, evv = np.linalg.eigh((G_EB + G_EB.T)/2)

wtw = np.full(NG, dyw); wtw[0] = wtw[-1] = dyw/2
NUSc = np.array(PROBE_NUS)
P = bump(yw/ELL)[None, :]*np.cos(np.outer(NUSc, yw))
Gh = ((P*P)*wtw).sum(axis=1)
NF = 1 << int(np.ceil(np.log2(2*NG)))
FH = rfft(P, NF)

print("034b2: eigencut control at Lambda = 8  (window trace 2L||h||^2 per probe:")
print("       " + "  ".join("nu=%g: %.4f" % (n, 2*L*g) for n, g in zip(NUSc, Gh)))
print("       reference Z(nu):        " +
      "  ".join("nu=%g: %.4f" % (n, Zmap[float(n)]) for n in NUSc) + ")\n")
print("  cut      | EBdim |  Delta(4)    Delta(14)   Delta(25)   Delta(40)")
print("-"*72)
for cut in CUTS:
    good = evg > cut*evg.max()
    Worth = Wmat @ (evv[:, good]/np.sqrt(evg[good]))
    Kp = Worth.shape[1]
    FW = rfft(Worth.T, NF)
    TP = np.zeros(len(NUSc))
    for k in range(Kp):
        conv = irfft(FH*FW[k][None, :], NF)*dyw
        TP += (conv*conv).sum(axis=1)*dyw
    Dl = 2*L*Gh - TP
    print("  %-8.0e | %5d | %+0.6f  %+0.6f  %+0.6f  %+0.6f"
          % (cut, Kp, Dl[0], Dl[1], Dl[2], Dl[3]))
print("""
READING: over-capture predicts Delta ~ 0 at loose cuts and a rise toward
the FULL window trace as the cut guts the span — with NO intermediate
regime matching the Z row (the arithmetic). If some cut DID reproduce Z
across all four probes simultaneously, the span-projection object would
deserve a second look at that calibration; record either way.""")
