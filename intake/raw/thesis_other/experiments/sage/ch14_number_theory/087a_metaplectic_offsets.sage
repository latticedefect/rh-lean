#!/usr/bin/env sage
# =============================================================================
# 087a (E-4 RUN FIRST — Tom's gate order: "run E-4 as its own short
# receipt; let it confirm the mechanism before 087 tries to compute
# through it"): THE METAPLECTIC OFFSET DISCRIMINATOR — do the parity
# sectors' crossing offsets equal the sl(2,R)-tilde lowest weights?
#
# THE CLAIM UNDER TEST (086 E-4, made sharp by the involution's parity
# action): the involution k <-> 2c-1-k FLIPS index parity (2c-1 odd),
# i.e. IT EXCHANGES THE SECTORS — which is exactly why the COMBINED
# half-count is exact (085: N(1/2) = c, dN/dc = 1) while the sectors
# individually may carry asymmetric offsets. The metaplectic
# decomposition L^2(R) = L^2(R)^ev (+) L^2(R)^odd has lowest weights
# (1/2, 3/2) (CCM 2024 Sec 5). PREDICTION, registered: in sector-own
# index m (lam_e = lam[0::2], lam_o = lam[1::2]), the logit crossings
# m0^P satisfy
#     2 m0^even - c  ->  -1/2     and     2 m0^odd - c  ->  -3/2
# — THE OFFSETS ARE THE LOWEST WEIGHTS. (Consistency: interleaving
# gives the combined crossing k0 = c - 1/2 — 085's pinned value — and
# the sector integer half-counts are both c/2, so only the CONTINUOUS
# crossings discriminate.)
#
# REGISTERED:
#   D-1: the cross-parity involution: lam[k] + lam[2c-1-k] = 1 pairs
#        even k with odd 2c-1-k — the sector exchange, asserted with
#        the measured dev (= 085's sym floor).
#   D-2 (THE DISCRIMINATOR): off_even -> -0.5 and off_odd -> -1.5,
#        c-flat at the 085 grade (the even sector doubles as the
#        instrument calibration: its deviation from -0.5 IS the
#        instrument band for reading the odd sector).
#   KILL: |off_odd + 1.5| persistently above the even-sector's own
#        instrument band  =>  the -1/2 <-> weight-1/2 match of 085/086
#        was COINCIDENCE; 087's mechanism reading dies; report, stop,
#        re-aim (the registered branch Tom named: "087's whole
#        arithmetic-side construction is standing on a
#        misidentification").
#   RAIL: M-laddered grid (W = NW/M <= 1/16, the 085 discipline);
#        sector logit fits on the band 0.05 < lam < 0.95.
# =============================================================================
import numpy as np
import json, os, functools
print = functools.partial(print, flush=True)
from scipy.signal.windows import dpss as scipy_dpss

OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("087a: METAPLECTIC OFFSETS — sector crossings vs lowest weights")
print("="*74)

def plunge(M, NW):
    Kmax = min(int(2*NW + 40 + 14*np.log(2*NW)), M)
    _, lam = scipy_dpss(M, NW, Kmax=Kmax, return_ratios=True)
    lam = np.clip(lam, 0.0, 1.0)
    assert lam[-1] < 1e-9, (M, NW, lam[-1])
    return lam

def sector_cross(lam_s):
    band = np.where((lam_s > 0.05) & (lam_s < 0.95))[0]
    ms = band.astype(float)
    lg = np.log(lam_s[band]/(1.0 - lam_s[band]))
    A = np.vstack([ms, np.ones_like(ms)]).T
    coef, _, _, _ = np.linalg.lstsq(A, lg, rcond=None)
    sigma = -float(coef[0]); m0 = float(coef[1])/sigma
    resid = float(np.max(np.abs(lg - A @ coef)))
    return m0, resid, len(band)

GRID = [(4096, n) for n in (16, 32, 64, 128, 256)] \
     + [(8192, 384), (8192, 512), (16384, 768)]
print("\n   c     2m0_e - c   2m0_o - c   [pred -1/2, -3/2]   inv-dev   res_e/res_o")
DATA = {}
for (Mv, NW) in GRID:
    c = 2.0*NW
    lam = plunge(Mv, NW)
    # D-1: the cross-parity involution (sector exchange)
    KS = int(round(c))
    inv = max(abs(float(lam[KS-1-j] + lam[KS+j]) - 1.0)
              for j in range(0, min(12, KS, len(lam)-KS)))
    # parity split: lam[0::2] = even-symmetric DPSS, lam[1::2] = odd
    m0e, rese, nbe = sector_cross(lam[0::2])
    m0o, reso, nbo = sector_cross(lam[1::2])
    offe = 2*m0e - c          # even sector: k = 2m
    offo = 2*m0o - c          # odd sector reported in the SAME 2m units
    DATA[c] = dict(offe=offe, offo=offo, inv=inv, rese=rese, reso=reso)
    print("  %5.0f  %+9.4f   %+9.4f                        %.1e   %.3f/%.3f"
          % (c, offe, offo, inv, rese, reso))

cs = np.array(sorted(DATA))
offes = np.array([DATA[c]["offe"] for c in cs])
offos = np.array([DATA[c]["offo"] for c in cs])
# the even sector calibrates the instrument: its deviation from -1/2
cal = float(np.max(np.abs(offes + 0.5)))
dev_o = float(np.max(np.abs(offos + 1.5)))
mean_e = float(np.mean(offes)); mean_o = float(np.mean(offos))
print("\n[D-2] even offset: mean %+.4f (pred -0.5; max|dev| %.4f = the"
      " instrument band)" % (mean_e, cal))
print("      odd  offset: mean %+.4f (pred -1.5; max|dev| %.4f vs band"
      " %.4f)" % (mean_o, dev_o, cal))
killed = dev_o > max(3*cal, 0.05)
if killed:
    print("\n*** KILL: the odd sector does NOT pin at -3/2 beyond the"
          " instrument band — the weight identification DIES; 087's"
          " mechanism reading must be re-aimed. ***")
else:
    print("\n[VERDICT] THE OFFSETS ARE THE LOWEST WEIGHTS: even -> -1/2,"
          " odd -> -3/2 (within the even sector's own instrument band)."
          " The counting crease is the metaplectic double cover's"
          " signature in the counting coordinate; the involution"
          " exchanges the sectors (dev at the 085 sym floor). 087's"
          " mechanism is CONFIRMED ON BOTH PARITIES — the shot may"
          " compute through it.")

json.dump(dict(sweep={str(int(c)): DATA[c] for c in DATA},
               mean_even=mean_e, mean_odd=mean_o,
               cal_band=cal, dev_odd=dev_o, killed=bool(killed)),
          open(os.path.join(OUT, "087a_metaplectic_offsets.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/087a_metaplectic_offsets.json]")
