"""
309: the one-line payment, with the involution as the line.  2026-09-11

Target: `RiemannHypothesis/Target.lean`

  OneLinePayment := forall x > 1, exists d,
      (forall g, IsWindow x g -> weilForm x g < 0 -> exists t, g = t * d)
      and 0 <= weilForm x d

and `stability_of_one_line_payment : OneLinePayment -> StabilityHypothesis` is PROVED.
Tom's steer (2026-09-11): "RH is just close to right never exactly right -- remember the
involution for the solution."  So: not manifest positivity (refuted twice, receipts 307/308)
but ONE negative direction, and that direction is the involution's own mode.

The Weil form is quadratic, so on a finite even window basis it is a symmetric matrix
  A(x) = 2 m m^T + K - 2 P
  m_i   = M0(phi_i) = int phi_i(w) e^{-w/2} dw            (the pole / mirror leg)
  K_ij  = (1/pi) int_0^TAUMAX phihat_i(tau) phihat_j(tau) k(tau) dtau
  P_ij  = sum_{n<=x} Lambda(n) n^{-1/2} int phi_i(w) phi_j(w+log n) dw

Basis: phi_j(w) = b(w) cos(j pi w / L), b the mollifier bump on [-L,L], L = log(x)/2.
All even, smooth, supported in [-L,L]: genuine windows.

Measured:
 (a) n_neg(A) -- the number of negative directions.  One-relation law <=> n_neg <= 1.
 (b) the negative eigenvector d, and its alignment |cos| with the mirror leg m
     (proof.md: "the ghost aligns with the mirror charge", measured 0.9955 -> 0.9991).
 (c) the payment: the form's value on the mirror leg direction, and on d.
 (d) basis-depth stability N = 4,6,8,10,12 and windows x = 2,3,5,11,21.
 (e) the same with the rank-one pole term REMOVED (A - 2mm^T), to confirm the pole is
     what pays: n_neg should be 1 both ways, with the payment carried by 2mm^T.

Outputs: _out/309_one_line_payment_involution_mode.jsonl
"""

import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25

OUT = "_out/309_one_line_payment_involution_mode.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple, np.ndarray)): return [_san(y) for y in list(v)]
    if isinstance(v, (bool, np.bool_)): return bool(v)
    if isinstance(v, (int, float, str, np.integer, np.floating)):
        return int(v) if isinstance(v, np.integer) else (float(v) if isinstance(v, np.floating) else v)
    if v is None: return None
    try:
        if v in ZZ: return int(v)
    except Exception: pass
    try: return float(v)
    except Exception: return str(v)
def row(d):
    fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

LOGPI = float(np.log(np.pi))
def archK_vec(taus):
    return np.array([float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI for t in taus])

def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0

NW = 3001          # w-grid points
NT = 6001          # tau-grid points
TAUMAX = 300.0

print("ETA ~1-2 min (numpy quadrature; 5 windows x 5 basis depths).")
taus = np.linspace(1e-9, TAUMAX, NT)
kvals = archK_vec(taus)
print("  archKernel grid built (%d points); k(0)=%.6f  k(max)=%.6f"
      % (NT, kvals[0], kvals[-1]))

for x in [2.0, 3.0, 5.0, 11.0, 21.0]:
    L = float(np.log(x) / 2)
    w = np.linspace(-L, L, NW)
    dw = w[1] - w[0]
    with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
        r = (w / L) ** 2
        b = np.where(r < 1.0, np.exp(1.0 - 1.0 / np.maximum(1.0 - r, 1e-300)), 0.0)
    b[0] = 0.0; b[-1] = 0.0
    COSW = np.cos(np.outer(taus, w))                      # (NT, NW)
    print("\nx = %s  L = %.6f" % (x, L))
    for N in [4, 6, 8, 10, 12]:
        PHI = np.array([b * np.cos(j * np.pi * w / L) for j in range(N)])   # (N, NW)
        # pole leg
        m = PHI @ (np.exp(-w / 2) * dw)
        # phihat on the tau grid
        PH = (COSW @ (PHI.T * dw))                        # (NT, N)
        # K
        Wt = kvals * (taus[1] - taus[0]) / np.pi
        K = (PH * Wt[:, None]).T @ PH
        # P (prime comb overlaps), shifted-argument evaluation by interpolation
        P = np.zeros((N, N))
        for n in range(2, int(np.floor(x)) + 1):
            lam = vonmangoldt(n)
            if lam == 0.0: continue
            t = float(np.log(n))
            SH = np.array([np.interp(w + t, w, PHI[i], left=0.0, right=0.0) for i in range(N)])
            P += (lam / np.sqrt(n)) * (PHI @ (SH.T * dw))
        P = 0.5 * (P + P.T)
        A = 2 * np.outer(m, m) + K - 2 * P
        A = 0.5 * (A + A.T)
        ev, V = np.linalg.eigh(A)
        nneg = int((ev < 0).sum())
        # the negative direction and its alignment with the mirror leg
        if nneg >= 1:
            d = V[:, 0]
            align = abs(float(d @ m)) / (np.linalg.norm(d) * np.linalg.norm(m))
            payd = float(d @ A @ d) / float(d @ d)
        else:
            d = None; align = None; payd = None
        paym = float(m @ A @ m) / float(m @ m)
        # with the pole term removed
        A0 = K - 2 * P
        ev0 = np.linalg.eigvalsh(0.5 * (A0 + A0.T))
        nneg0 = int((ev0 < 0).sum())
        print("   N=%-3d n_neg=%-2d  lam_min=%-13.6e lam_2=%-13.6e  align(d,m)=%-9s"
              "  W(d)=%-12s W(m)=%-12s  n_neg(no pole)=%d"
              % (N, nneg, ev[0], ev[1] if N > 1 else float('nan'),
                 ("%.6f" % align) if align is not None else "-",
                 ("%.4e" % payd) if payd is not None else "-",
                 "%.4e" % paym, nneg0))
        row({"part": "scan", "x": x, "N": N, "n_neg": nneg,
             "lam_min": float(ev[0]), "lam_2": float(ev[1]),
             "align_d_m": align, "W_on_d": payd, "W_on_m": paym,
             "n_neg_no_pole": nneg0,
             "eigs": [float(e) for e in ev],
             "one_relation": bool(nneg <= 1), "payment_nonneg": bool(paym >= 0)})

fh.close()
print("\nwrote", OUT)
