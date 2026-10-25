#!/usr/bin/env sage
# =============================================================================
# 074b: THE PINCH TEST, AUDITED — the 074 Part-B instrument flaw caught
# and fixed (the 019/020 degeneracy class, recurring): at verified-height
# windows bottom(Q) ~ 1e-14 is a NEAR-DEGENERATE null subspace, so a
# single eigenvector's s-ratios are direction noise (074's s2 = 105 ->
# 438 -> 234 volatility was the symptom). The honest objects:
#
#   (i) THE FLOOR (full-class worst case, certificate-conservative):
#       mu_min(lam) = min_v (vGv)/(vK2v) = 1/lammax of the pencil
#       K2 v = mu G v on the whole class. REGISTERED PREDICTION P-F:
#       on the COMOVING class (fixed spectral cap NUMAX) the floor is
#       LAM-INDEPENDENT — because vHv/vGv = ||phi'||^2/||phi||^2 is
#       bounded by the class's frequency content (trig cap NUMAX + the
#       1/2 dressing + the bump's own H1/L2 constant ~ c_b/ell^2 -> 0),
#       uniformly in the window. If P-F holds: NO PINCH IS POSSIBLE on
#       a comoving family — the safe-q window (1, q_c] is set by the
#       SPECTRAL CAP alone: q_c - 1 ~ exp(3*mu_min) - 1 ~ 6/nu_c^2.
#       The transport's cost is PER-HEIGHT, not per-window: 074's
#       "polynomial pinch" verdict is predicted to be direction-wander,
#       superseded by the floor.
#   (ii) THE BINDING-SUBSPACE version (certificate-relevant): the same
#       pencil restricted to the near-null subspace V_r of the zero-side
#       Gram Q (bottom r eigvecs), r SWEPT in {3, 6, 10} (the 065b
#       discipline: sweep the arbitrary cut, report stability). V_r-
#       restricted mu_min >= the floor always; how much better it is
#       measures the binding directions' frequency content.
#
# YIELD IF P-F CONFIRMS: hypothesis (c) on comoving classes needs
# certificates only on a FIXED q-interval per spectral reach, schedule
# q(nu) - 1 ~ 6/nu^2; the q-member's own alias towers sit at height
# ~ 2 pi/(q-1) >> the safe reach ~ (q-1)^{-1/2} — the artifacts live far
# above what the rung certifies. The 075 compression build inherits:
# certify at fixed q, reach nu ~ sqrt(6/(q-1)) — gamma_1 = 14.13 is
# inside the first rung's window already at q = 1.02 (nu ~ 17).
# =============================================================================
import numpy as np
from numpy.fft import rfft, irfft
import json, os
import scipy.linalg as sla

OUT = os.path.join(os.path.dirname(__file__), "_out")
GLN, GLW = np.polynomial.legendre.leggauss(12)
NUMAX = 18.0

print("="*74)
print("074b: THE PINCH PENCIL — floor + binding-subspace, degeneracy-honest")
print("="*74)

def modes_on(yv, l, K):
    t = yv/l
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, K+1):
        out.append(bu*np.cos(k*np.pi*yv/l))
        out.append(bu*np.sin(k*np.pi*yv/l))
    return np.array(out)

def modes_deriv_dressed(yv, l, K):
    t = yv/l
    inside = np.abs(t) < 1.0
    om2 = np.maximum(1.0 - t*t, 1e-300)
    bu = np.where(inside, np.exp(1.0 - 1.0/om2), 0.0)
    with np.errstate(invalid='ignore', divide='ignore'):
        dbu = np.where(inside, bu*(-2.0*t/l)/(om2*om2), 0.0)
    rows_m, rows_dm = [bu], [dbu]
    for k in range(1, K+1):
        w = k*np.pi/l
        c, s = np.cos(w*yv), np.sin(w*yv)
        rows_m += [bu*c, bu*s]
        rows_dm += [dbu*c - bu*w*s, dbu*s + bu*w*c]
    m = np.array(rows_m); dm = np.array(rows_dm)
    eh = np.exp(0.5*yv)[None, :]
    return (dm + 0.5*m)*eh

# rail: the bump's own H1/L2 constant (the ell-suppressed correction)
yt = np.linspace(-1, 1, 40001); dt = yt[1]-yt[0]
om2t = np.maximum(1-yt*yt, 1e-300)
but = np.where(np.abs(yt) < 1, np.exp(1-1/om2t), 0.0)
with np.errstate(invalid='ignore', divide='ignore'):
    dbut = np.where(np.abs(yt) < 1, but*(-2*yt)/(om2t*om2t), 0.0)
c_b = float(np.sum(dbut*dbut)*dt/(np.sum(but*but)*dt))
print("\n[rail] bump H1/L2 constant c_b = %.3f  (enters as c_b/ell^2 -> 0)" % c_b)
print("   heuristic cap bound: lammax(H,G) <~ (NUMAX + 1/2)^2 + c_b/ell^2;")
print("   pencil lammax(K2,G) <~ half of that minus 1/8.")

zeros = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))),
                 dtype=float)[:100]
RES = {}
print("\n   lam^2    K  dim   pencil lammax(K2,G)   mu_min=1/lmax   "
      "q_floor-1   | subspace mu_min (r=3/6/10)        q_sub-1(r=6)")
for l2 in (6.5, 25.0, 100.0, 400.0, 2500.0, 10000.0):
    l = float(np.log(np.sqrt(l2)))
    K = max(2, int(np.floor(NUMAX*l/np.pi)))
    NGc = 12001
    yv = np.linspace(-l, l, NGc); dyv = yv[1]-yv[0]
    Mg = modes_on(yv, l, K)*np.exp(0.5*yv)[None, :]
    Mgd = modes_deriv_dressed(yv, l, K)
    wt = np.full(NGc, dyv); wt[0] = wt[-1] = dyv/2
    G = (Mg*wt) @ Mg.T;  G = (G+G.T)/2
    H = (Mgd*wt) @ Mgd.T; H = (H+H.T)/2
    K2 = H/2.0 - G/8.0
    NM = 2*K+1
    # --- the full-class pencil, computed in G's well-conditioned frame ----
    eg, Ug = np.linalg.eigh(G)
    keep = eg > max(1e-12*eg[-1], 1e-300)
    W = Ug[:, keep]/np.sqrt(eg[keep])[None, :]      # G^{-1/2} on the kept frame
    P = W.T @ K2 @ W; P = (P+P.T)/2
    evP = np.linalg.eigvalsh(P)
    lmaxP = float(evP[-1])
    mu_full = 1.0/lmaxP
    qf1 = float(np.expm1(3.0*mu_full))
    # --- the zero-Gram and its near-null subspace --------------------------
    om = float(zeros.max()) + NUMAX + 4.0
    NPy = max(8, int(np.ceil(2*l*om/np.pi)))
    ey = np.linspace(-l, l, NPy+1)
    my = (ey[1:]+ey[:-1])/2; hy = (ey[1:]-ey[:-1])/2
    yn = (my[:, None] + hy[:, None]*GLN[None, :]).ravel()
    wy = (hy[:, None]*GLW[None, :]).ravel()
    Mn = modes_on(yn, l, K)
    base = wy*np.exp(0.5*yn)
    Vre = Mn @ (base[:, None]*np.cos(np.outer(yn, zeros)))
    Vim = Mn @ (base[:, None]*np.sin(np.outer(yn, zeros)))
    Q = 2.0*(Vre @ Vre.T + Vim @ Vim.T); Q = (Q+Q.T)/2
    evQ, vecQ = np.linalg.eigh(Q)
    subs = {}
    for r in (3, 6, 10):
        rr = min(r, NM)
        V = vecQ[:, :rr]
        GV = V.T @ G @ V; KV = V.T @ K2 @ V
        GV = (GV+GV.T)/2; KV = (KV+KV.T)/2
        # mu over the subspace: min vGV v / vKV v (KV may be indefinite:
        # directions with vKVv <= 0 have NO pinch — exclude via pencil on
        # the KV-positive part)
        ek, Uk = np.linalg.eigh(KV)
        pos = ek > max(1e-12*abs(ek).max(), 1e-300)
        if pos.sum() == 0:
            subs[r] = float('inf'); continue
        Wk = Uk[:, pos]/np.sqrt(ek[pos])[None, :]
        PP = Wk.T @ GV @ Wk; PP = (PP+PP.T)/2
        subs[r] = float(np.linalg.eigvalsh(PP)[0])   # min vGv/vK2v on V_r
    qs1 = float(np.expm1(3.0*subs[6])) if np.isfinite(subs[6]) else float('inf')
    RES[l2] = dict(K=K, dim=NM, lmax_pencil=lmaxP, mu_full=mu_full,
                   qfloor_minus1=qf1, mu_sub3=subs[3], mu_sub6=subs[6],
                   mu_sub10=subs[10], qsub6_minus1=qs1,
                   capbound=float(((NUMAX+0.5)**2 + c_b/l**2)/2 - 0.125))
    print("   %7.1f  %2d  %3d        %8.2f          %.5f      %.5f    |"
          "  %.4f / %.4f / %.4f        %.4f"
          % (l2, K, NM, lmaxP, mu_full, qf1, subs[3], subs[6], subs[10], qs1))

l2s = sorted(RES)
floors = np.array([RES[t]["qfloor_minus1"] for t in l2s])
caps = np.array([RES[t]["lmax_pencil"] for t in l2s])
capb = np.array([RES[t]["capbound"] for t in l2s])
print("\n   cap-bound check: pencil lammax vs heuristic (NUMAX+.5)^2/2 - 1/8 + c_b/2ell^2:")
for t, cp, cb in zip(l2s, caps, capb):
    print("     lam^2=%-7.1f  measured %8.2f   heuristic %8.2f   ratio %.3f"
          % (t, cp, cb, cp/cb))
spread = float(floors.max()/floors.min())
print("\n   THE FLOOR: q_floor - 1 in [%.5f, %.5f]  (spread x%.2f over"
      " lam^2 = 6.5 .. 10^4)" % (floors.min(), floors.max(), spread))
if spread < 3.0:
    print("   => P-F CONFIRMED: the floor is lam-stable — NO PINCH on the"
          " comoving class;")
    print("      the safe-q window is set by the SPECTRAL CAP alone. 074's")
    print("      'polynomial pinch' verdict is SUPERSEDED (it was direction")
    print("      noise inside the degenerate null space — the 019/020 class).")
    print("      Transport cost is PER-HEIGHT: q(nu) - 1 ~ 6/nu^2; the alias")
    print("      towers (2 pi/(q-1)) sit far above the safe reach"
          " ((q-1)^{-1/2}).")
else:
    print("   => P-F NOT met at x%.2f — read the trend; the floor moves."
          % spread)

json.dump({str(k): v for k, v in RES.items()},
          open(os.path.join(OUT, "074b_pinch_pencil.json"), "w"),
          indent=1, default=float)
print("\n[JSON -> _out/074b_pinch_pencil.json]")
