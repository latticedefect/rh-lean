"""
309b: is receipt 309's negative direction real, or is my matrix assembly wrong?
2026-09-11.

309 reported lam_min(A) < 0 at x = 2 with A_00 > 0, i.e. a WINDOW with weilForm < 0.
That would refute RH, so it is my bug until shown otherwise.  Test: take 309's
lam_min eigenvector, build g = sum c_j phi_j explicitly, and evaluate weilForm on it
by the INDEPENDENT integrator of receipts 307/307b/308 (Sage numerical_integral,
different code path from 309's numpy quadrature).  Compare with c^T A c.

Checks:
 (1) A_00 against 307's bump value (known: +0.0033219973 at x = 2).
 (2) c^T A c (numpy) vs weilForm(g) (Sage quadrature) on the lam_min eigenvector.
 (3) the three terms of weilForm(g) separately, both ways.
 (4) TAUMAX sensitivity of the K block for the HIGH basis modes (the suspected leak:
     k(tau) ~ log(tau/2) > 0 grows, and phihat_j peaks at tau ~ j*pi/L, so a fixed
     TAUMAX discards positive mass that grows with j).

Outputs: _out/309b_validate_form_matrix_on_negative_direction.jsonl
"""

import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25

OUT = "_out/309b_validate_form_matrix_on_negative_direction.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple, np.ndarray)): return [_san(y) for y in list(v)]
    if isinstance(v, (bool, np.bool_)): return bool(v)
    if isinstance(v, np.integer): return int(v)
    if isinstance(v, np.floating): return float(v)
    if isinstance(v, (int, float, str)) or v is None: return v
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()

LOGPI = float(np.log(np.pi))
def kf(t): return float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0

x = 2.0
L = float(np.log(x) / 2)
N = 6
NW, NT = 3001, 6001

# ---------------- rebuild 309's matrix, but with a TAUMAX sweep on the K block
w = np.linspace(-L, L, NW); dw = w[1] - w[0]
with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
    r = (w / L) ** 2
    b = np.where(r < 1.0, np.exp(1.0 - 1.0 / np.maximum(1.0 - r, 1e-300)), 0.0)
b[0] = 0.0; b[-1] = 0.0
PHI = np.array([b * np.cos(j * np.pi * w / L) for j in range(N)])
m = PHI @ (np.exp(-w / 2) * dw)

print("(4) TAUMAX sensitivity of the K block  (L = %.6f, basis peaks at j*pi/L = j*%.3f)"
      % (L, np.pi / L))
print("    %-9s %-16s %-16s %-16s %-8s" % ("TAUMAX", "K_00", "K_55", "lam_min(A)", "n_neg"))
res = {}
for TM in [300.0, 1000.0, 3000.0, 10000.0, 30000.0]:
    taus = np.linspace(1e-9, TM, NT); dt = taus[1] - taus[0]
    kv = np.array([kf(t) for t in taus])
    PH = (np.cos(np.outer(taus, w)) @ (PHI.T * dw))
    K = (PH * (kv * dt / np.pi)[:, None]).T @ PH
    P = np.zeros((N, N))
    for n in range(2, int(np.floor(x)) + 1):
        lam = vonmangoldt(n)
        if lam == 0.0: continue
        t = float(np.log(n))
        SH = np.array([np.interp(w + t, w, PHI[i], left=0.0, right=0.0) for i in range(N)])
        P += (lam / np.sqrt(n)) * (PHI @ (SH.T * dw))
    A = 2 * np.outer(m, m) + K - 2 * 0.5 * (P + P.T)
    A = 0.5 * (A + A.T)
    ev, V = np.linalg.eigh(A)
    res[TM] = (A, ev, V)
    print("    %-9s %-16.10f %-16.10f %-16.6e %-8d"
          % (TM, K[0, 0], K[N-1, N-1], ev[0], int((ev < 0).sum())))
    row({"part": "taumax", "TAUMAX": TM, "K00": float(K[0,0]), "Klast": float(K[N-1,N-1]),
         "lam_min": float(ev[0]), "n_neg": int((ev < 0).sum()),
         "A00": float(A[0,0]), "eigs": [float(e) for e in ev]})

# --------------------------------- (1)(2)(3) independent evaluation on the eigenvector
TM = 30000.0
A, ev, V = res[TM]
c = V[:, 0]
print("\n(1) A_00 = %.10f   (307's bump weilForm at x=2: 0.0033219973)" % A[0, 0])
row({"part": "A00_check", "A00": float(A[0,0]), "ref_307": 0.0033219973})

def gfun(wv):
    wv = float(wv)
    if abs(wv) >= L: return 0.0
    bb = float(exp(1 - 1 / (1 - (wv / L) ** 2)))
    return float(sum(c[j] * bb * cos(j * pi * wv / L) for j in range(N)))

def integ(f, a, bnd): return numerical_integral(f, a, bnd, max_points=800)[0]
M0g = integ(lambda v: gfun(v) * exp(-v / 2), -L, L)
def ghat(tau): return integ(lambda v: gfun(v) * cos(tau * v), -L, L)
arch_direct = (1 / float(pi)) * integ(lambda t: ghat(t) ** 2 * kf(t), 1e-9, 4000.0)
def autoc(t):
    lo, hi = max(-L, -L - t), min(L, L - t)
    return 0.0 if hi <= lo else integ(lambda v: gfun(v) * gfun(v + t), lo, hi)
comb = sum(vonmangoldt(n) / float(sqrt(n)) * autoc(float(log(n)))
           for n in range(2, int(floor(x)) + 1) if vonmangoldt(n) != 0.0)
W_direct = 2 * M0g ** 2 + arch_direct - 2 * comb
W_matrix = float(c @ A @ c)

print("\n(2)(3) on 309's lam_min eigenvector (TAUMAX=%g, N=%d):" % (TM, N))
print("    term            matrix (numpy)        direct (Sage quad)")
print("    2*M0^2          %-20.12f %-20.12f" % (2 * float(c @ np.outer(m, m) @ c), 2 * M0g ** 2))
print("    arch            %-20s %-20.12f" % ("(in A)", arch_direct))
print("    -2*comb         %-20s %-20.12f" % ("(in A)", -2 * comb))
print("    weilForm        %-20.12f %-20.12f" % (W_matrix, W_direct))
print("    difference      %.6e" % (W_matrix - W_direct))
row({"part": "validate", "TAUMAX": TM, "N": N,
     "W_matrix": W_matrix, "W_direct": W_direct,
     "diff": W_matrix - W_direct,
     "pole_matrix": 2 * float(c @ np.outer(m, m) @ c), "pole_direct": 2 * M0g ** 2,
     "arch_direct": arch_direct, "comb_direct": comb,
     "W_direct_nonneg": bool(W_direct >= 0), "c": [float(z) for z in c]})
fh.close()
print("\nwrote", OUT)
