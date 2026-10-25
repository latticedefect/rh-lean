"""
309d: the payment lemma with the mirror as the line -- clean quadrature.  2026-09-11

309's negative eigenvalue was a tau-endpoint quadrature artifact (309c: Parseval 8.2e-4 ->
1.6e-10 after Simpson weights; n_neg(A) 1 -> 0).  The object script 95's Theorem 1 measures
is NOT A but A MINUS the rank-one pole.  proof.md's payment lemma (ClassicalRH/Confluence/
CloseTarget.lean, kernel-proved):

  if the negative set of a symmetric A0 is confined to the line R.d, and the rank-one
  payment covers the line (d^T A0 d + c (d.m)^2 >= 0), then A0 + c m m^T is PSD.

Here A0 = K - 2P (archimedean + prime comb, pole removed), the payment is 2 m m^T with
m the pole/mirror leg, and Tom's steer is that the line d IS the involution's mode.

Measured, per window x and basis depth N:
  n_neg(A0), lam_min(A0), lam_2(A0)          -- the one-relation law
  d = lowest eigenvector of A0
  |cos(d, m)|                                -- is the ghost the mirror mode?
  d^T A0 d  and  2 (d.m)^2                   -- the payment inequality, term by term
  lam_min(A0 + 2 m m^T) = lam_min(A)         -- does the payment close it?
  Parseval rel err                           -- quadrature guard, every run

Outputs: _out/309d_payment_lemma_mirror_line.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 20
OUT = "_out/309d_payment_lemma_mirror_line.jsonl"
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
def say(s): print(s, flush=True)

LOGPI = float(np.log(np.pi))
kg = np.concatenate([np.linspace(1e-9, 50.0, 1200), np.geomspace(50.0, 1.0e4, 900)[1:]])
kv_ref = np.array([float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI for t in kg])
def kfun(t): return np.interp(t, kg, kv_ref)
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0
def simpson_w(n, h):
    v = np.ones(n); v[1:-1:2] = 4.0; v[2:-1:2] = 2.0; return v * h / 3.0

say("%-6s %-4s %-11s %-14s %-14s %-11s %-15s %-15s %-13s %-9s" %
    ("x", "N", "n_neg(A0)", "lam_min(A0)", "lam_2(A0)", "|cos(d,m)|",
     "d'A0d", "2(d.m)^2", "lam_min(A)", "parseval"))
for x in [2.0, 3.0, 5.0, 11.0, 21.0, 41.0]:
    L = float(np.log(x) / 2)
    NW = 8001
    w = np.linspace(-L, L, NW); hw = w[1] - w[0]; sw = simpson_w(NW, hw)
    with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
        r = (w / L) ** 2
        b = np.where(r < 1.0, np.exp(1.0 - 1.0 / np.maximum(1.0 - r, 1e-300)), 0.0)
    b[0] = 0.0; b[-1] = 0.0
    TMAX = max(600.0, 40.0 * np.pi / L)
    NT = 60001
    TG = np.linspace(1e-9, TMAX, NT); ht = TG[1] - TG[0]
    dT = simpson_w(NT, ht); KT = kfun(TG)
    for N in [6, 8, 10, 12]:
        PHI = np.array([b * np.cos(j * np.pi * w / L) for j in range(N)])
        m = PHI @ (np.exp(-w / 2) * sw)
        PHIw = PHI.T * sw[:, None]
        PH = np.empty((NT, N))
        for a in range(0, NT, 4000):
            e = min(a + 4000, NT)
            PH[a:e] = np.cos(np.outer(TG[a:e], w)) @ PHIw
        pars = max(abs(float(np.sum(PH[:, j] ** 2 * dT) / np.pi)
                       - float(np.sum(PHI[j] ** 2 * sw))) /
                   abs(float(np.sum(PHI[j] ** 2 * sw))) for j in range(N))
        K = (PH * (KT * dT / np.pi)[:, None]).T @ PH
        P = np.zeros((N, N))
        for n in range(2, int(np.floor(x)) + 1):
            lam = vonmangoldt(n)
            if lam == 0.0: continue
            t = float(np.log(n))
            SH = np.array([np.interp(w + t, w, PHI[i], left=0.0, right=0.0) for i in range(N)])
            P += (lam / np.sqrt(n)) * (PHI @ (SH.T * sw[:, None]))
        P = 0.5 * (P + P.T)
        A0 = 0.5 * ((K - 2 * P) + (K - 2 * P).T)
        A = A0 + 2 * np.outer(m, m)
        e0, V0 = np.linalg.eigh(A0)
        eA = np.linalg.eigvalsh(0.5 * (A + A.T))
        d = V0[:, 0]
        al = abs(float(d @ m)) / (np.linalg.norm(d) * np.linalg.norm(m))
        dA0d = float(d @ A0 @ d) / float(d @ d)
        pay = 2 * float(d @ m) ** 2 / float(d @ d)
        say("%-6.1f %-4d %-11d %-14.6e %-14.6e %-11.7f %-15.7e %-15.7e %-13.6e %-9.1e"
            % (x, N, int((e0 < 0).sum()), e0[0], e0[1], al, dA0d, pay, eA[0], pars))
        row({"part": "scan", "x": x, "N": N, "n_neg_A0": int((e0 < 0).sum()),
             "lam_min_A0": float(e0[0]), "lam_2_A0": float(e0[1]),
             "align_d_m": al, "dA0d": dA0d, "payment": pay,
             "payment_covers": bool(dA0d + pay >= 0),
             "lam_min_A": float(eA[0]), "A_psd": bool(eA[0] >= 0),
             "parseval_max_rel": pars, "one_relation": bool(int((e0 < 0).sum()) <= 1)})
fh.close()
say("\nwrote " + OUT)
