"""
310f: does A0 collapse to rank one along the mirror leg as x grows?  2026-09-11

310e's cond column (lam_max/|lam_min|) FALLS with x -- 3.75e-07 at x = 2003 -- so with
lam_min ~ -30 every other eigenvalue of A0 is below ~1e-5.  That is not ill-conditioning;
it is rank-one collapse along m.  If A0 -> -c * mhat mhat^T, then

    A = A0 + 2 m m^T  is PSD  <=>  2|m|^2 >= c,

a SINGLE scalar inequality -- exactly the payment lemma's ideal case, with the negative set
equal to R.m rather than merely contained in it.

Measured per (x, N):
  lam_min(A0), lam_max(A0), ratio                       -- the spectral spread
  tail = sqrt(sum_{k>=2} lam_k^2) / |lam_1|             -- relative rank-one residual
  ||A0 - lam_1 v1 v1^T||_F / ||A0||_F                   -- same thing, Frobenius
  |cos(v1, m)|                                          -- is the rank-one direction m?
  c = -lam_min,  2|m|^2,  and the scalar margin 2|m|^2 - c
  the payment margin from 310d/e for comparison

Outputs: _out/310f_rank_one_collapse_of_A0.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25
OUT = "_out/310f_rank_one_collapse_of_A0.jsonl"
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
def k_exact_vec(ts):
    return np.array([float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI for t in ts])
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0
def gl_on(a, b, n):
    q, r = np.polynomial.legendre.leggauss(n)
    return 0.5 * (b - a) * q + 0.5 * (b + a), 0.5 * (b - a) * r

say("%-7s %-4s %-13s %-12s %-11s %-11s %-13s %-13s %-13s %-13s" %
    ("x", "N", "lam_min(A0)", "lam_max(A0)", "ratio", "|cos(v1,m)|",
     "tail/|lam1|", "c=-lam_min", "2|m|^2", "2|m|^2 - c"))
for x in [5.0, 11.0, 41.0, 101.0, 251.0, 501.0, 1009.0, 2003.0, 5003.0]:
    L = float(np.log(x) / 2)
    def bump(v):
        v = np.asarray(v, dtype=float); out = np.zeros_like(v)
        msk = np.abs(v) < L
        out[msk] = np.exp(1.0 - 1.0 / (1.0 - (v[msk] / L) ** 2))
        return out
    def phi(j, v): return bump(v) * np.cos(j * np.pi * np.asarray(v, dtype=float) / L)
    ndw, wtw = gl_on(-L, L, 3000)
    TMAX = max(600.0, 60.0 * np.pi / L)
    t1, u1 = gl_on(1e-12, 80.0, 3000); t2, u2 = gl_on(80.0, TMAX, 3000)
    TT = np.concatenate([t1, t2]); UU = np.concatenate([u1, u2])
    KT = k_exact_vec(TT)
    ndp, wtp = gl_on(-1.0, 1.0, 2000)
    terms = [(n, vonmangoldt(n)) for n in range(2, int(np.floor(x)) + 1)
             if vonmangoldt(n) != 0.0]
    for N in [8, 12, 16]:
        PHI = np.array([phi(j, ndw) for j in range(N)])
        m = PHI @ (wtw * np.exp(-ndw / 2))
        PH = np.cos(np.outer(TT, ndw)) @ (PHI.T * wtw[:, None])
        K = (PH * (KT * UU / np.pi)[:, None]).T @ PH
        P = np.zeros((N, N))
        for n, lam in terms:
            t = float(np.log(n)); lo, hi = max(-L, -L - t), min(L, L - t)
            if hi <= lo: continue
            nd = 0.5 * (hi - lo) * ndp + 0.5 * (hi + lo)
            wt = 0.5 * (hi - lo) * wtp
            Fa = np.array([phi(i, nd) for i in range(N)])
            Fb = np.array([phi(j, nd + t) for j in range(N)])
            P += (lam / np.sqrt(n)) * ((Fa * wt) @ Fb.T)
        P = 0.5 * (P + P.T)
        A0 = 0.5 * ((K - 2 * P) + (K - 2 * P).T)
        e, V = np.linalg.eigh(A0)
        lam1 = e[0]; v1 = V[:, 0]
        rest = e[1:]
        tail = float(np.sqrt(np.sum(rest ** 2)) / abs(lam1))
        R1 = A0 - lam1 * np.outer(v1, v1)
        frob = float(np.linalg.norm(R1) / np.linalg.norm(A0))
        al = abs(float(v1 @ m)) / (np.linalg.norm(v1) * np.linalg.norm(m))
        c = -lam1
        twom = 2 * float(m @ m)
        say("%-7.0f %-4d %-13.6e %-12.5e %-11.3e %-11.9f %-13.4e %-13.8e %-13.8e %-13.5e"
            % (x, N, lam1, e[-1], abs(e[-1] / lam1), al, tail, c, twom, twom - c))
        row({"part": "rank1", "x": x, "N": N, "lam_min": float(lam1),
             "lam_max": float(e[-1]), "ratio": float(abs(e[-1] / lam1)),
             "align_v1_m": al, "tail_rel": tail, "frob_rel": frob,
             "c": float(c), "two_m_norm2": twom, "scalar_margin": float(twom - c),
             "scalar_margin_pos": bool(twom - c > 0),
             "eigs": [float(z) for z in e]})
fh.close()
say("\nwrote " + OUT)
