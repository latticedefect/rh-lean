"""
310d: push the payment legs up in x, with a precision guard.  2026-09-11

Continues 310c (exact k(tau) at Gauss-Legendre nodes; x = 7 restored).  The margin was
shrinking with x, so the question is whether it stays positive.  The obstacle is that
weilForm is a cancellation of O(log x) terms down to a small residue, so double precision
runs out at some x.  Reported per row:

    cancel = |pole| / |weilForm|      -- the cancellation depth
    guard  = cancel * 2.2e-16         -- the relative precision left in weilForm

A row is trustworthy only while guard << 1.  Rows are flagged.

Measured: n_neg(A0) (strictly negative count), lam_2(A0) (the near-kernel),
|cos(d,m)|, the payment margin d'A0d + 2(d.m)^2, lam_min(A), Parseval, weilForm(bump).

Outputs: _out/310d_increment_x_with_precision_guard.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25
OUT = "_out/310d_increment_x_with_precision_guard.jsonl"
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

XS = [41.0, 101.0, 251.0, 501.0, 1009.0, 2003.0]
say("%-7s %-4s %-8s %-14s %-13s %-13s %-11s %-9s %-15s %-10s %-8s" %
    ("x", "N", "n_neg", "lam_2(A0)", "|cos(d,m)|", "margin", "lam_min(A)",
     "parseval", "weilForm", "cancel", "guard"))
for x in XS:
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
        pars = max(abs(float(np.sum(PH[:, j] ** 2 * UU) / np.pi)
                       - float((PHI[j] * wtw) @ PHI[j])) /
                   abs(float((PHI[j] * wtw) @ PHI[j])) for j in range(N))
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
        A = A0 + 2 * np.outer(m, m)
        e0, V0 = np.linalg.eigh(A0)
        eA = np.linalg.eigvalsh(0.5 * (A + A.T))
        d = V0[:, 0]; dn = float(d @ d)
        al = abs(float(d @ m)) / (np.sqrt(dn) * np.linalg.norm(m))
        marg = float(d @ A0 @ d) / dn + 2 * float(d @ m) ** 2 / dn
        wf = float(A[0, 0]); pole = 2 * float(m[0]) ** 2
        cancel = abs(pole / wf) if wf != 0 else float('inf')
        guard = cancel * 2.2e-16
        say("%-7.0f %-4d %-8d %-14.4e %-13.9f %-13.5e %-11.3e %-9.1e %-15.8e %-10.2e %-8.1e%s"
            % (x, N, int((e0 < 0).sum()), e0[1], al, marg, eA[0], pars, wf,
               cancel, guard, "  <-- UNRELIABLE" if guard > 1e-2 else ""))
        row({"part": "scan", "x": x, "N": N, "n_neg_A0": int((e0 < 0).sum()),
             "lam_min_A0": float(e0[0]), "lam_2_A0": float(e0[1]), "align_d_m": al,
             "margin": marg, "covers": bool(marg >= 0), "lam_min_A": float(eA[0]),
             "parseval_max_rel": pars, "weilForm_bump": wf, "pole": pole,
             "cancel_depth": cancel, "precision_guard": guard,
             "reliable": bool(guard <= 1e-2),
             "n_comb_terms": len(terms)})
fh.close()
say("\nwrote " + OUT)
