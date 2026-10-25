"""
310g: which quantity actually binds PSD-ness of A?  2026-09-11

310f claimed Weil positivity reduces to the scalar 2|m|^2 >= c.  Stress test:
if A0 = -c mhat mhat^T + R with R mhat = 0, then

    lam_min(A) = min( 2|m|^2 - c , lam_min(R) ).

Measured in ONE run, same assembly, so the three are directly comparable:
    S  = 2|m|^2 - c                 (the scalar margin, ~1e-8 in 310f)
    Rm = lam_min(A0 | m-perp)       (the remainder, ~1e-13 in 310e)
    LA = lam_min(A)                 (the thing that must be >= 0 for Weil positivity)
    plus ||R mhat|| / ||R||         -- does the remainder really annihilate m?
    plus the rank-one residual and |cos(v1,m)| for context.

If LA tracks Rm rather than S, then the binding constraint is the remainder and the
"single scalar inequality" framing of 310f is wrong.

Outputs: _out/310g_which_constraint_binds.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25
OUT = "_out/310g_which_constraint_binds.jsonl"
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
def perp_basis(v):
    n = len(v); M = np.eye(n); M[:, 0] = v
    Q, _ = np.linalg.qr(M); return Q[:, 1:]

say("%-7s %-4s %-14s %-14s %-14s %-12s %-10s %-12s %-10s" %
    ("x", "N", "S=2|m|^2-c", "Rm=lmin(perp)", "LA=lmin(A)", "LA~Rm?", "|R mhat|",
     "rank1 resid", "cos(v1,m)"))
for x in [11.0, 41.0, 101.0, 501.0, 1009.0, 2003.0, 5003.0]:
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
    for N in [8, 12]:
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
        A = A0 + 2 * np.outer(m, m)
        e, V = np.linalg.eigh(A0)
        lam1 = e[0]; v1 = V[:, 0]
        c = -lam1; twom = 2 * float(m @ m)
        S = twom - c
        mh = m / np.linalg.norm(m)
        R = A0 + c * np.outer(mh, mh)          # the remainder after removing -c mhat mhat^T
        Rm = float(np.linalg.norm(R @ mh)) / max(float(np.linalg.norm(R)), 1e-300)
        Qm = perp_basis(mh); Ap = Qm.T @ A0 @ Qm; Ap = 0.5 * (Ap + Ap.T)
        Rmin = float(np.linalg.eigvalsh(Ap)[0])
        LA = float(np.linalg.eigvalsh(0.5 * (A + A.T))[0])
        resid = float(np.sqrt(np.sum(e[1:] ** 2)) / abs(lam1))
        al = abs(float(v1 @ m)) / (np.linalg.norm(v1) * np.linalg.norm(m))
        closer = "Rm" if abs(LA - Rmin) < abs(LA - S) else "S"
        say("%-7.0f %-4d %-14.5e %-14.5e %-14.5e %-12s %-10.2e %-12.2e %-10.8f"
            % (x, N, S, Rmin, LA, closer, Rm, resid, al))
        row({"part": "bind", "x": x, "N": N, "scalar_margin": S,
             "remainder_lmin": Rmin, "lam_min_A": LA, "closer_to": closer,
             "R_annihilates_mhat_rel": Rm, "rank1_resid": resid, "align_v1_m": al,
             "ratio_LA_over_Rm": (LA / Rmin) if Rmin != 0 else None,
             "ratio_LA_over_S": (LA / S) if S != 0 else None})
fh.close()
say("\nwrote " + OUT)
