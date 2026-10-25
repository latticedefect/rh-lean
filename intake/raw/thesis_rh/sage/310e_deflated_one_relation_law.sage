"""
310e: leg (a) in its well-conditioned form -- A0 restricted to the mirror leg's
orthogonal complement.  2026-09-11

310d showed n_neg(A0) tracking BASIS DEPTH (2,4,7 at N=8,12,16) with every extra
eigenvalue at ~1e-13: A0 is numerically singular (cond ~1e14) and the raw count is sign
noise.  But the payment lemma does not need a count -- it needs

        the negative set of A0 is contained in R.d,

equivalently A0 restricted to d-perp is POSITIVE SEMIDEFINITE.  Deflating the dominant
direction removes the cancellation, so this form is well conditioned.

Computed per (x, N), with exact k(tau) at Gauss-Legendre nodes:
  - Q = an orthonormal basis of m-perp (m = the pole/mirror leg), via QR
  - lam_min( Q^T A0 Q )        <- leg (a): should be >= 0
  - the same with d (A0's own lowest eigenvector) in place of m
  - cond(A0) and cond(Q^T A0 Q), to show the deflation conditions the problem
  - the payment margin and |cos(d,m)| carried over for reference

Outputs: _out/310e_deflated_one_relation_law.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25
OUT = "_out/310e_deflated_one_relation_law.jsonl"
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
    n = len(v)
    M = np.eye(n); M[:, 0] = v
    Q, _ = np.linalg.qr(M)
    return Q[:, 1:]            # orthonormal basis of v-perp

say("%-7s %-4s %-16s %-16s %-12s %-11s %-11s %-12s" %
    ("x", "N", "lam_min(A0|m-perp)", "lam_min(A0|d-perp)", "|cos(d,m)|",
     "cond(A0)", "cond(defl)", "margin"))
for x in [5.0, 7.0, 11.0, 41.0, 101.0, 251.0, 501.0, 1009.0, 2003.0]:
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
        e0, V0 = np.linalg.eigh(A0)
        d = V0[:, 0]
        al = abs(float(d @ m)) / np.linalg.norm(d) / np.linalg.norm(m)
        Qm = perp_basis(m / np.linalg.norm(m))
        Qd = perp_basis(d / np.linalg.norm(d))
        Am = Qm.T @ A0 @ Qm; Am = 0.5 * (Am + Am.T)
        Ad = Qd.T @ A0 @ Qd; Ad = 0.5 * (Ad + Ad.T)
        em = np.linalg.eigvalsh(Am); ed = np.linalg.eigvalsh(Ad)
        cA = abs(e0[-1] / e0[0]) if e0[0] != 0 else float('inf')
        cD = abs(em[-1] / em[0]) if em[0] != 0 else float('inf')
        marg = float(d @ A0 @ d) / float(d @ d) + 2 * float(d @ m) ** 2 / float(d @ d)
        say("%-7.0f %-4d %-16.6e %-16.6e %-12.9f %-11.2e %-11.2e %-12.4e"
            % (x, N, em[0], ed[0], al, cA, cD, marg))
        row({"part": "deflate", "x": x, "N": N,
             "lam_min_A0_mperp": float(em[0]), "lam_min_A0_dperp": float(ed[0]),
             "mperp_psd": bool(em[0] >= 0), "dperp_psd": bool(ed[0] >= 0),
             "align_d_m": al, "cond_A0": cA, "cond_deflated": cD,
             "margin": marg, "n_neg_raw": int((e0 < 0).sum()),
             "eigs_mperp": [float(z) for z in em]})
fh.close()
say("\nwrote " + OUT)
