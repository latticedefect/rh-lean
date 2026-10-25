"""
310c: the payment legs with EXACT k(tau), x = 7 included, and the orbit identity.
2026-09-11.

Diagnosis from 310b: the three pipelines agree on each TERM to ~1e-5, but weilForm at
x = 11 is 2e-4 -- four digits of cancellation -- so the residual error dominates.  The
residual is NOT the tau grid (all-GL Parseval 5.5e-12) but the INTERPOLATION of k(tau).
Parseval validates the ghat^2 integral and says nothing about k.  Fixed here: k is
evaluated exactly (mpmath digamma) at composite Gauss-Legendre nodes.

Also corrected: x = 7 was missing from the scan (one of the four force frequencies
q = 2,3,5,7).

Tom's pointer -- the orbits.  Instead of trusting quadrature alone, the prime side is
cross-checked against the exact integer orbit identity of receipt 11_qm/170:

    tr(B^k) = sum_{d | k} d * pi_d,     1/det(I - uB) = prod_d (1 - u^d)^{-pi_d}

with pi_d nonnegative integers (Bowen-Lanford).  Reported alongside the analytic scan as
the exact arithmetic anchor.

Measured per (x, N): n_neg(A0), lam_min/lam_2(A0), |cos(d,m)|, d'A0d, 2(d.m)^2, margin,
lam_min(A), Parseval, and weilForm on the bump from the SAME pipeline.

Outputs: _out/310c_exact_k_orbits_payment_legs.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 25
OUT = "_out/310c_exact_k_orbits_payment_legs.jsonl"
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

# ------------------------------------------------- the orbit identity (exact integers)
say("ORBIT IDENTITY at 167 (receipt 11_qm/170): tr(B^k) = sum_{d|k} d*pi_d")
B = BrandtModule(167).hecke_matrix(2).change_ring(ZZ)
R = PowerSeriesRing(QQ, 'u', default_prec=13)
u = R.gen()
ser = -log(R(det(matrix.identity(QQ, 15) - u * B.change_ring(QQ))))
pis = {}
for d in range(1, 11):
    s = sum(dd * pis.get(dd, 0) for dd in divisors(d) if dd < d)
    trk = (B ** d).trace()
    pis[d] = (trk - s) // d
say("   %-4s %-12s %-12s %-10s" % ("d", "tr(B^d)", "sum_{e|d} e*pi_e", "pi_d"))
ok_orb = True
for d in range(1, 11):
    lhs = (B ** d).trace()
    rhs = sum(e * pis[e] for e in divisors(d))
    ok_orb = ok_orb and (lhs == rhs) and pis[d] >= 0
    say("   %-4d %-12d %-12d %-10d" % (d, lhs, rhs, pis[d]))
    row({"part": "orbit", "d": d, "trace": int(lhs), "divisor_sum": int(rhs),
         "pi_d": int(pis[d]), "identity_holds": bool(lhs == rhs),
         "pi_nonneg": bool(pis[d] >= 0)})
say("   identity holds and every pi_d >= 0 for d <= 10: %s" % ok_orb)
row({"part": "orbit_summary", "all_ok": bool(ok_orb),
     "pi": [int(pis[d]) for d in range(1, 11)]})

say("\n%-6s %-4s %-10s %-14s %-14s %-12s %-13s %-11s %-9s %-16s" %
    ("x", "N", "n_neg(A0)", "lam_min(A0)", "lam_2(A0)", "|cos(d,m)|",
     "margin", "lam_min(A)", "parseval", "weilForm(bump)"))
for x in [2.0, 3.0, 5.0, 7.0, 11.0, 21.0, 41.0]:
    L = float(np.log(x) / 2)
    def bump(v):
        v = np.asarray(v, dtype=float); out = np.zeros_like(v)
        msk = np.abs(v) < L
        out[msk] = np.exp(1.0 - 1.0 / (1.0 - (v[msk] / L) ** 2))
        return out
    def phi(j, v): return bump(v) * np.cos(j * np.pi * np.asarray(v, dtype=float) / L)

    ndw, wtw = gl_on(-L, L, 2400)                       # w quadrature (GL)
    TMAX = max(800.0, 60.0 * np.pi / L)
    t1, u1 = gl_on(1e-12, 80.0, 3000)
    t2, u2 = gl_on(80.0, TMAX, 3000)
    TT = np.concatenate([t1, t2]); UU = np.concatenate([u1, u2])
    KT = k_exact_vec(TT)                                # EXACT k at the nodes
    ndp, wtp = gl_on(-1.0, 1.0, 2000)                   # reusable comb nodes

    for N in [6, 8, 10, 12]:
        PHI = np.array([phi(j, ndw) for j in range(N)])
        m = PHI @ (wtw * np.exp(-ndw / 2))
        PH = np.cos(np.outer(TT, ndw)) @ (PHI.T * wtw[:, None])       # (NT, N)
        pars = max(abs(float(np.sum(PH[:, j] ** 2 * UU) / np.pi)
                       - float((PHI[j] * wtw) @ PHI[j])) /
                   abs(float((PHI[j] * wtw) @ PHI[j])) for j in range(N))
        K = (PH * (KT * UU / np.pi)[:, None]).T @ PH
        P = np.zeros((N, N))
        for n in range(2, int(np.floor(x)) + 1):
            lam = vonmangoldt(n)
            if lam == 0.0: continue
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
        dA0d = float(d @ A0 @ d) / dn
        pay = 2 * float(d @ m) ** 2 / dn
        say("%-6.1f %-4d %-10d %-14.6e %-14.6e %-12.8f %-13.6e %-11.4e %-9.1e %-16.10e"
            % (x, N, int((e0 < 0).sum()), e0[0], e0[1], al, dA0d + pay, eA[0],
               pars, float(A[0, 0])))
        row({"part": "scan", "x": x, "N": N, "n_neg_A0": int((e0 < 0).sum()),
             "lam_min_A0": float(e0[0]), "lam_2_A0": float(e0[1]), "align_d_m": al,
             "dA0d": dA0d, "payment": pay, "margin": dA0d + pay,
             "covers": bool(dA0d + pay >= 0),
             "one_relation": bool(int((e0 < 0).sum()) == 1),
             "lam_min_A": float(eA[0]), "A_psd": bool(eA[0] >= 0),
             "parseval_max_rel": pars, "weilForm_bump": float(A[0, 0]),
             "eigs_A0": [float(z) for z in e0]})
fh.close()
say("\nwrote " + OUT)
