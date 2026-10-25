"""
310: the payment-lemma legs with an exact comb block.  2026-09-11

309d reported n_neg(A0) growing past 1 at larger x.  Suspected cause: the comb block
used linear np.interp for the shifted window (first-order accurate), and it switches on
exactly where primes start contributing.  Here the shifted window is evaluated
ANALYTICALLY at Gauss-Legendre nodes -- no interpolation -- so the comb block is exact to
quadrature accuracy.

  phi_j(w) = b(w) cos(j pi w / L),   b(w) = exp(1 - 1/(1-(w/L)^2)) on |w|<L, else 0
  A0  = K - 2P          (arch + comb, rank-one pole removed)
  K_ij = (1/pi) int_0^TMAX phihat_i phihat_j k(tau) dtau      (Simpson, Parseval-guarded)
  P_ij = sum_{n<=x} Lambda(n) n^{-1/2} int phi_i(w) phi_j(w+log n) dw   (Gauss-Legendre)
  m_i  = int phi_i(w) e^{-w/2} dw                              (the pole / mirror leg)
  A    = 2 m m^T + A0 = the Weil form

Legs of proof.md's payment lemma (kernel-proved, CloseTarget.lean):
  (a) n_neg(A0) = 1           -- the one-relation law
  (b) d'A0 d + 2(d.m)^2 >= 0  -- the rank-one pole covers the negative line
  with d the lowest eigenvector of A0; reported with |cos(d,m)| and the margin.

Validation in every row: Parseval max rel err, and A_00 against the independently
computed single-window weilForm values of receipts 307/307b
(x=2: 0.0033219973, x=3: 0.0037763375, x=5: 0.0013843474, x=11: 0.00020987922).

Outputs: _out/310_payment_legs_exact_comb.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 20

OUT = "_out/310_payment_legs_exact_comb.jsonl"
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
kg = np.concatenate([np.linspace(1e-9, 60.0, 1500), np.geomspace(60.0, 2.0e4, 1200)[1:]])
kv = np.array([float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI for t in kg])
def kfun(t): return np.interp(t, kg, kv)

def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0

def simpson_w(n, h):
    v = np.ones(n); v[1:-1:2] = 4.0; v[2:-1:2] = 2.0; return v * h / 3.0

REF307 = {2.0: 0.0033219973, 3.0: 0.0037763375, 5.0: 0.0013843474, 11.0: 0.00020987922}

say("%-6s %-4s %-10s %-14s %-14s %-12s %-14s %-14s %-13s %-11s %-9s %-10s" %
    ("x", "N", "n_neg(A0)", "lam_min(A0)", "lam_2(A0)", "|cos(d,m)|",
     "d'A0d", "2(d.m)^2", "margin", "lam_min(A)", "parseval", "A00 relerr"))

GLn = 1200
gx, gw = np.polynomial.legendre.leggauss(GLn)

for x in [2.0, 3.0, 5.0, 11.0, 21.0, 41.0, 101.0]:
    L = float(np.log(x) / 2)
    NWb = 8001
    wb = np.linspace(-L, L, NWb); hb = wb[1] - wb[0]; sb = simpson_w(NWb, hb)
    def bump(v):
        v = np.asarray(v, dtype=float)
        out = np.zeros_like(v)
        msk = np.abs(v) < L
        r = (v[msk] / L) ** 2
        out[msk] = np.exp(1.0 - 1.0 / (1.0 - r))
        return out
    def phi(j, v): return bump(v) * np.cos(j * np.pi * np.asarray(v, dtype=float) / L)

    TMAX = max(600.0, 45.0 * np.pi / L)
    NT = 60001
    TG = np.linspace(1e-9, TMAX, NT); ht = TG[1] - TG[0]
    dT = simpson_w(NT, ht); KT = kfun(TG)

    for N in [6, 8, 10, 12]:
        PHI = np.array([phi(j, wb) for j in range(N)])
        PHI[:, 0] = 0.0; PHI[:, -1] = 0.0
        m = PHI @ (np.exp(-wb / 2) * sb)
        PHIw = PHI.T * sb[:, None]
        PH = np.empty((NT, N))
        for a in range(0, NT, 4000):
            e = min(a + 4000, NT)
            PH[a:e] = np.cos(np.outer(TG[a:e], wb)) @ PHIw
        pars = max(abs(float(np.sum(PH[:, j] ** 2 * dT) / np.pi)
                       - float(np.sum(PHI[j] ** 2 * sb))) /
                   abs(float(np.sum(PHI[j] ** 2 * sb))) for j in range(N))
        K = (PH * (KT * dT / np.pi)[:, None]).T @ PH

        # ---- exact comb block: analytic shifted window on Gauss-Legendre nodes
        P = np.zeros((N, N))
        for n in range(2, int(np.floor(x)) + 1):
            lam = vonmangoldt(n)
            if lam == 0.0: continue
            t = float(np.log(n))
            lo, hi = max(-L, -L - t), min(L, L - t)
            if hi <= lo: continue
            nodes = 0.5 * (hi - lo) * gx + 0.5 * (hi + lo)
            wts = 0.5 * (hi - lo) * gw
            Fa = np.array([phi(i, nodes) for i in range(N)])          # phi_i(w)
            Fb = np.array([phi(j, nodes + t) for j in range(N)])      # phi_j(w+t)
            M = (Fa * wts) @ Fb.T
            P += (lam / np.sqrt(n)) * M
        P = 0.5 * (P + P.T)

        A0 = 0.5 * ((K - 2 * P) + (K - 2 * P).T)
        A = A0 + 2 * np.outer(m, m)
        e0, V0 = np.linalg.eigh(A0)
        eA = np.linalg.eigvalsh(0.5 * (A + A.T))
        d = V0[:, 0]
        dn = float(d @ d)
        al = abs(float(d @ m)) / (np.sqrt(dn) * np.linalg.norm(m))
        dA0d = float(d @ A0 @ d) / dn
        pay = 2 * float(d @ m) ** 2 / dn
        relA00 = (abs(float(A[0, 0]) - REF307[x]) / REF307[x]) if x in REF307 else float('nan')
        say("%-6.1f %-4d %-10d %-14.6e %-14.6e %-12.8f %-14.6e %-14.6e %-13.6e %-11.4e %-9.1e %-10.2e"
            % (x, N, int((e0 < 0).sum()), e0[0], e0[1], al, dA0d, pay,
               dA0d + pay, eA[0], pars, relA00))
        row({"part": "scan", "x": x, "N": N, "n_neg_A0": int((e0 < 0).sum()),
             "lam_min_A0": float(e0[0]), "lam_2_A0": float(e0[1]),
             "align_d_m": al, "dA0d": dA0d, "payment": pay, "margin": dA0d + pay,
             "covers": bool(dA0d + pay >= 0), "one_relation": bool(int((e0 < 0).sum()) == 1),
             "lam_min_A": float(eA[0]), "A_psd": bool(eA[0] >= 0),
             "parseval_max_rel": pars, "A00": float(A[0, 0]),
             "A00_ref307": REF307.get(x), "A00_rel_err": relA00,
             "eigs_A0": [float(z) for z in e0]})
fh.close()
say("\nwrote " + OUT)
