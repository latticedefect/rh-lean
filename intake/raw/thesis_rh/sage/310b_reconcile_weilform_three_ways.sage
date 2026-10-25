"""
310b: which weilForm is right -- receipt 307's or 310's?  2026-09-11

310 found A_00 disagreeing with 307's independently computed single-window weilForm by
0.05% at x=2 rising to 47% at x=11.  A_00 IS weilForm on the bump, so one pipeline is
wrong and the n_neg growth of 309d/310 cannot be trusted until this is settled.

Prime suspect: 307's archimedean term nested numerical_integral inside numerical_integral
(ghat evaluated adaptively inside an outer adaptive integral over [0, TAUMAX]) -- the same
class of design error already registered against script 94.  310's tau integral is Simpson
on 60001 uniform nodes and is PARSEVAL-validated on the same grid and weights.

Three independent evaluations of each term for the bump window:
  (1) 307-style: Sage numerical_integral throughout, nested for arch.
  (2) 310-style: numpy Simpson in w and tau; Gauss-Legendre comb.
  (3) all-Gauss-Legendre: GL in w for ghat on a GL tau grid, GL for M0 and the comb.
Parseval is reported for (2) and (3) as the arbiter on the tau side.

Outputs: _out/310b_reconcile_weilform_three_ways.jsonl
"""
import json, os
import numpy as np
from mpmath import mp, digamma as mp_digamma, mpc
mp.dps = 20
OUT = "_out/310b_reconcile_weilform_three_ways.jsonl"
os.makedirs("_out", exist_ok=True)
fh = open(OUT, "w")
def _san(v):
    if isinstance(v, dict):  return {k: _san(y) for k, y in v.items()}
    if isinstance(v, (list, tuple)): return [_san(y) for y in v]
    if isinstance(v, bool): return v
    if isinstance(v, (int, float, str)) or v is None: return v
    try: return float(v)
    except Exception: return str(v)
def row(d): fh.write(json.dumps(_san(d)) + "\n"); fh.flush()
def say(s): print(s, flush=True)

LOGPI = float(np.log(np.pi))
kg = np.concatenate([np.linspace(1e-9, 60.0, 2000), np.geomspace(60.0, 4.0e4, 1600)[1:]])
kvr = np.array([float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI for t in kg])
def kfun(t): return np.interp(t, kg, kvr)
def kexact(t): return float(mp_digamma(mpc(0.25, float(t) / 2)).real) - LOGPI
def vonmangoldt(n):
    n = ZZ(n)
    if n < 2: return 0.0
    F = n.factor()
    return float(log(F[0][0])) if len(F) == 1 else 0.0
def simpson_w(n, h):
    v = np.ones(n); v[1:-1:2] = 4.0; v[2:-1:2] = 2.0; return v * h / 3.0

REF = {2.0: 0.0033219973, 3.0: 0.0037763375, 5.0: 0.0013843474, 11.0: 0.00020987922}
GL = 2000
gx, gw = np.polynomial.legendre.leggauss(GL)

say("%-6s %-10s %-17s %-17s %-17s %-17s %-10s" %
    ("x", "method", "2*M0^2", "arch", "-2*comb", "weilForm", "parseval"))
for x in [2.0, 3.0, 5.0, 11.0, 21.0]:
    L = float(np.log(x) / 2)
    def bump_np(v):
        v = np.asarray(v, dtype=float); out = np.zeros_like(v)
        msk = np.abs(v) < L
        out[msk] = np.exp(1.0 - 1.0 / (1.0 - (v[msk] / L) ** 2))
        return out
    def g_py(v):
        v = float(v)
        if abs(v) >= L: return 0.0
        return float(exp(1 - 1 / (1 - (v / L) ** 2)))

    # ---------------- (1) 307-style, nested Sage quadrature
    def integ(f, a, b): return numerical_integral(f, a, b, max_points=600)[0]
    M0_1 = integ(lambda v: g_py(v) * exp(-v / 2), -L, L)
    def ghat_1(t): return integ(lambda v: g_py(v) * cos(t * v), -L, L)
    arch_1 = (1 / float(pi)) * integ(lambda t: ghat_1(t) ** 2 * kexact(t), 1e-9, 300.0)
    comb_1 = 0.0
    for n in range(2, int(floor(x)) + 1):
        lam = vonmangoldt(n)
        if lam == 0.0: continue
        t = float(log(n)); lo, hi = max(-L, -L - t), min(L, L - t)
        if hi <= lo: continue
        comb_1 += lam / float(sqrt(n)) * integ(lambda v: g_py(v) * g_py(v + t), lo, hi)
    W1 = 2 * M0_1 ** 2 + arch_1 - 2 * comb_1

    # ---------------- (2) 310-style, Simpson + GL comb
    NW = 8001
    wb = np.linspace(-L, L, NW); sb = simpson_w(NW, wb[1] - wb[0])
    PH0 = bump_np(wb); PH0[0] = 0.0; PH0[-1] = 0.0
    M0_2 = float(PH0 @ (np.exp(-wb / 2) * sb))
    TMAX = max(600.0, 45.0 * np.pi / L); NT = 60001
    TG = np.linspace(1e-9, TMAX, NT); dT = simpson_w(NT, TG[1] - TG[0]); KT = kfun(TG)
    gh = np.empty(NT)
    for a in range(0, NT, 4000):
        e = min(a + 4000, NT)
        gh[a:e] = np.cos(np.outer(TG[a:e], wb)) @ (PH0 * sb)
    pars2 = abs(float(np.sum(gh ** 2 * dT) / np.pi) - float(np.sum(PH0 ** 2 * sb))) / \
            abs(float(np.sum(PH0 ** 2 * sb)))
    arch_2 = float(np.sum(gh ** 2 * KT * dT) / np.pi)
    comb_2 = 0.0
    for n in range(2, int(np.floor(x)) + 1):
        lam = vonmangoldt(n)
        if lam == 0.0: continue
        t = float(np.log(n)); lo, hi = max(-L, -L - t), min(L, L - t)
        if hi <= lo: continue
        nd = 0.5 * (hi - lo) * gx + 0.5 * (hi + lo); wt = 0.5 * (hi - lo) * gw
        comb_2 += lam / np.sqrt(n) * float((bump_np(nd) * wt) @ bump_np(nd + t))
    W2 = 2 * M0_2 ** 2 + arch_2 - 2 * comb_2

    # ---------------- (3) all-Gauss-Legendre
    ndw = 0.5 * (2 * L) * gx; wtw = 0.5 * (2 * L) * gw          # nodes on [-L, L]
    bw = bump_np(ndw)
    M0_3 = float((bw * wtw) @ np.exp(-ndw / 2))
    # tau grid: composite GL on [0,60] and [60, TMAX]
    def gl_on(a, b, n):
        q, r = np.polynomial.legendre.leggauss(n)
        return 0.5 * (b - a) * q + 0.5 * (b + a), 0.5 * (b - a) * r
    t1, u1 = gl_on(1e-12, 60.0, 6000); t2, u2 = gl_on(60.0, TMAX, 6000)
    TT = np.concatenate([t1, t2]); UU = np.concatenate([u1, u2])
    GH = np.cos(np.outer(TT, ndw)) @ (bw * wtw)
    pars3 = abs(float(np.sum(GH ** 2 * UU) / np.pi) - float((bw * wtw) @ bw)) / \
            abs(float((bw * wtw) @ bw))
    arch_3 = float(np.sum(GH ** 2 * kfun(TT) * UU) / np.pi)
    comb_3 = comb_2
    W3 = 2 * M0_3 ** 2 + arch_3 - 2 * comb_3

    for nm, (p, a_, c_, W, pz) in [("307-style", (2*M0_1**2, arch_1, -2*comb_1, W1, None)),
                                   ("310-style", (2*M0_2**2, arch_2, -2*comb_2, W2, pars2)),
                                   ("all-GL",    (2*M0_3**2, arch_3, -2*comb_3, W3, pars3))]:
        say("%-6.1f %-10s %-17.12f %-17.12f %-17.12f %-17.12e %-10s"
            % (x, nm, p, a_, c_, W, ("%.1e" % pz) if pz is not None else "-"))
        row({"x": x, "method": nm, "pole": p, "arch": a_, "comb": c_,
             "weilForm": W, "parseval": pz, "ref307": REF.get(x)})
    if x in REF:
        say("       ref 307 = %.12e   |  310-style/ref = %.6f   all-GL/ref = %.6f"
            % (REF[x], W2 / REF[x], W3 / REF[x]))
fh.close()
say("\nwrote " + OUT)
