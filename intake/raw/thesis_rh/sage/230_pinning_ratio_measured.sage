"""
230_pinning_ratio_measured.sage (2026-08-31)
H-230 (registered in proof.md before this run): measure the pinning inequality
(1+rho)^4 < K. Same machinery as 76 (dps 30, sine basis NB=12): per x, the form
WITH comb (M) and WITHOUT comb (M + Comb re-added); per-parity ladders of both;
rho_k = |eps'_k - eps_k|/eps_k, K_k = comb-off consecutive ratios; the test on
resolved rungs. Output: data only.
"""
from sage.all import prime_powers, Integer
import numpy as np
import json, os
import mpmath as mp
mp.mp.dps = 30
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
NB = int(12)
TCUT = float(1500.0)
FLOOR = float(1e-9)
def a_k(k, L): return mp.pi * k / L
def M01(k, L, c):
    a = a_k(k, L)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)
def corr(i, j, t, L):
    ai, aj = a_k(i, L), a_k(j, L)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t
    def C(w, phase):
        if abs(w) < mp.mpf('1e-25'): return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))
def G_cl(k, L, tau):
    a = a_k(k, L)
    den = a * a - tau * tau
    if abs(den) < mp.mpf('1e-20'):
        f = lambda sg: mp.sin(a * sg) * mp.e**(1j * tau * sg)
        val = mp.quad(f, [0, L])
    else:
        val = a * (1 - (-1)**k * mp.e**(1j * tau * L)) / den
    return mp.sqrt(2 / L) * mp.e**(-1j * tau * L / 2) * val
GXn, GWn = np.polynomial.legendre.leggauss(8)
GX = [mp.mpf(str(x)) for x in GXn]; GW = [mp.mpf(str(w)) for w in GWn]
def build(x):
    L = mp.log(x)
    M0 = [M01(k, L, mp.mpf(-1) / 2) for k in range(1, NB + 1)]
    M1 = [M01(k, L, mp.mpf(1) / 2) for k in range(1, NB + 1)]
    M = mp.zeros(NB, NB); Comb = mp.zeros(NB, NB)
    for i in range(NB):
        for j in range(NB):
            M[i, j] = M0[i] * M1[j] + M1[i] * M0[j]
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2: continue
        ln = mp.log(n)
        if ln >= L: continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = 2 * lam / mp.sqrt(n)
        for i in range(NB):
            for j in range(i, NB):
                c = (corr(i + 1, j + 1, ln, L) + corr(j + 1, i + 1, ln, L)) / 2
                Comb[i, j] += wgt * c
                if i != j: Comb[j, i] += wgt * c
    Lf = float(L)
    width = min(0.5, np.pi / Lf / 2.5)
    edges = np.arange(0.0, TCUT + width, width)
    nodes, kvals, wall = [], [], []
    for m in range(len(edges) - 1):
        aa, bb = mp.mpf(str(edges[m])), mp.mpf(str(edges[m + 1]))
        hw, mid = (bb - aa) / 2, (bb + aa) / 2
        for q in range(len(GX)):
            t = mid + hw * GX[q]
            nodes.append(t); wall.append(hw * GW[q])
            kvals.append(mp.re(mp.psi(int(0), mp.mpc(0.25, t / 2))) - mp.log(mp.pi))
    Gn = [[G_cl(k, L, t) for t in nodes] for k in range(1, NB + 1)]
    for i in range(NB):
        for j in range(i, NB):
            acc = mp.mpf(0)
            for q in range(len(nodes)):
                acc += mp.re(Gn[i][q] * mp.conj(Gn[j][q])) * kvals[q] * wall[q]
            val = acc / mp.pi
            M[i, j] += val
            if i != j: M[j, i] += val
    Mfull = mp.matrix([[M[i, j] - Comb[i, j] for j in range(NB)] for i in range(NB)])
    Moff = mp.matrix([[M[i, j] for j in range(NB)] for i in range(NB)])
    return Mfull, Moff, L
out = {"rows": []}
for x in [5, 13]:
    Mf, Mo, L = build(x)
    even_idx = [k for k in range(NB) if (k + 1) % 2 == 1]
    odd_idx = [k for k in range(NB) if (k + 1) % 2 == 0]
    row = {"x": int(x), "L": float(L)}
    for name, idxs in [("even", even_idx), ("odd", odd_idx)]:
        Ef, _ = mp.eigsy(mp.matrix([[Mf[i, j] for j in idxs] for i in idxs]))
        Eo, _ = mp.eigsy(mp.matrix([[Mo[i, j] for j in idxs] for i in idxs]))
        ef = sorted([Ef[i] for i in range(len(idxs))])
        eo = sorted([Eo[i] for i in range(len(idxs))])
        rungs = []
        for k in range(3):
            resolved = bool(abs(ef[k]) > FLOOR and abs(eo[k]) > FLOOR)
            rho = float(abs(ef[k] - eo[k]) / abs(eo[k])) if eo[k] != 0 else None
            rungs.append({"k": k, "eps_full": float(ef[k]), "eps_off": float(eo[k]),
                          "rho": rho, "resolved": resolved})
        Ks = [float(eo[k + 1] / eo[k]) if eo[k] > 0 else None for k in range(2)]
        row[name] = {"rungs": rungs, "K_off": Ks}
        print("x=%2d %s: eps_off=%s  eps_full=%s" % (x, name,
              ["%.3e" % float(v) for v in eo[:3]], ["%.3e" % float(v) for v in ef[:3]]), flush=True)
        print("        rho=%s  K_off=%s  resolved=%s" % (
              ["%.3f" % r["rho"] if r["rho"] is not None else "-" for r in rungs],
              ["%.1f" % k if k else "-" for k in Ks], [r["resolved"] for r in rungs]), flush=True)
    ok = []
    for name in ["even", "odd"]:
        rr = row[name]
        for k in range(2):
            r0 = rr["rungs"][k]
            if r0["resolved"] and rr["rungs"][k+1]["resolved"] and r0["rho"] is not None and rr["K_off"][k]:
                lhs = (1.0 + max(r0["rho"], rr["rungs"][k+1]["rho"]))**4
                ok.append({"sector": name, "k": k, "lhs_(1+rho)^4": lhs,
                           "K": rr["K_off"][k], "holds": bool(lhs < rr["K_off"][k])})
    row["tests"] = ok
    for t in ok:
        print("x=%2d TEST %s k=%d: (1+rho)^4 = %.3f  vs  K = %.1f  -> %s" %
              (x, t["sector"], t["k"], t["lhs_(1+rho)^4"], t["K"], "HOLDS" if t["holds"] else "FAILS"), flush=True)
    out["rows"].append(row)
json.dump(out, open(os.path.join(OUTDIR, "230_pinning_ratio_measured.json"), "w"), indent=1, default=float)
print("230 DONE", flush=True)
