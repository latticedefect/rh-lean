"""
220_weld_instrument.sage (2026-08-24)

The weld's first instrument (leg ii). Per level p: the mass-normalized
Lambda-weighted cuspidal Hecke trace
  S_p = (12/(p-1)) * sum_{n<=e^L, p !| n} Lambda(n) n^{-1/2} A(log n) Tr(T_n | S2(Gamma0(p)))
(Tr S2 = Tr Brandt - sigma_1(n)); archimedean side (sharp carrier
g = cosh(w/2) on |w|<=L/2): pole 2*M0^2, arch (1/pi) int ghat^2 k,
comb over prime powers. Candidates reported raw; per-level cells saved.
"""
import json, os, time
import numpy as np
import mpmath
from math import log as mlog, sqrt as msqrt, pi as mpi
os.makedirs("_out", exist_ok=True)
L = float(4.0); a = L/2.0
X = int(np.floor(np.exp(L)))
# ---- carrier pieces (numpy quadrature; conventions per WeilForm docstrings) ----
wg = np.linspace(-a, a, 8001); dw = wg[1]-wg[0]
gv = np.cosh(wg/2.0)
M0 = float(np.trapz(gv*np.exp(wg/2.0), wg))          # mellinWindow at the pole
def autocorr(t):
    if t < 0: t = -t
    if t >= 2*a: return 0.0
    lo, hi = -a, a - t
    w2 = np.linspace(lo, hi, 4001)
    return float(np.trapz(np.cosh(w2/2.0)*np.cosh((w2+t)/2.0), w2))
# prime powers and Lambda
pps = []
n = 2
while n <= X:
    f = factor(n)
    if len(f) == 1:
        pps.append((int(n), float(mlog(int(f[0][0])))))
    n += 1
comb = sum(lam*autocorr(mlog(nn))/msqrt(nn) for nn, lam in pps)
# arch: ghat(tau) then (1/pi) int ghat^2 k
taus1 = np.linspace(1e-4, 20, 4000); taus2 = np.linspace(20.005, 300, 3000)
taus = np.concatenate([taus1, taus2])
ghat = np.array([float(np.trapz(gv*np.cos(t*wg), wg)) for t in taus])
kv = np.array([float(mpmath.re(mpmath.psi(0, mpmath.mpc(0.25, 0.5*t)))) - mlog(mpi) for t in taus])
arch = float(np.trapz(ghat**2 * kv, taus)/mpi)
pole = 2.0*M0*M0
W = pole + arch - 2.0*comb
print("arch side (L=%.1f): M0=%.4f pole=%.4f arch=%.4f comb=%.4f W=%.4f" % (L, M0, pole, arch, comb, W), flush=True)
# ---- per-level cuspidal trace sums ----
LEVELS = [101, 167, 251, 383, 499, 683, 997, 1499, 1999]
@parallel(ncpus=7, timeout=1800)
def level(p):
    try:
        B = BrandtModule(p)
        s = 0.0; rows = []
        for nn, lam in pps:
            if nn % p == 0: continue
            tr = int(B.hecke_matrix(nn).trace()) - int(sigma(nn, 1))
            term = lam*autocorr(mlog(nn))/msqrt(nn)*tr
            s += term
            rows.append([int(nn), int(tr)])
        return {"p": int(p), "S_raw": float(s), "S_norm": float(12.0*s/(p-1)), "traces": rows}
    except Exception as e:
        return {"p": int(p), "error": str(e)[:60]}
cells = []
for (ar, kw), res in level(LEVELS):
    if not isinstance(res, dict): res = {"p": int(ar[0]), "error": str(res)[:40]}
    cells.append(res)
    with open("_out/220_cells.jsonl", "a") as f: f.write(json.dumps(res)+"\n")
    if "S_norm" in res:
        print("p=%5d  S_norm=%10.4f" % (res["p"], res["S_norm"]), flush=True)
    else:
        print("p=%5d  ERR %s" % (res["p"], res.get("error")), flush=True)
cells.sort(key=lambda c: c["p"])
ok = [c for c in cells if "S_norm" in c]
cand = {"W": W, "W_minus_pole": W-pole, "arch_minus_2comb": arch-2*comb, "neg_2comb": -2*comb,
        "pole_plus_arch": pole+arch, "arch": arch}
lines = ["220 weld instrument  L=%.1f  X=%d  (sharp carrier cosh(w/2))" % (L, X),
         "arch side: M0=%.4f pole=%.4f arch=%.4f comb=%.4f W=%.4f" % (M0, pole, arch, comb, W), "",
         "p       S_norm"]
for c in ok: lines.append("%5d  %10.4f" % (c["p"], c["S_norm"]))
lines.append("")
lines.append("candidates: " + "  ".join("%s=%.4f" % (k, v) for k, v in cand.items()))
if len(ok) >= 2:
    lines.append("last two S_norm: %.4f, %.4f (drift %.4f)" % (ok[-2]["S_norm"], ok[-1]["S_norm"], ok[-1]["S_norm"]-ok[-2]["S_norm"]))
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump({"L": L, "X": X, "M0": M0, "pole": pole, "arch": arch, "comb": comb, "W": W,
           "levels": cells, "candidates": cand}, open("_out/220_weld_instrument.json", "w"), indent=1, default=_conv)
open("_out/220_weld_instrument.txt", "w").write("\n".join(lines)+"\n")
print("\n".join(lines[-4:]), flush=True)
print("220 DONE", flush=True)
