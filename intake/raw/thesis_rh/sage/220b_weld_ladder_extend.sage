"""
220b_weld_ladder_extend.sage (2026-08-24) — extend 220's level ladder
(p ~ 3000..6000) to decide H-220c: S_p -> T(g) = 2.9499 (identity
channel) vs a surviving weight-2 anomaly term. Same carrier/weights.
"""
import json, os, time
import numpy as np
from math import log as mlog, sqrt as msqrt
os.makedirs("_out", exist_ok=True)
L = float(4.0); a = L/2.0
X = int(np.floor(np.exp(L)))
def autocorr(t):
    t = abs(t)
    if t >= 2*a: return 0.0
    w = np.linspace(-a, a-t, 4001)
    return float(np.trapezoid(np.cosh(w/2.0)*np.cosh((w+t)/2.0), w))
pps = []
n = 2
while n <= X:
    f = factor(n)
    if len(f) == 1: pps.append((int(n), float(mlog(int(f[0][0])))))
    n += 1
T_id = sum(lam*autocorr(mlog(nn))/msqrt(nn) for nn, lam in pps if ZZ(nn).is_square())
print("T identity channel = %.4f" % T_id, flush=True)
LEVELS = [2999, 4001, 4999, 5987]
@parallel(ncpus=4, timeout=3300)
def level(p):
    try:
        B = BrandtModule(p)
        s = 0.0
        for nn, lam in pps:
            if nn % p == 0: continue
            tr = int(B.hecke_matrix(nn).trace()) - int(sigma(nn, 1))
            s += lam*autocorr(mlog(nn))/msqrt(nn)*tr
        return {"p": int(p), "S_norm": float(12.0*s/(p-1))}
    except Exception as e:
        return {"p": int(p), "error": str(e)[:60]}
for (ar, kw), res in level(LEVELS):
    if not isinstance(res, dict): res = {"p": int(ar[0]), "error": str(res)[:40]}
    with open("_out/220_cells.jsonl", "a") as f: f.write(json.dumps(res)+"\n")
    print("p=%5d  %s" % (res["p"], ("S_norm=%.4f  (T-S)=%.4f" % (res["S_norm"], T_id-res["S_norm"])) if "S_norm" in res else res.get("error")), flush=True)
print("220b DONE", flush=True)
