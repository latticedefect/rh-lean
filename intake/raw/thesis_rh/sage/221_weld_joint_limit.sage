"""
221_weld_joint_limit.sage (2026-08-24)

The joint limit: S_p at window level x = p^theta, theta in {1/4, 0.4, 1/2},
levels to ~10^4. Per cell: S_norm (Brandt cuspidal traces), identity
channel T, comb, and the independent KH/Legendre elliptic prediction
ell_pred (Hurwitz class numbers via pari qfbhclassno + Legendre local
factor). Cells appended per (p, theta).
"""
import json, os
import numpy as np
from math import log as mlog, sqrt as msqrt
os.makedirs("_out", exist_ok=True)
THETAS = [0.25, 0.4, 0.5]
LEVELS = [1499, 2999, 4999, 7993, 9973]
def carrier(L):
    a = L/2.0
    def A(t):
        t = abs(t)
        if t >= 2*a: return 0.0
        w = np.linspace(-a, a-t, 3001)
        return float(np.trapezoid(np.cosh(w/2.0)*np.cosh((w+t)/2.0), w))
    return A
def hurwitz(N):
    if N == 0: return QQ(-1)/12
    if N < 0: return QQ(0)
    return QQ(pari(N).qfbhclassno())
def prime_powers(X):
    out = []
    n = 2
    while n <= X:
        f = factor(n)
        if len(f) == 1: out.append((int(n), float(mlog(int(f[0][0])))))
        n += 1
    return out
@parallel(ncpus=7, timeout=3300)
def cell(p, theta):
    try:
        X = int(float(p)**float(theta))
        L = float(mlog(X)) if X >= 2 else 0.7
        A = carrier(L)
        pps = prime_powers(X)
        B = BrandtModule(p)
        s = 0.0; T_id = 0.0; ell = 0.0; comb = 0.0
        for nn, lam in pps:
            if nn % p == 0: continue
            w = lam*A(mlog(nn))/msqrt(nn)
            comb += w
            tr = int(B.hecke_matrix(nn).trace()) - int(sigma(nn, 1))
            s += w*tr
            if ZZ(nn).is_square(): T_id += w
            # KH/Legendre elliptic prediction for this n
            e = QQ(0)
            t = -int(2*msqrt(nn))
            while t*t < 4*nn:
                D = t*t - 4*nn
                loc = 1 + kronecker(D, p)
                e += hurwitz(-D)*loc
                t += 1
            ell += w*float(e)/2.0
        S_norm = 12.0*s/(p-1)
        ell_pred = -12.0*ell/(p-1)
        return {"p": int(p), "theta": float(theta), "X": int(X),
                "S_norm": float(S_norm), "T": float(T_id),
                "S_minus_T": float(S_norm - T_id), "ell_pred": float(ell_pred),
                "comb": float(comb)}
    except Exception as e:
        return {"p": int(p), "theta": float(theta), "error": str(e)[:60]}
cells = []
args = [(p, th) for p in LEVELS for th in THETAS]
for (ar, kw), res in cell(args):
    if not isinstance(res, dict): res = {"p": int(ar[0]), "theta": float(ar[1]), "error": str(res)[:40]}
    cells.append(res)
    with open("_out/221_cells.jsonl", "a") as f: f.write(json.dumps(res)+"\n")
    if "S_norm" in res:
        print("p=%5d th=%.2f X=%4d  S=%9.4f  T=%8.4f  S-T=%9.4f  ell_pred=%9.4f" %
              (res["p"], res["theta"], res["X"], res["S_norm"], res["T"], res["S_minus_T"], res["ell_pred"]), flush=True)
    else:
        print("p=%5d th=%.2f ERR %s" % (res["p"], res["theta"], res.get("error")), flush=True)
def _conv(o):
    try: return int(o) if o in ZZ else float(o)
    except Exception: return float(o)
json.dump({"thetas": THETAS, "levels": LEVELS, "cells": cells},
          open("_out/221_weld_joint_limit.json", "w"), indent=1, default=_conv)
lines = ["221 weld joint limit  x = p^theta"]
for th in THETAS:
    lines.append("theta=%.2f" % th)
    for c in sorted([c for c in cells if c.get("theta")==th and "S_norm" in c], key=lambda c: c["p"]):
        lines.append("  p=%5d X=%4d S-T=%9.4f ell_pred=%9.4f ratio=%s" %
                     (c["p"], c["X"], c["S_minus_T"], c["ell_pred"],
                      ("%.3f" % (c["S_minus_T"]/c["ell_pred"])) if abs(c["ell_pred"])>1e-9 else "-"))
open("_out/221_weld_joint_limit.txt", "w").write("\n".join(lines)+"\n")
print("221 DONE", flush=True)
