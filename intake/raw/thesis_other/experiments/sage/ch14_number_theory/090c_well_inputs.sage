#!/usr/bin/env sage
# =============================================================================
# 090c INPUT LAYER (the pencil's data, from the cached builds — zero new
# heavy compute): the well's empirical parameters per lambda:
#   s0    = symbol minimum (the well floor in mode space, at n = 0)
#   omega = the symbol curvature at the minimum: s(n) ~ s0 + (1/2) om2 n^2
#   t_k   = the near-diagonal mixing strengths QW[n, n+1] (the hopping)
#   depth = mu - s0 (the binding below the symbol floor; target 5)
#   width = PR of the ground state (target 6)
# THE INTERNAL RAIL (sealed in the bullseye table): for a tight-binding
# well, depth ~ t-scale and width ~ sqrt(t/om2)-grade must close among
# themselves BEFORE any splitting formula is trusted.
# =============================================================================
from mpmath import mp, mpf, matrix as mpmatrix, eigsy, nstr
import json, os, functools
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")
mp.dps = 60

print("="*74)
print("090c inputs: the well's parameters from the cached builds")
print("="*74)
print("\n lam^2 |   s0(n=0)      om2 = s''     t1 = <0|QW|1>   t2     "
      " mu(min+)      depth = s0 - mu")
TAB = {}
for lam2, cache, Nb in ((2, "090b_QW_l2_N36_dps100.json", 36),
                        (4, "090b_QW_l4_N36_dps100.json", 36),
                        (6, "090b_QW_l6_N36_dps100.json", 36),
                        (8, "090b_QW_l8_N36_dps100.json", 36),
                        (10, "090b_QW_l10_N36_dps100.json", 36),
                        (13, "090_QW_l13_N40_dps120.json", 40)):
    rows = json.load(open(os.path.join(OUT, cache)))
    d = len(rows); N0 = (d-1)//2
    # symbol around the minimum (n = 0): s(n) = QW[N0+n, N0+n]
    s0 = mpf(rows[N0][N0])
    s1 = mpf(rows[N0+1][N0+1]); sm1 = mpf(rows[N0-1][N0-1])
    om2 = (s1 + sm1 - 2*s0)            # second difference (lattice units)
    t1 = mpf(rows[N0][N0+1]); t2 = mpf(rows[N0][N0+2])
    # mu from the even-sector bottom at N = 24 sub-block
    Nsub = 24; off = N0 - Nsub; dd = 2*Nsub + 1
    B = mpmatrix(int(dd), int(dd))
    for i in range(dd):
        for j in range(dd):
            B[i, j] = mpf(rows[off+i][off+j])
    # even projection
    r2 = mpf(1)/mp.sqrt(2)
    Cp = mpmatrix(int(dd), int(Nsub+1)); Cp[Nsub, 0] = mpf(1)
    for k in range(1, Nsub+1):
        Cp[Nsub+k, k] = r2; Cp[Nsub-k, k] = r2
    Bp = Cp.T*B*Cp
    ev = sorted(eigsy(Bp, eigvals_only=True))
    mu = ev[0]
    depth = s0 - mu
    TAB[int(lam2)] = dict(s0=float(s0), om2=float(om2), t1=float(t1),
                          t2=float(t2), mu=float(mu), depth=float(depth))
    print(" %5d | %s  %s  %s  %s  %s  %s"
          % (lam2, nstr(s0, 9), nstr(om2, 6), nstr(t1, 6), nstr(t2, 6),
             nstr(mu, 9), nstr(depth, 6)))
print("\n[the internal rail] tight-binding closure check per lambda:")
print("   depth_pred(2-mode) ~ |t1|^2/(s(1)-s(0))-grade vs measured;"
      " scalings printed for the pencil:")
for lam2 in sorted(TAB):
    T = TAB[lam2]
    print("   lam^2=%2d : |t1| = %.4f ; om2 = %.4f ; depth = %.4f ;"
          " |t1|^2/om2 = %.4f ; |t1|/sqrt(om2) = %.3f"
          % (lam2, abs(T["t1"]), T["om2"], T["depth"],
             T["t1"]**2/max(T["om2"], 1e-30), abs(T["t1"])/max(T["om2"], 1e-30)**0.5))
json.dump(TAB, open(os.path.join(OUT, "090c_well_inputs.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/090c_well_inputs.json]")
