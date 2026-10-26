# ss_sigzero.py -- does the squeezed signal see the sector zeros at the heights of part (A)?  Correlates the per-T exponent
# of each sector signal with the distance from T to the nearest zero of that sector (and of Lambda_S's nearest zero height,
# and of gamma_eta), Spearman rank correlation, for the window and beyond-window runs.   -> sigzero.log
import json, numpy as np
from scipy.stats import spearmanr
gam = np.load("leta.npz")["gam"]
out = open("sigzero.log", "w")
for p in (167, 1013, 5003, 20021, 50021):
    try:
        G = json.load(open("signal_%d.json" % p)); Z = json.load(open("zeros_%d.json" % p))
    except Exception as e:
        continue
    if "line_zeros" not in Z.get("plus", {}) or "line_zeros" not in Z.get("minus", {}): continue
    zp = np.array(Z["plus"]["line_zeros"]); zm = np.concatenate([[0.0], Z["minus"]["line_zeros"]])
    for part in ("window", "beyond"):
        if part not in G: continue
        T = np.array(G[part]["T"]); m = T >= 3
        for o, zz in (("plus", zp), ("minus", zm), ("row", gam), ("L", gam)):
            e = np.array(G[part]["per_T"][o])
            dist = np.array([np.min(np.abs(zz - t)) for t in T])
            dg = np.array([np.min(np.abs(gam - t)) for t in T])
            r1 = spearmanr(e[m], -dist[m]).correlation; r2 = spearmanr(e[m], -dg[m]).correlation
            s = "[p=%d %s] %-5s: Spearman(exponent, -dist to own zeros) = %+.3f ; (exponent, -dist to gamma_eta) = %+.3f ; mean exponent at T within 0.15 of an own zero %.3f vs farther %.3f" % (
                p, part, o, r1, r2, e[m][dist[m] < 0.15].mean() if np.any(dist[m] < 0.15) else float("nan"), e[m][dist[m] >= 0.15].mean())
            print(s); out.write(s + "\n")
