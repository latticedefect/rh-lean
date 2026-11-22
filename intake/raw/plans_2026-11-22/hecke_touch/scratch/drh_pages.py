# Quick test (scratch, not a receipt): deep RH on the tower's pages, and whether it is uniform up the tower.
# Tom 2026-11-22: "can't we use the E8 and our structural and mechanistic understanding to do it" (deep RH).
# RH.GeometricClock.level_deepRH proves that each finite family's clock sum converges on the critical circle. Here: on pages
# 2..5 of the icosian tower (q = 4, matter eigenvalues lambda_j = 4 cos theta_j), the clock sum at u = e^{-i phi}/2,
# C(N) = sum_j sum_{n<=N} (e^{in(theta_j - phi)} + e^{-in(theta_j + phi)})/n, against its limit
# -sum_j [log(1 - e^{i(theta_j - phi)}) + log(1 - e^{-i(theta_j + phi)})]. The question: does the error at length N grow
# like the number of clocks h (clocks adding) or like sqrt h (clocks cancelling)?
import json, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, 'tower_graphs.json')))
pages = [(p['page'], np.array(p['spectrum'])) for p in d['pages']] + [(5, np.array(d['page5_spectrum']))]
checks = [10, 100, 1000, 10000, 100000]
for phi in (1.0, 2.0, (math.sqrt(5) - 1) / 2 * math.pi):
    print(f"probe angle phi = {phi:.6f}")
    rows = []
    for pg, lam in pages:
        lam = lam[np.abs(lam) < 4 - 1e-9] if pg > 1 else lam
        if len(lam) == 0:
            print(f"  page {pg}: no matter clocks (photon only)"); continue
        th = np.arccos(np.clip(lam / 4, -1, 1))
        w = np.concatenate([np.exp(1j * (th - phi)), np.exp(-1j * (th + phi))])
        lim = -np.sum(np.log(1 - w))
        S = np.zeros_like(w); wn = np.ones_like(w); errs = {}
        for n in range(1, checks[-1] + 1):
            wn = wn * w; S += wn / n
            if n in checks:
                errs[n] = abs(S.sum() - lim)
        h = len(lam)
        rows.append((pg, h, errs))
        print(f"  page {pg}: h = {h:4d} clocks; error at N = " + ", ".join(f"{n}: {errs[n]:.3e}" for n in checks)
              + f"; N*error/h at 1e5 = {checks[-1] * errs[checks[-1]] / h:.3f}, N*error/sqrt(h) = {checks[-1] * errs[checks[-1]] / math.sqrt(h):.3f}")
    hs = np.array([r[1] for r in rows]); e5 = np.array([r[2][checks[-1]] for r in rows])
    if len(hs) >= 3:
        slope = np.polyfit(np.log(hs[1:]), np.log(e5[1:]), 1)[0]
        print(f"  growth of the error at N = 1e5 with the number of clocks: h^{slope:.3f} (1 = adding, 0.5 = cancelling)")
