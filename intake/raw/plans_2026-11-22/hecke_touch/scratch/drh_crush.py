# Quick test (scratch, not a receipt): does crushing make deep RH's error fall on the tower's pages?
# Tom 2026-11-22: "I think if you crush the dimensions down the error should fall".
# Same clock sums as drh_pages.py (pages 2..5, q = 4, probe angle phi = 1), with each step crushed by kappa: the clock
# w_j^n becomes (kappa w_j)^n, i.e. u = kappa e^{-i phi}/2, inside the critical circle. kappa = 1 is deep RH on the line;
# kappa = phi^{-1/2} and phi^{-1} are half a golden rung and one golden rung of compression per step (RH.GoldenRungs). In s
# at the probe prime, kappa sits at Re s = 1/2 + log(1/kappa)/log 4. Also: the error per clock, error / h, at kappa = 1.
# Reported: error at N, and the least N with error < 1e-3, against the number of clocks h.
import json, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, 'tower_graphs.json')))
pages = [(p['page'], np.array(p['spectrum'])) for p in d['pages'][1:]] + [(5, np.array(d['page5_spectrum']))]
gold = (1 + 5 ** 0.5) / 2
phi = 1.0
NMAX = 100000
checks = [10, 30, 100, 1000, 10000, 100000]
for name, kap in (("on the line, kappa = 1", 1.0), ("half a golden rung, kappa = phi^-1/2", gold ** -0.5),
                  ("one golden rung, kappa = phi^-1", 1 / gold)):
    sig = 0.5 + math.log(1 / kap) / math.log(4)
    print(f"{name}  (Re s = {sig:.4f} at the probe prime)")
    for pg, lam in pages:
        lam = lam[np.abs(lam) < 4 - 1e-9]
        th = np.arccos(np.clip(lam / 4, -1, 1))
        w = kap * np.concatenate([np.exp(1j * (th - phi)), np.exp(-1j * (th + phi))])
        lim = -np.sum(np.log(1 - w))
        S = np.zeros_like(w); wn = np.ones_like(w); errs = {}; first = None
        for n in range(1, NMAX + 1):
            wn = wn * w; S += wn / n
            e = abs(S.sum() - lim) if (n in checks or first is None) else None
            if e is not None:
                if first is None and e < 1e-3: first = n
                if n in checks: errs[n] = e
            if first is not None and n > checks[-1]: break
        h = len(lam)
        line = ", ".join(f"{n}: {errs[n]:.2e}" for n in checks)
        extra = f"; error/h at N = 1e5: {errs[checks[-1]] / h:.2e}" if kap == 1.0 else ""
        print(f"  page {pg}: h = {h:4d}; error at N = {line}; first N with error < 1e-3: {first}{extra}")
print(f"log(h)/log(phi) for h = 12, 119, 1088: {[round(math.log(h) / math.log(gold), 1) for h in (12, 119, 1088)]}")
