# Quick test (scratch, not a receipt): the compression riding the light front at the speed of light.
# Tom 2026-11-22: "gravity waves move a the speed of light" (after drh_vanish.py: a crush applied from the first step moves
# the limit, and shrinking it to zero is worse than no crush).
# Instead of crushing every step, taper the sum only near the front: weight psi(n/N), psi(0) = 1, psi(1) = 0, moving out with
# the light cone (the front at step N). For each fixed n the weight tends to 1, so the limit is the line's own value: the sum
# stays on the critical line, with no bias. Tapers: sharp (psi = 1, the plain truncation), (1 - u)^k for k = 1, 2, 4 (these
# bend every weight, a bias of order 1/N), and front tapers: psi = 1 up to u = a, then a C-infinity fall to 0 at the front
# (a = 0.5, 0.8): the compression only at the front, every step behind it untouched.
# Part A: tower pages 2..5 (q = 4, probe angle 1), error against the line's limit -sum log(1 - w_j), as in drh_pages.py.
# Part B: L(s, chi_{-4}) on the line s = 1/2 + it, t = 10, 25, 50: log L as the sum over prime powers p^k <= x of
#   chi(p)^k p^{-ks}/k with weight psi(log p^k / log x), against mpmath's L; error |exp(sum)/L - 1|, x = 1e3 .. 1e8.
import json, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
tapers = [("sharp", 0), ("(1-u)^1", 1), ("(1-u)^2", 2), ("(1-u)^4", 4), ("front a=.5", -0.5), ("front a=.8", -0.8)]


def front(u, a):  # 1 up to a, then a smooth (C-infinity) fall to 0 at the front u = 1
    v = np.clip((u - a) / (1 - a), 0, 1)
    with np.errstate(divide='ignore', over='ignore', invalid='ignore'):
        e1 = np.where(v < 1, np.exp(-1 / np.maximum(1 - v, 1e-300)), 0.0)
        e0 = np.where(v > 0, np.exp(-1 / np.maximum(v, 1e-300)), 0.0)
        out = np.where(v <= 0, 1.0, np.where(v >= 1, 0.0, e1 / (e1 + e0)))
    return out


def taper(u, k):
    return np.ones(len(u)) if k == 0 else ((1 - u) ** k if k > 0 else front(u, -k))

print("Part A: tower pages, error against the line's limit")
d = json.load(open(os.path.join(HERE, 'tower_graphs.json')))
pages = [(p['page'], np.array(p['spectrum'])) for p in d['pages'][1:]] + [(5, np.array(d['page5_spectrum']))]
PHI, NMAX = 1.0, 100000
checks = [10, 100, 1000, 10000, 100000]
for pg, lam in pages:
    lam = lam[np.abs(lam) < 4 - 1e-9]
    th = np.arccos(np.clip(lam / 4, -1, 1)); h = len(lam)
    w = np.concatenate([np.exp(1j * (th - PHI)), np.exp(-1j * (th + PHI))])
    L = -np.sum(np.log(1 - w))
    c = np.zeros(NMAX + 1, dtype=complex); wn = np.ones_like(w)
    for n in range(1, NMAX + 1):
        wn = wn * w; c[n] = wn.sum()
    n = np.arange(1, NMAX + 1)
    for name, k in tapers:
        errs = []
        for N in checks:
            u = n[:N] / N
            psi = taper(u, k)
            errs.append(abs(np.sum(c[1:N + 1] / n[:N] * psi) - L))
        print(f"  page {pg} h={h:4d} {name:8s}: " + ", ".join(f"N={N}: {e:.2e}" for N, e in zip(checks, errs)))

print("\nPart B: L(s, chi_-4) on the line, error |exp(sum)/L - 1|")
import mpmath
mpmath.mp.dps = 30
XMAX = 10 ** 8
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
primes = np.nonzero(sieve)[0].astype(np.float64)
chi = np.where(primes % 4 == 1, 1.0, np.where(primes % 4 == 3, -1.0, 0.0))
lp = np.log(primes)
xs = [10 ** e for e in range(3, 9)]
for t in (10.0, 25.0, 50.0):
    s = complex(0.5, t)
    Lex = complex(mpmath.dirichlet(mpmath.mpc(0.5, t), [0, 1, 0, -1]))
    for name, k in tapers:
        errs = []
        for x in xs:
            lx = math.log(x); tot = 0j
            for kk in range(1, 40):
                m = kk * lp <= lx
                if not m.any(): break
                u = kk * lp[m] / lx
                psi = taper(u, k)
                tot += np.sum(chi[m] ** kk * np.exp(-s * kk * lp[m]) / kk * psi)
            errs.append(abs(np.exp(tot) / Lex - 1))
        print(f"  t={t:4.0f} {name:8s}: " + ", ".join(f"x=1e{int(math.log10(x))}: {e:.2e}" for x, e in zip(xs, errs)))
