"""Quick test (not a receipt): does the hardest window sit at the turning point of the semilocal phase?

Tom, 2026-11-19: "Yes, reopen it" (Connes's semilocal test, cand_connes 2026-10-30, MIXED). Its RESULTS: at level x,
W_x = (1/π)∫₀^∞ ĝ(t)² Θ_S'(t) dt + 2M₀², Θ_S' = k − 2 Σ_{p∈S, m} log p · p^{−m/2} cos(m t log p), S = {∞} ∪ {p < x}, k the archimedean
density Re ψ(¼ + it/2) − log π (here with cand_connes's conventions, k = θ'·2 up to its factor); the Sonin square keeps the
positive part of Θ_S' and fails on the negative part. peak.py: the hardest photon-free window's |ĝ|² peaks at 7.644, 7.163,
6.935, 6.806, 6.719, 6.660, 6.583, 6.534, 6.501 at levels 3, 4, 5, 6, 7, 8, 10, 12, 14.
Here: Θ_S' on t ∈ [0, 40] at those levels (prime powers p^m < x), its value at 0, its first sign change from negative to positive
(the semilocal turning point), and the archimedean k's own (t₀ with θ'(t₀) = 0).
Run (repo root): sage -python intake/raw/plans_2026-11-19/gluing/scratch/semilocal_turn.py
"""
import math
import mpmath as mp

mp.mp.dps = 30
peaks = {3: 7.644490, 4: 7.163058, 5: 6.934913, 6: 6.806146, 7: 6.719333, 8: 6.660315, 10: 6.582697, 12: 6.534161, 14: 6.500811}


def k(t):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)


def theta_S(t, x):
    s = k(t)
    for p in range(2, int(x) + 1):
        if all(p % d for d in range(2, int(p ** 0.5) + 1)):
            m = 1
            while p ** m < x:
                s -= 2 * mp.log(p) * mp.mpf(p) ** (-mp.mpf(m) / 2) * mp.cos(m * t * mp.log(p))
                m += 1
    return s


def crossings(f, a=0.0, b=40.0, h=0.01):
    out, t, prev = [], a, f(a)
    while t < b:
        t2 = t + h; cur = f(t2)
        if prev < 0 <= cur: out.append(('up', float(mp.findroot(f, (t, t2), solver='bisect'))))
        elif prev >= 0 > cur: out.append(('down', float(mp.findroot(f, (t, t2), solver='bisect'))))
        prev, t = cur, t2
    return out


t0 = float(mp.findroot(lambda t: k(t), 6.3))
print(f'archimedean k alone: k(0) = {float(k(0)):+.4f}, turns positive at t0 = {t0:.6f} (2 pi = {2*math.pi:.6f})')
for x, pk in peaks.items():
    f = lambda t, x=x: theta_S(t, x)
    cr = crossings(f)
    first_up = next((c for d, c in cr if d == 'up'), None)
    neg_spans = []
    st = 0.0 if f(0.0) < 0 else None
    for d, c in cr:
        if d == 'up' and st is not None: neg_spans.append((st, c)); st = None
        elif d == 'down': st = c
    print(f'x {x:2d}: Theta_S\'(0) = {float(f(0.0)):+8.4f}; first turn to positive at {first_up:.4f}; hardest window peak {pk:.4f} '
          f'(peak − turn {pk - first_up:+.4f}); negative stretches in [0, 40]: ' + ', '.join(f'[{a:.2f}, {b:.2f}]' for a, b in neg_spans[:6]), flush=True)
