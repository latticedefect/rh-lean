"""trace_zeta (quick test, 2026-11-18; Tom: "I bet it will trace out the zeta function with reflections"): does the trace of
the Hecke operators over a prime level, divided by the genus, trace out a zeta function as the level grows, and what does the
reflection (the Fricke involution W_q, the level's swap) carry?  Data: LMFDB traces (lmfdb/traces_2026-11-18.txt), summed over
the newforms of each level q and each Fricke sign w.  For each q: t(n) = tr T_n / g on S_2(Gamma_0(q)) (g = genus), and
r(n) = tr(W_q T_n) / g = (sum over w = +1 minus sum over w = -1) / g, the reflected trace.  Compared with [n is a square], the
coefficients of zeta(2s) = sum m^(-2s), and the Dirichlet series sum t(n) n^(-s) at s = 1, 2 against zeta(2s) truncated alike.
Pure Python, a quick test, not a receipt.  Usage (repo root): /usr/bin/python3 -I intake/raw/plans_2026-11-18/brandt_primes/scratch/trace_zeta.py"""
import math, os
here = os.path.dirname(os.path.abspath(__file__))
D = {}
for line in open(os.path.join(here, '..', 'lmfdb', 'traces_2026-11-18.txt')):
    if line.startswith('#') or not line.strip():
        continue
    q, w, *kv = line.split()
    D.setdefault(int(q), {})[int(w)] = {int(a): int(b) for a, b in (x.split(':') for x in kv)}
sq = lambda n: int(math.isqrt(n)) ** 2 == n
print('| q | genus | t(n) at n = 1, 4, 9, 16, 25, 36, 49, 64, 81, 100 | max |t(n)| off squares | r(1) = tr W/g | max |r(n)| | sum t(n)/n vs zeta(2) to n = 100 | sum t(n)/n^2 vs zeta(4) |')
for q in sorted(D):
    tot = {n: D[q][-1][n] + D[q][1][n] for n in range(1, 101)}
    refl = {n: D[q][1][n] - D[q][-1][n] for n in range(1, 101)}
    g = tot[1]
    t = {n: tot[n] / g for n in tot}
    off = max(abs(t[n]) for n in t if not sq(n))
    s1, s2 = sum(t[n] / n for n in t), sum(t[n] / n ** 2 for n in t)
    z1, z2 = sum(1 / m ** 2 for m in range(1, 11)), sum(1 / m ** 4 for m in range(1, 11))
    print(f"| {q} | {g} | {', '.join(f'{t[m*m]:.3f}' for m in range(1, 11))} | {off:.3f} | {refl[1]/g:.3f} | {max(abs(v) for v in refl.values())/g:.3f} | {s1:.4f} vs {z1:.4f} | {s2:.4f} vs {z2:.4f} |")
q = 9973
print(f"\nat q = {q}: tr T_n on the two Fricke sectors (w = -1 | w = +1) for n = 2, 3, 5, 7, 11: " +
      ', '.join(f"{n}: {D[q][-1][n]} | {D[q][1][n]}" for n in (2, 3, 5, 7, 11)))
