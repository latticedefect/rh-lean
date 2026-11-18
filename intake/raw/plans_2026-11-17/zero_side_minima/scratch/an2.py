# an2.py -- read zs2_prime.jsonl and zs2_zero.jsonl: lambda(x) by J, N-stability, q and c1/c0, per-zero decomposition
# of the zero-side minimiser (zeros 1..3000 + the smooth/Landau tail share). Quick test.
import json
import mpmath as mp
mp.mp.dps = 40
rows = [json.loads(l) for l in open('zs2_prime.jsonl')] + [json.loads(l) for l in open('zs2_zero.jsonl')]
zs = json.load(open('zeros.json'))
gam = [float(zs[str(n)]) for n in range(1, 3201)]
R = {(r['x'], r['J']): r for r in rows}
xs = sorted({r['x'] for r in rows}); Js = sorted({r['J'] for r in rows})
lam = lambda r: mp.mpf(r['rows'][-1]['lam_zs'])
print('== lambda(x) from the zero side (zeros 1..3000 + smooth tail), by J; and N = 1500 vs 3000')
print('x | ' + ' | '.join(f'J={J}' for J in Js) + ' | rel(J100->120) | rel(N1500 vs 3000) at max J')
for x in xs:
    vals = [R.get((x, J)) for J in Js]
    Jm = max(J for J in Js if (x, J) in R); rm = R[(x, Jm)]
    l15 = mp.mpf(rm['rows'][0]['lam_zs']); l30 = lam(rm)
    rel = (lam(R[(x, 100)]) / lam(R[(x, 120)]) - 1) if (x, 100) in R and (x, 120) in R else None
    print(f"{x:2d} | " + ' | '.join(mp.nstr(lam(v), 6) if v else '-' for v in vals)
          + f" | {mp.nstr(rel, 3) if rel is not None else '-'} | {mp.nstr(l15 / l30 - 1, 3)}")
print()
print('== full form at max J: lam0, lam1, lam2, c1/c0, q = lam_pf/lam1, two-level c0^2/(c0^2+c1^2)')
for x in xs:
    for J in Js:
        if (x, J) not in R: continue
        r = R[(x, J)]
        l0, l1, l2 = (mp.mpf(r[k]) for k in ('lam0', 'lam1', 'lam2')); c0, c1 = mp.mpf(r['c0']), mp.mpf(r['c1'])
        print(f"x={x:2d} J={J:3d} lam0 {mp.nstr(l0, 5)} lam1 {mp.nstr(l1, 5)} lam2 {mp.nstr(l2, 5)} |c1/c0| {mp.nstr(abs(c1 / c0), 7)} "
              f"q {mp.nstr(lam(r) / l1, 7)} two-level {mp.nstr(c0 ** 2 / (c0 ** 2 + c1 ** 2), 7)}")
print()


def stats(sh, smooth):
    s = [float(t) for t in sh]
    order = sorted(range(len(s)), key=lambda k: -s[k])
    cum = 0; K = {}
    for rank, k in enumerate(order):
        cum += s[k]
        for p in (0.5, 0.9, 0.95):
            if p not in K and cum >= p: K[p] = rank + 1
    # by height: smallest n with partial sum >= p
    cum = 0; H = {}
    for n, v in enumerate(s):
        cum += v
        for p in (0.5, 0.9):
            if p not in H and cum >= p: H[p] = n + 1
    w = sum(s)
    cen = sum(v * gam[n] for n, v in enumerate(s)) / w
    pk = max(range(len(s)), key=lambda k: s[k])
    pr = w ** 2 / sum(v * v for v in s)
    return s, K, H, cen, pk, pr, w


import math
def Ncount(T): return sum(1 for g in gam if g <= T)
print('== decomposition of the PF minimiser over the zeros (share = 2 ghat(gamma_n)^2 / lambda; tail = smooth+Landau share beyond zero 3000)')
print('x J | s1 | zeros 1..3000 | tail | K50 K90 K95 (by size) | n50 n90 (by height) | peak zero (height) | centroid height | PR | N(4 pi x)')
for x in xs:
    for J in Js:
        if (x, J) not in R: continue
        r = R[(x, J)]
        s, K, H, cen, pk, pr, w = stats(r['share_pf'], r['smooth_share_pf'])
        print(f"{x:2d} {J:3d} | {s[0]:.2e} | {w:.5f} | {float(r['smooth_share_pf']):.5f} | {K.get(0.5)} {K.get(0.9)} {K.get(0.95)} | "
              f"{H.get(0.5)} {H.get(0.9)} | {pk + 1} ({gam[pk]:.1f}) | {cen:.1f} | {pr:.1f} | {Ncount(4 * math.pi * x)}")
