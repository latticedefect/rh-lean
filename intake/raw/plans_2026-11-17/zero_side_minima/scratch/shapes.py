# shapes.py -- quick test: the window-space shapes of the PF minimiser and of the full form's two lowest eigenvectors
# u0, u1 (prime_J60_80.jsonl, J = 80), in the scaled variable s = w/a, phi(s) = sqrt(a) u(a s) (unit L2 norm on [-1, 1]).
import json, sys
import mpmath as mp
mp.mp.dps = 60
rows = [json.loads(l) for l in open('prime_J60_80.jsonl')]
rows = sorted([r for r in rows if r['J'] == int(sys.argv[1] if len(sys.argv) > 1 else 80)], key=lambda r: r['x'])


def leg(n, s):
    P = [mp.mpf(1), s]
    for k in range(2, n + 1): P.append(((2 * k - 1) * s * P[-1] - (k - 1) * P[-2]) / k)
    return P


def phi(coef, a, s):
    P = leg(2 * len(coef), s)
    return mp.sqrt(a) * mp.fsum(mp.mpf(c) * P[2 * i] for i, c in enumerate(coef))


grid = [mp.mpf(k) / 20 for k in range(0, 21)]
gl = mp.calculus.quadrature.GaussLegendre(mp)
for r in rows:
    x = r['x']; a = mp.log(x) / 2
    out = {}
    for tag in ('u0', 'u1', 'pf'):
        coef = r['coef_' + tag]
        f = lambda s: phi(coef, a, s)
        vals = [f(s) for s in grid]
        sgn = vals[0] >= 0
        if not sgn: vals = [-v for v in vals]; f0 = f; f = lambda s, f0=f0: -f0(s)
        integ = mp.quad(f, [-1, 0, 1])                 # int phi ds  (= ghat(0)/sqrt(a) up to sign)
        integ_c = mp.quad(lambda s: f(s) * mp.cosh(a * s / 2), [-1, 0, 1])
        m2 = mp.quad(lambda s: s ** 2 * f(s) ** 2, [-1, 0, 1])   # spread
        chg = sum(1 for i in range(len(vals) - 1) if (vals[i] >= 0) != (vals[i + 1] >= 0))
        out[tag] = (vals, integ, integ_c, m2, chg)
    print(f"x={x:2d}  int phi: u0 {mp.nstr(out['u0'][1], 6)} u1 {mp.nstr(out['u1'][1], 6)} ratio {mp.nstr(out['u1'][1] / out['u0'][1], 6)}"
          f" | with cosh(as/2): ratio {mp.nstr(out['u1'][2] / out['u0'][2], 6)} | <s^2>: u0 {mp.nstr(out['u0'][3], 5)} u1 {mp.nstr(out['u1'][3], 5)}"
          f" pf {mp.nstr(out['pf'][3], 5)} | sign changes on [0,1]: u0 {out['u0'][4]} u1 {out['u1'][4]} pf {out['pf'][4]}")
    for tag in ('u0', 'u1'):
        print('   ', tag, ' '.join(f"{float(v):+.3f}" for v in out[tag][0]))
