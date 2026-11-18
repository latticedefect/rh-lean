# phi2_test.py -- quick test: u1 against GS(Phi''; Phi) on the window, and the pole moments c0, c1 predicted from Phi.
import json
import mpmath as mp
mp.mp.dps = 40
def f(u):
    return mp.nsum(lambda n: (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n ** 2 * mp.exp(2 * u)), [1, mp.inf])
def f2(u): return mp.diff(f, u, 2)
def leg(n, s):
    P = [mp.mpf(1), s]
    for k in range(2, n + 1): P.append(((2 * k - 1) * s * P[-1] - (k - 1) * P[-2]) / k)
    return P
rows = sorted([json.loads(l) for l in open('prime_J60_80.jsonl') if json.loads(l)['J'] == 80], key=lambda r: r['x'])
print('x | <u0,P0> | <u1,P1> | c0 obs, pred(P0) | c1 obs, pred(P1) | c1/c0 obs, pred-on-window')
for r in rows:
    x = r['x']; a = mp.log(x) / 2
    ip = lambda g, h: mp.quad(lambda w: g(w) * h(w), [-a, 0, a])
    nP = mp.sqrt(ip(f, f)); P0 = lambda w: f(w) / nP
    b = ip(f2, P0); n1 = mp.sqrt(ip(f2, f2) - b ** 2); P1 = lambda w: (f2(w) - b * P0(w)) / n1
    U = {}
    for tag in ('u0', 'u1'):
        coef = [mp.mpf(c) for c in r['coef_' + tag]]
        U[tag] = (lambda coef: (lambda w: mp.fsum(c * p for c, p in zip(coef, leg(2 * len(coef), w / a)[0::2]))))(coef)
    o0 = ip(U['u0'], P0); o1 = ip(U['u1'], P1)
    ch = lambda w: mp.cosh(w / 2)
    pc0 = ip(P0, ch); pc1 = ip(P1, ch)
    c0 = mp.mpf(r['c0']); c1 = mp.mpf(r['c1'])
    s0 = 1 if o0 > 0 else -1; s1 = 1 if o1 > 0 else -1
    print(f"x={x:2d} | {mp.nstr(abs(o0), 8)} | {mp.nstr(abs(o1), 8)} | {mp.nstr(s0 * c0, 7)}, {mp.nstr(pc0, 7)} | {mp.nstr(s1 * c1, 7)}, {mp.nstr(pc1, 7)} | "
          f"{mp.nstr(s0 * s1 * c1 / c0, 7)}, {mp.nstr(pc1 / pc0, 7)}")
