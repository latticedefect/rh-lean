# phi_test.py -- quick test: is the full form's lowest eigenvector u0 (prime_J60_80.jsonl, J = 80) Riemann's
# Phi(u) = sum_n (2 pi^2 n^4 e^{9u/2} - 3 pi n^2 e^{5u/2}) exp(-pi n^2 e^{2u}) (inverse transform of Xi), cut to [-a, a]?
import json
import mpmath as mp
mp.mp.dps = 40
def Phi(u):
    return mp.nsum(lambda n: (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n ** 2 * mp.exp(2 * u)), [1, mp.inf])
nP = mp.sqrt(mp.quad(lambda u: Phi(u) ** 2, [-3, 0, 3]))
print('||Phi||', nP, ' <u^2>_Phi', mp.quad(lambda u: u ** 2 * Phi(u) ** 2, [-3, 0, 3]) / nP ** 2, ' Phi(0)/||Phi||', Phi(0) / nP)
print('Xi(0) = int Phi =', mp.quad(Phi, [-3, 0, 3]), ' xi(1/2) =', mp.mpf(1)/2 * mp.mpf(1)/2 * (-mp.mpf(1)/4) * mp.pi ** (-mp.mpf(1)/4) * mp.gamma(mp.mpf(1)/4) * mp.zeta(mp.mpf(1)/2) * -1)
def leg(n, s):
    P = [mp.mpf(1), s]
    for k in range(2, n + 1): P.append(((2 * k - 1) * s * P[-1] - (k - 1) * P[-2]) / k)
    return P
rows = sorted([json.loads(l) for l in open('prime_J60_80.jsonl') if json.loads(l)['J'] == 80], key=lambda r: r['x'])
for r in rows:
    x = r['x']; a = mp.log(x) / 2
    for tag in ('u0',):
        coef = [mp.mpf(c) for c in r['coef_' + tag]]
        u = lambda w: mp.fsum(c * p for c, p in zip(coef, leg(2 * len(coef), w / a)[0::2]))
        sgn = 1 if u(0) > 0 else -1
        ov = sgn * mp.quad(lambda w: u(w) * Phi(w), [-a, 0, a])
        inwin = mp.sqrt(mp.quad(lambda w: Phi(w) ** 2, [-a, 0, a]))
        print(f"x={x:2d}  <u0, Phi/||Phi||> = {mp.nstr(ov / nP, 12)}   ||Phi on window||/||Phi|| = {mp.nstr(inwin / nP, 12)}  "
              f"1 - overlap = {mp.nstr(1 - ov / nP, 4)}   Phi(a)/||Phi|| = {mp.nstr(Phi(a) / nP, 4)}")
