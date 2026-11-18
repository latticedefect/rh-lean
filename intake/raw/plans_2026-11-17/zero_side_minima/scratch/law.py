# law.py -- quick test: laws for lambda(x) fitted on x = 3..10 (or 4..10), predicting x = 11, 12.
# Data: the zero side at the largest J available (zs2_zero*.jsonl). Phi = Riemann's kernel, Xi(t) = 2 int_0^inf (2 Phi)(u) cos(tu) du,
# Phihat(a) = Phi(a)/||Phi||_{L2(R)}.
import json, glob, math
import mpmath as mp
mp.mp.dps = 40
rows = []
for fn in ['zs2_prime.jsonl', 'zs2_zero.jsonl'] + sorted(glob.glob('zs2_zero1*.jsonl')):
    try: rows += [json.loads(l) for l in open(fn)]
    except FileNotFoundError: pass
best = {}
for r in rows:
    if r['x'] not in best or r['J'] > best[r['x']]['J']: best[r['x']] = r
byJ = {}
for r in rows: byJ.setdefault(r['x'], {})[r['J']] = mp.mpf(r['rows'][-1]['lam_zs'])
def Phi(u):
    return mp.nsum(lambda n: (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n ** 2 * mp.exp(2 * u)), [1, mp.inf])
nP = mp.sqrt(mp.quad(lambda u: Phi(u) ** 2, [-3, 0, 3]))
xs = sorted(best)
data = {}
for x in xs:
    r = best[x]; a = mp.log(x) / 2
    data[x] = dict(J=r['J'], lpf=mp.mpf(r['rows'][-1]['lam_zs']), l0=mp.mpf(r['lam0']), l1=mp.mpf(r['lam1']), ph=Phi(a) / nP)
print('x | J | lambda_PF | lam0 | lam1 | Phihat(a) | lambda_PF/Phihat^4 | lam0 x^4/Phihat^4 | lam1/(lam0 (2 pi x)^4) | -log lambda_PF - 4 pi x + 9 log x')
for x in xs:
    d = data[x]
    print(f"{x:2d} | {d['J']} | {mp.nstr(d['lpf'], 5)} | {mp.nstr(d['l0'], 5)} | {mp.nstr(d['l1'], 5)} | {mp.nstr(d['ph'], 5)} | "
          f"{mp.nstr(d['lpf'] / d['ph'] ** 4, 4)} | {mp.nstr(d['l0'] * x ** 4 / d['ph'] ** 4, 4)} | {mp.nstr(d['l1'] / (d['l0'] * (2 * mp.pi * x) ** 4), 3)} | "
          f"{mp.nstr(-mp.log(d['lpf']) - 4 * mp.pi * x + 9 * mp.log(x), 5)}")
fitx = [x for x in xs if 4 <= x <= 10]
def lsq(X, Y):
    n = len(X); k = len(X[0])
    A = mp.matrix([[X[i][j] for j in range(k)] for i in range(n)]); b = mp.matrix(Y)
    sol = mp.lu_solve(A.T * A, A.T * b)
    res = [Y[i] - sum(X[i][j] * sol[j] for j in range(k)) for i in range(n)]
    return sol, res
laws = {
    'L1  log lam = 4 log Phihat(a) + C': (lambda x: [1], lambda x: mp.log(data[x]['lpf']) - 4 * mp.log(data[x]['ph'])),
    'L2  log lam = C + b log x - 4 pi x': (lambda x: [1, mp.log(x)], lambda x: mp.log(data[x]['lpf']) + 4 * mp.pi * x),
    'L3  log lam = C + b log x  (fixed-band Slepian: e^{-2 a Omega} = x^{-Omega})': (lambda x: [1, mp.log(x)], lambda x: mp.log(data[x]['lpf'])),
    'L4  log lam = C + b x  (free exponential rate)': (lambda x: [1, x], lambda x: mp.log(data[x]['lpf'])),
    'L5  log lam = C + b x + c log x': (lambda x: [1, x, mp.log(x)], lambda x: mp.log(data[x]['lpf'])),
}
print('\nfits on x = 4..10 (lambda_PF at the largest J); rms of log residual; predictions at 11, 12 against the zero side')
for name, (feat, targ) in laws.items():
    X = [feat(x) for x in fitx]; Y = [targ(x) for x in fitx]
    sol, res = lsq(X, Y)
    rms = mp.sqrt(sum(t ** 2 for t in res) / len(res))
    out = []
    for x in (11, 12):
        pred_t = sum(f * s for f, s in zip(feat(x), sol))
        if name.startswith('L1'): pred = mp.exp(pred_t + 4 * mp.log(data[x]['ph']))
        elif name.startswith('L2'): pred = mp.exp(pred_t - 4 * mp.pi * x)
        else: pred = mp.exp(pred_t)
        out.append(f"x={x}: {mp.nstr(pred, 4)} (zero side {mp.nstr(data[x]['lpf'], 4)}, ratio {mp.nstr(pred / data[x]['lpf'], 3)})")
    print(f"{name}: params {[mp.nstr(s, 5) for s in sol]}, rms {mp.nstr(rms, 3)} | " + '; '.join(out))
print('\nlambda_PF by J (zero side):')
for x in xs:
    print(x, ' '.join(f"J{J}:{mp.nstr(v, 6)}" for J, v in sorted(byJ[x].items())))
