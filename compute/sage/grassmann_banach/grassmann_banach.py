"""grassmann_banach: prime-by-prime Grassmann approximants against the Banach door's hpos and hbanach.
Proposal: compute/receipts/2026-11-16_grassmann_banach/proposal.md (registered before the run).
Usage: sage -python grassmann_banach.py <outdir>"""
import sys, json, math, time, itertools
import numpy as np
import mpmath as mp
from numpy.polynomial import legendre as npleg
from scipy.linalg import eigh, null_space
from scipy.special import eval_legendre

out = sys.argv[1]
t0 = time.time()
LEVELS = list(range(2, 9))
NW = 3000
dtau = 0.02
tau = dtau * np.arange(0, 40001)          # 0 .. 800
mp.mp.dps = 20
kk = np.array([float(mp.re(mp.digamma(mp.mpf(1) / 4 + 0.5j * t))) for t in tau]) - math.log(math.pi)
xg, wg = npleg.leggauss(NW)

def primes_le(x):
    return [p for p in range(2, int(x) + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]

def bump(x):
    y = np.zeros_like(x); m = np.abs(x) < 1
    y[m] = np.exp(-1.0 / (1.0 - x[m] ** 2)); return y

def basis(w, a, J):
    x = w / a
    return np.array([bump(x) * eval_legendre(2 * j, x) for j in range(J)])

def nodes(lo, hi):
    return 0.5 * (hi - lo) * xg + 0.5 * (hi + lo), 0.5 * (hi - lo) * wg

def trap(f, Tmax):
    n = int(round(Tmax / dtau)) + 1
    g = f[..., :n]
    return dtau * (g.sum(-1) - 0.5 * (g[..., 0] + g[..., -1]))

def mats(n, J):
    a = math.log(n + 1) / 2
    w, ww = nodes(0.0, a)
    ph = basis(w, a, J)
    G = 2 * (ph * ww) @ ph.T
    m = 2 * (ph * ww) @ np.cosh(w / 2)
    gh = np.zeros((J, len(tau)))
    for s in range(0, len(tau), 2000):
        gh[:, s:s + 2000] = 2 * (ph * ww) @ np.cos(np.outer(w, tau[s:s + 2000]))
    prod = gh[:, None, :] * gh[None, :, :]
    K800 = trap(prod * kk, 800.0) / math.pi
    K400 = trap(prod * kk, 400.0) / math.pi
    Pl = trap(prod, 800.0) / math.pi
    def A(t):
        u, uw = nodes(-a, a - t)
        M = (basis(u, a, J) * uw) @ basis(u + t, a, J).T
        return 0.5 * (M + M.T)
    comb = {}
    for p in primes_le(n):
        C = np.zeros((J, J)); e = 1
        while p ** e <= n:
            C += math.log(p) * p ** (-e / 2) * A(e * math.log(p)); e += 1
        comb[p] = C
    return dict(a=a, G=G, m=m, K=K800, K400=K400, Pl=Pl, A0=A(0.0), comb=comb)

def rel(X, Y):
    return float(np.max(np.abs(X - Y)) / np.max(np.abs(Y)))

def restrict(M, Z):
    return Z.T @ M @ Z

res = {'levels': {}, 'controls': {}}
for J in (6, 9):
    for n in LEVELS:
        D = mats(n, J)
        Z = null_space(D['m'][None, :])
        B = restrict(D['G'], Z)
        P = primes_le(n)
        Wn = 2 * np.outer(D['m'], D['m']) + D['K'] - 2 * sum(D['comb'].values())
        rec = {'J': J, 'primes': P,
               'C1_plancherel': rel(D['Pl'], D['G']), 'C2_A0': rel(D['A0'], D['G']),
               'C4_cutoff': rel(D['K400'], D['K'])}
        def Qk(order, k):
            return 2 * np.outer(D['m'], D['m']) + D['K'] - 2 * sum((D['comb'][p] for p in order[:k]), np.zeros_like(D['G']))
        # H1 (increasing order) and every order
        lam = []
        for k in range(len(P) + 1):
            ev, V = eigh(restrict(Qk(P, k), Z), B)
            lam.append(float(ev[0]))
        rec['lambda_increasing'] = lam
        rec['C3_target_lambda'] = lam[-1]
        allord = {}
        for order in itertools.permutations(P):
            lo = [float(eigh(restrict(Qk(list(order), k), Z), B, eigvals_only=True)[0]) for k in range(len(P) + 1)]
            # H2 for this order
            h2 = []
            for k in range(len(P)):
                Ek = restrict(Qk(list(order), k) - Wn, Z)
                Ek1 = restrict(Qk(list(order), k + 1) - Wn, Z)
                ev, V = eigh(Ek, B)
                if ev[0] < -1e-12 * max(1, abs(ev[-1])) and ev[-1] > 1e-12 * max(1, abs(ev[0])):
                    u, v = V[:, 0], V[:, -1]
                    th = math.atan(math.sqrt(-ev[0] / ev[-1]))
                    g = math.cos(th) * u + math.sin(th) * v
                    h2.append({'k': k, 'Ek_indefinite': True, 'Ek_eigs': [float(ev[0]), float(ev[-1])],
                               'witness_Ek': float(g @ Ek @ g), 'witness_Ek1': float(g @ Ek1 @ g),
                               'witness_coeffs': (Z @ g).tolist()})
                elif np.all(np.abs(ev) < 1e-14):
                    h2.append({'k': k, 'Ek_zero': True})
                else:
                    s = 1.0 if ev[-1] > 0 else -1.0
                    r = eigh(Ek1, s * Ek, eigvals_only=True)
                    h2.append({'k': k, 'Ek_indefinite': False, 'sup_ratio': float(np.max(np.abs(r)))})
            fails = [h for h in h2 if (h.get('Ek_indefinite') and abs(h['witness_Ek1']) > 1e-10)
                     or (h.get('sup_ratio', 0) >= 1)]
            allord['-'.join(map(str, order))] = {'lambda': lo, 'h2': h2, 'h2_fails': len(fails) > 0}
        rec['orders'] = allord
        res['levels'][f'{n}_J{J}'] = rec
        print(n, J, 'C1 %.1e C2 %.1e C4 %.1e' % (rec['C1_plancherel'], rec['C2_A0'], rec['C4_cutoff']),
              'lambda', ['%.4f' % l for l in lam],
              'H2fail', {o: v['h2_fails'] for o, v in allord.items()}, flush=True)

def lv(J):
    return {k: v for k, v in res['levels'].items() if k.endswith(f'_J{J}')}
L9 = lv(9)
c1 = all(v['C1_plancherel'] < 1e-8 for v in L9.values())
c2 = all(v['C2_A0'] < 1e-10 for v in L9.values())
c3 = all(v['C3_target_lambda'] >= -1e-8 for v in L9.values())
c4 = all(v['C4_cutoff'] < 1e-9 for v in L9.values())
minlam = min(min(v['lambda_increasing']) for v in L9.values())
h1 = 'POS' if minlam >= -1e-8 else ('NEG' if minlam < -1e-6 else 'UNDECIDED')
h2 = 'NEG' if any(v['orders']['-'.join(map(str, v['primes']))]['h2_fails'] for v in L9.values()) else 'POS'
h2p = 'NEG' if any(all(o['h2_fails'] for o in v['orders'].values()) for v in L9.values()) else 'POS'
ctrl = c1 and c2 and c3 and c4
if not ctrl: verdict = 'INCONCLUSIVE'
elif h1 == 'POS' and (h2 == 'POS' or h2p == 'POS'): verdict = 'POS'
elif h1 == 'NEG' or h2p == 'NEG': verdict = 'NEG'
else: verdict = 'INCONCLUSIVE'
res['controls'] = dict(C1=c1, C2=c2, C3=c3, C4=c4)
res['H1'] = h1; res['H1_min_lambda'] = minlam; res['H2'] = h2; res['H2prime'] = h2p; res['VERDICT'] = verdict
res['wall_s'] = time.time() - t0
print('controls', res['controls'], 'H1', h1, minlam, 'H2', h2, 'H2prime', h2p, 'VERDICT', verdict, 'wall %.0fs' % res['wall_s'])
import os; os.makedirs(out, exist_ok=True)
json.dump(res, open(os.path.join(out, 'results.json'), 'w'), indent=1)
