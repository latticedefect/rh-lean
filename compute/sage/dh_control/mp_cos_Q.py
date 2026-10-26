"""
mp_cos_Q.py -- 60-digit cosine-span forms Q = Arch - Comb for every function in funcs.py from mp_A_<N>.pkl (function-independent A-matrices from mp_cos_A.py).
  Q = A0 (const + 2 tail) + 2 I - 2 sum_{2<=n<N} Lambda(n) n^-1/2 A(log n)      (const: see funcs arch spec; same formulas as mp_window.py)
  geig against A0 (= Nm) by Cholesky; inertia at 10 x max|eig_fine - eig_coarse| (mp_window.py rule).  W = Q + 2 M0 M0^T for pole-bearing functions.
Usage: sage -python mp_cos_Q.py N   -> mp_Q_<N>.json
"""
import sys, json, pickle
import mpmath as mp
import funcs

N = int(sys.argv[1])
mp.mp.dps = 60
D = pickle.load(open('mp_A_%d.pkl' % N, 'rb'))
R = funcs.build(60)
NB = 16
L = D['L']

def consts(spec, tails):
    if spec[0] == 'C':
        return mp.log(mp.mpf(spec[1]) / (4 * mp.pi ** 2)) + 2 * mp.digamma(mp.mpf(1) / 2), 'C', tails['C']
    a, q = spec[1], spec[2]
    z0 = (mp.mpf(1) / 2 + a) / 2
    return mp.digamma(z0) + mp.log(mp.mpf(q) / mp.pi), 'R%d' % a, tails['R%d' % a]

def geig(Q, Nm):
    Lc = mp.cholesky(mp.matrix(Nm)); Li = mp.inverse(Lc)
    X = Li * mp.matrix(Q) * Li.T
    X = (X + X.T) / 2
    ev = mp.eigsy(X, eigvals_only=True)
    return sorted([ev[i] for i in range(len(ev))])

def form(level, nm):
    spec = R[nm]['arch']; lam = R[nm]['lam']
    c, key, tail = consts(spec, D['tails'])
    Lv = D['levels'][level]
    A0 = Lv['A0']; I = Lv['I'][key]
    Q = [[A0[i][j] * (c + 2 * tail) + 2 * I[i][j] for j in range(NB)] for i in range(NB)]
    for n, A in Lv['Acomb'].items():
        v = lam[n]
        if v != 0:
            f = 2 * v / mp.sqrt(n)
            for i in range(NB):
                for j in range(NB):
                    Q[i][j] -= f * A[i][j]
    M0 = Lv['M0']
    P = [[2 * M0[i] * M0[j] for j in range(NB)] for i in range(NB)]
    return Q, P, A0

out = {'N': N}
for nm in R:
    ev = {}
    for level in [x for x in ('fine', 'coarse') if x in D['levels']]:
        Q, P, A0 = form(level, nm)
        ev[level] = {'Q': geig(Q, A0)}
        if R[nm]['pole']:
            ev[level]['W'] = geig([[Q[i][j] + P[i][j] for j in range(NB)] for i in range(NB)], A0)
    rec = {}
    for which in ('Q', 'W'):
        if which not in ev['coarse']: continue
        if 'fine' in ev:
            ef, ec = ev['fine'][which], ev['coarse'][which]
            dev = max(abs(a - b) for a, b in zip(ef, ec))
        else:                                   # single (coarse) level: noise threshold fixed at 1e-30 (N=46 two-level deviation was <= 5e-38)
            ef = ev['coarse'][which]; dev = mp.mpf(10) ** -31
        neg = sum(1 for x in ef if x < -dev * 10); pos = sum(1 for x in ef if x > dev * 10)
        rec[which] = {'inertia': [pos, NB - pos - neg, neg], 'level_dev': mp.nstr(dev, 4),
                      'low3': [mp.nstr(x, 8) for x in ef[:3]], 'eig_fine': [mp.nstr(x, 20) for x in ef]}
    out[nm] = rec
    print('N=%d %-7s Q inertia %s dev %s low3 %s' % (N, nm, rec['Q']['inertia'], rec['Q']['level_dev'], rec['Q']['low3']) +
          ('   W inertia %s low3 %s' % (rec['W']['inertia'], rec['W']['low3']) if 'W' in rec else ''), flush=True)
json.dump(out, open('mp_Q_%d.json' % N, 'w'), indent=1)
