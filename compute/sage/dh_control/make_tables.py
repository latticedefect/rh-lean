import json, os, glob
Ns = [46, 185, 463]
names = ['zeta', 'eta', 'zK20', 'L2_20', 'chi-4', 'DH', 'B3', 'B0.5']
pole = {'zeta': 1, 'zK20': 1, 'B3': 1, 'B0.5': 1}
def fmt(i): return '(%d,%d,%d)' % tuple(i)
print('### float64 (thesis and cosine spans): inertia (n+,n0,n-) of Q [and of W = Q + Pole for pole-bearing]')
print('| function | span | N=46 | N=185 | N=463 |'); print('|---|---|---|---|---|')
F = {N: json.load(open('fl_N%d_thesis_cosine.json' % N)) for N in Ns}
for nm in names:
    for sp in ('thesis', 'cosine'):
        cells = []
        for N in Ns:
            r = F[N][sp][nm]
            c = fmt(r['inertia_Q']) + (' / W ' + fmt(r['inertia_W']) if 'inertia_W' in r else '')
            cells.append(c)
        print('| %s | %s | %s |' % (nm, sp, ' | '.join(cells)))
print()
print('### 60-digit cosine span (mp_window.py rule): inertia of Q [W], lowest eigenvalue of Q')
print('| function | N=46 | N=185 | N=463 |'); print('|---|---|---|---|')
M = {N: json.load(open('mp_Q_%d.json' % N)) for N in Ns if os.path.exists('mp_Q_%d.json' % N)}
for nm in names:
    cells = []
    for N in Ns:
        if N not in M: cells.append('n/a'); continue
        r = M[N][nm]
        c = fmt(r['Q']['inertia']) + (' / W ' + fmt(r['W']['inertia']) if 'W' in r else '') + ' ; lam1 = ' + r['Q']['low3'][0]
        cells.append(c)
    print('| %s | %s |' % (nm, ' | '.join(cells)))
