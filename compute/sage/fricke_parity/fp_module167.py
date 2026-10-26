"""fp_module167.py -- (ii) module-level pencil inertia on the W = +1 / -1 eigenspaces at p = 167 (from exp_hecke_generator/level_167.npz)
and the photon's W-parity.  -> fpm_167.json"""
import numpy as np, json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
z = np.load(os.path.join(HERE, '..', 'exp_hecke_generator', 'level_167.npz'))
u = z['u']; H = int(z['H']); Wp = [int(x) for x in z['Wperm']]; Dh = np.sqrt(u)
out = {'H': H, 'photon W-even (W 1 = 1)': bool(all(u[Wp[i]] == u[i] for i in range(H)))}
for q in (2, 3):
    B = z['B%d' % q]; Sq = (B * Dh[None, :]) / Dh[:, None]; Sq = (Sq + Sq.T) / 2
    G = 4 * q * np.eye(H) - Sq @ Sq
    for sgn, nm in ((1, 'W=+1'), (-1, 'W=-1')):
        basis = []; seen = set()
        for i in range(H):
            if i in seen: continue
            j = Wp[i]; seen |= {i, j}; v = np.zeros(H)
            if j == i:
                if sgn == 1: v[i] = 1; basis.append(v)
            else:
                v[i] = 1; v[j] = sgn; basis.append(v / math.sqrt(2))
        Bm = np.array(basis).T; ev = np.linalg.eigvalsh(Bm.T @ G @ Bm); tol = 1e-9 * np.max(np.abs(ev))
        out['pencil q=%d on %s (dim %d)' % (q, nm, Bm.shape[1])] = [int(np.sum(ev > tol)), int(np.sum(abs(ev) <= tol)), int(np.sum(ev < -tol))]
print(out); json.dump(out, open(os.path.join(HERE, 'fpm_167.json'), 'w'), indent=1)
