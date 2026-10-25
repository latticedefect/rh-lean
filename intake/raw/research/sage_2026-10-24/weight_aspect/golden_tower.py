"""
golden_tower.py -- coordinator change (Tom, 2026-10-24) to items (2)-(3): golden levels vs controls.
Per level p (golden_tower.json) and k = 2..12, on the joint_weil spans at N = 46, 185:
  Arch_k(p) (kernel 2 Re psi(k/2 + i tau) + log(p/4 pi^2)); the identity-channel comb Comb_id (Lambda(q^2) = -log q, else 0:
  the harmonic/Sato-Tate average, exact for k >= 4 to 1e-4 at p = 167, weight_tower.py); the unweighted newform comb Comb_U,k(p)
  from the ES traces (k = 12: old part 2 tau(n) removed; q = p: U_p trace on the new space).
  Fits (relative Frobenius residual, L2-orthonormal coordinates): (A) Arch_108 by NNLS over Arch_k(p);
  (B) W_eta (window N: Lambda_eta of lambda_5003 / lambda_20021) by NNLS over Arch_k(p) - Comb_id; (C) same over Arch_k(p) - Comb_U,k(p).
  Golden 2x2 block: pencil values 4q - lambda^2 at q = 2 for a_2 in {-phi, 1/phi} (or {phi, -1/phi}) and its share 2/d of the
  k = 2 unweighted family.
Item (2) at the small golden levels p = 2 mod 3: N = p // 108 in {0, 1, 2, 3, 4}; for N >= 2, W_row/6 - W_eta on the window
  L = log N (cosine span; comb terms n < N are n = 2, 3 where S(n) = 0 = a_eta(n), so only the archimedean terms differ).
Usage: python3 golden_tower.py   -> golden_tower_weil.json, stdout
"""
import os, json, math, importlib.util
import numpy as np
from scipy.optimize import nnls
from scipy.linalg import eigh
HERE = os.path.dirname(os.path.abspath(__file__))
def _imp(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
jw = _imp('joint_weil', os.path.join(HERE, '..', 'joint_weil', 'joint_weil.py'))
pw = _imp('pentagonal_weil', os.path.join(HERE, '..', 'pentagonal_rows', 'pentagonal_weil.py'))
GT = json.load(open(os.path.join(HERE, 'golden_tower.json')))
KS = GT['ks']
PHI = (1 + 5 ** 0.5) / 2
def onb(X, Nm):
    ev, V = eigh(Nm); R = V @ np.diag(ev ** -0.5) @ V.T; return R @ X @ R
def pp_list(N):
    out = []
    for n in range(2, N):
        for q in range(2, n + 1):
            if n % q == 0:
                m, r = 0, n
                while r % q == 0: r //= q; m += 1
                if r == 1: out.append((n, q, m))
                break
    return out
def lam_U(rec, p, k, N):
    t = rec['traces'][str(k)]
    full = {int(n): float(eval(v)) for n, v in t['trace_full'].items()}
    lev1 = {int(n): float(eval(v)) for n, v in t['trace_level1'].items()}
    new = {n: full[n] - 2 * lev1[n] for n in full}       # p !| n; at n = p: U_p on old 2-space has trace tau(p) = lev1[p]
    if p in full: new[p] = full[p] - lev1[p]
    d = new[1]
    lam = {}
    for n, q, m in pp_list(N):
        if q == p:
            lam[n] = new[n] / (d * p ** ((k - 1) / 2.0)) * math.log(p); continue
        a2 = new[q ** (m - 2)] if m >= 2 else 0.0
        lam[n] = (new[n] - q ** (k - 1) * a2) / (d * q ** (m * (k - 1) / 2.0)) * math.log(q)
    return lam
out = {'levels': {}, 'row_small_levels': {}}
WIN = {}
for N, plam in ((46, 5003), (185, 20021)):
    for kind in ('thesis', 'cosine'):
        win = jw.Window(math.log(N), kind)
        _, ns, lam, _ = jw.load_lambda(plam)
        pp = pp_list(N)
        nsw = np.array([n for n, q, m in pp])
        Cid = win.comb(nsw, np.array([-math.log(q) if m == 2 else 0.0 for n, q, m in pp]))
        WIN[(N, kind)] = (win, win.arch108(), win.arch108() - win.comb(ns, lam['1']), Cid, nsw)
for ps, rec in sorted(GT['levels'].items(), key=lambda kv: int(kv[0])):
    p = int(ps)
    gold = rec['golden (2-dim orbit with a2 root of x^2 +- x - 1)']
    r = {'golden': gold, 'listed as': 'golden' if p in [int(v) for v in GT['golden_list']] else 'control', 'fits': {}}
    if gold:
        r['golden block pencil values 8 - a2^2 (q = 2)'] = [8 - PHI ** 2, 8 - PHI ** -2]
        r['golden block share of k=2 newform family 2/d'] = 2.0 / rec['traces']['2']['dim']
    for (N, kind), (win, A108, Weta, Cid, nsw) in WIN.items():
        Nm = win.Nm
        Ak = {k: pw.arch_general(win, float(p), [(k - 1) / 2.0, (k + 1) / 2.0]) for k in KS}
        CU = {k: win.comb(nsw, np.array([lam_U(rec, p, k, N)[n] for n in nsw])) for k in KS}
        def fit(mats, target):
            X = np.array([onb(M, Nm).ravel() for M in mats]).T; y = onb(target, Nm).ravel()
            c, res = nnls(X, y); return c.tolist(), float(res / np.linalg.norm(y))
        fA = fit([Ak[k] for k in KS], A108)
        fB = fit([Ak[k] - Cid for k in KS], Weta)
        fC = fit([Ak[k] - CU[k] for k in KS], Weta)
        r['fits']['%s_%d' % (kind, N)] = {'A: Arch_108 by Arch_k(p)': fA, 'B: W_eta by Arch_k - Comb_id': fB,
                                          'C: W_eta by Arch_k - Comb_U,k': fC,
                                          '||Comb_U,2 - Comb_id||/||Comb_id||': float(np.linalg.norm(onb(CU[2] - Cid, Nm)) / np.linalg.norm(onb(Cid, Nm)))}
    out['levels'][ps] = r
    f = r['fits']
    print('p=%3d %-7s golden=%-5s  A res (46t,46c,185t,185c) %s  c_2(46t) %.3f | B res %s | C res %s' % (
        p, r['listed as'], gold, ' '.join('%.4f' % f[w]['A: Arch_108 by Arch_k(p)'][1] for w in ('thesis_46', 'cosine_46', 'thesis_185', 'cosine_185')),
        f['thesis_46']['A: Arch_108 by Arch_k(p)'][0][0],
        ' '.join('%.4f' % f[w]['B: W_eta by Arch_k - Comb_id'][1] for w in ('thesis_46', 'cosine_46', 'thesis_185', 'cosine_185')),
        ' '.join('%.4f' % f[w]['C: W_eta by Arch_k - Comb_U,k'][1] for w in ('thesis_46', 'cosine_46', 'thesis_185', 'cosine_185'))))
# item (2) at small golden/control levels
for ps, rec in sorted(GT['levels'].items(), key=lambda kv: int(kv[0])):
    p = int(ps)
    if rec['p mod 3'] != 2: continue
    N = rec['N = p//108']
    rr = {'N': N, 'cells': rec['CM cells (with multiplicity)'], 'units': rec['units at cells'],
          'S(n)': rec.get('S(n) = P^* M(n) P, n = 0..max(N,2)'), 'golden': rec['golden (2-dim orbit with a2 root of x^2 +- x - 1)']}
    if N >= 2 and len(set(rec['CM cells (with multiplicity)'])) == 3:
        win = jw.Window(math.log(N), 'cosine'); Nm = win.Nm
        A108 = win.arch108(); Ap = pw.arch_general(win, float(p), [0.5, 1.5])
        D = Ap - A108
        rr.update({'L': math.log(N), 'log(p/108)': math.log(p / 108.0),
                   'W_eta (= Arch_108, empty comb) min/max eig': [float(jw.geig(A108, Nm)[0][0]), float(jw.geig(A108, Nm)[0][-1])],
                   'W_row/6 (= Arch_p) min eig': float(jw.geig(Ap, Nm)[0][0]),
                   'W_row/6 - W_eta min/max eig': [float(jw.geig(D, Nm)[0][0]), float(jw.geig(D, Nm)[0][-1])]})
    else:
        rr['window'] = 'N = %d: no window (L = log N <= 0)' % N if N < 2 else 'cells not distinct'
    out['row_small_levels'][ps] = rr
    print('item (2) p=%3d N=%d %s' % (p, N, {k: v for k, v in rr.items() if k not in ('cells', 'units')}))
json.dump(out, open(os.path.join(HERE, 'golden_tower_weil.json'), 'w'), indent=1, default=float)
