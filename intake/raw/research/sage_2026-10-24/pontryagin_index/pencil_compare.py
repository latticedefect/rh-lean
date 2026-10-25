"""
pencil_compare.py -- item F: compare the window forms Q_L with pencil-metric Gram matrices built from the level.

Inputs: pencil_level_<p>.npz (pencil_level.sage): over the Hecke orbit n, m = 1..N-1 of P in {photon 1, P0~, Peta~},
  E[m,n] = <B(m)P, B(n)P>, Pen_q[m,n] = <B(m)P, (4q - B(q)^2) B(n)P>  (array index k <-> n = k + 1).
Window side (joint_weil machinery, thesis normalization; NW = 4001, GL 600): Q_Z0 = arch108 - comb_0,
  Q_zeta = archzeta - comb_vonMangoldt, Q_eta = arch108 - comb_1, Comb_r, Pole = 2 M0 M0^T.
Candidates (q = 2 primary, q = 3 check):
  (lit) the literal recipe: one vector per basis function g_i, v_i = sum_{2<=n<N} w_i(n) B(n) P,
        w_i(n) = A_ii(log n)/sqrt n (A_ii = autocorrelation of g_i: the comb weight of g_i);
        Gram G_ij = Pen_q(v_i, v_j) = sum_{m,n} w_i(m) w_j(n) Pen_q[m,n].
  (bil) the bilinear (polarized) version: Bil_ij = sum_{2<=n<N} A_ij(log n) n^{-1/2} Pen_q(P, B(n) P)
        = a comb with Lambda(n) replaced by the level coefficient c_P(n) = Pen_q(P, B(n)P); bilinear in (g_i, g_j).
Comparison in L2-orthonormal coordinates (Nm = R^T R, X~ = R^-T X R^-1; basis-free within the span):
  best scalar c = <Q~, X~>_F / ||X~||_F^2, relative distance d = ||Q~ - c X~||_F / ||Q~||_F (d = 1: orthogonal,
  d = 0: proportional). Inertia of X by generalized eigenvalues against Nm, tol = 1e-9 max|eig|.
Usage: python3 pencil_compare.py  -> pencil_compare.json
"""
import os, sys, json, math, importlib.util
import numpy as np
from scipy.linalg import eigh, cholesky, solve_triangular

HERE = os.path.dirname(os.path.abspath(__file__))
JW = os.path.join(HERE, '..', 'joint_weil')
spec = importlib.util.spec_from_file_location('joint_weil', os.path.join(JW, 'joint_weil.py'))
jw = importlib.util.module_from_spec(spec); spec.loader.exec_module(jw)
spec2 = importlib.util.spec_from_file_location('pw', os.path.join(HERE, 'pontryagin_windows.py'))
pw = importlib.util.module_from_spec(spec2); spec2.loader.exec_module(pw)
LEVELS = (5003, 20021, 50021)


def ortho(X, R):
    Ri = solve_triangular(R, np.eye(R.shape[0]))      # R^-1
    return Ri.T @ X @ Ri


def compare(Q, X, R):
    Qt, Xt = ortho(Q, R), ortho(X, R)
    nx = np.sum(Xt * Xt)
    if nx == 0:
        return {'c': None, 'd': 1.0}
    c = float(np.sum(Qt * Xt) / nx)
    d = float(np.linalg.norm(Qt - c * Xt) / np.linalg.norm(Qt))
    return {'c': c, 'd': d}


def inert(X, Nm):
    ev = eigh(0.5 * (X + X.T), Nm, eigvals_only=True)
    tol = 1e-9 * float(np.max(np.abs(ev)))
    return [int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol))], ev


def run(p, kind):
    N, ns, lam, _ = jw.load_lambda(p)
    L = math.log(N)
    win = pw.make_window(L, kind, 'lo')
    Nm = win.Nm
    R = cholesky(Nm)                                   # Nm = R^T R
    TL = pw.true_lambdas(N)
    rowlam = {'Z0': np.concatenate([[0, 0], lam['0']]), 'eta': np.concatenate([[0, 0], lam['1']]), 'zeta': TL['zeta']}
    C = pw.combs(win, rowlam, {k: N - 1 for k in rowlam})
    K108, Kz = win.arch108(), win.archzeta()
    Q = {'Z0': K108 - C['Z0'], 'zeta': Kz - C['zeta'], 'eta': K108 - C['eta']}
    targets = {'Q_Z0': Q['Z0'], 'Q_zeta': Q['zeta'], 'Q_eta': Q['eta'], '-Comb_Z0': -C['Z0'], '-Comb_eta': -C['eta'],
               '-Pole': -win.pole, 'Arch108': K108}
    # window weights
    An = np.array([win.A(math.log(n)) for n in range(2, N)])          # (N-2, M, M)
    sq = np.sqrt(np.arange(2, N, dtype=float))
    Wlit = np.array([An[:, i, i] for i in range(win.M)]) / sq[None, :]  # (M, N-2): w_i(n)
    Z = np.load(os.path.join(HERE, 'pencil_level_%d.npz' % p))
    out = {'p': p, 'N': N, 'kind': kind, 'M': win.M}
    for P in ('photon', 'P0', 'Peta'):
        for q in (2, 3):
            Pen = Z['%s_Pen%d' % (P, q)]                       # (N-1, N-1), index k <-> n = k+1
            Pn = Pen[1:, 1:]                                   # n, m >= 2
            G = Wlit @ Pn @ Wlit.T
            cP = Pen[0, 1:]                                    # Pen(P, B(n)P), n = 2..N-1
            Bil = np.tensordot(cP / sq, An, axes=1)
            for nm, X in (('lit', G), ('bil', Bil)):
                key = '%s Pen%d %s' % (P, q, nm)
                ins, ev = inert(X, Nm)
                r = {'inertia': ins, 'eig_min': float(ev[0]), 'eig_max': float(ev[-1])}
                for tn, T in targets.items():
                    r['vs ' + tn] = compare(T, X, R)
                out[key] = r
        # photon: the rank-one direction s against the pole direction M0
        if P == 'photon':
            sig = Z['sigma'][2:N]
            s = Wlit @ sig                                      # v_i = s_i 1, s_i = sum_n w_i(n) sigma(n)
            Ni = np.linalg.solve(Nm, np.eye(win.M))
            cosang = float(abs(s @ Ni @ win.M0) / math.sqrt((s @ Ni @ s) * (win.M0 @ Ni @ win.M0)))
            ev, V = jw.geig(Q['Z0'], Nm)
            v0 = V[:, 0]
            # L2 cosine between the function sum_i (Nm^-1 s)_i g_i (the Riesz representer of s) and Q_Z0's lowest mode
            rs = Ni @ s
            cos_low = float(abs(rs @ Nm @ v0) / math.sqrt(rs @ Nm @ rs))
            ev2, V2 = jw.geig(Q['zeta'], Nm)
            cos_low_z = float(abs(rs @ Nm @ V2[:, 0]) / math.sqrt(rs @ Nm @ rs))
            out['photon: cos(s, M0) in the L2 dual metric'] = cosang
            out['photon: cos(Riesz(s), lowest eigvec of Q_Z0)'] = cos_low
            out['photon: cos(Riesz(s), lowest eigvec of Q_zeta)'] = cos_low_z
    return out


if __name__ == '__main__':
    res = {'conventions': __doc__}
    for kind in ('thesis', 'cosine'):
        for p in LEVELS:
            if not os.path.exists(os.path.join(HERE, 'pencil_level_%d.npz' % p)):
                print('missing pencil_level_%d.npz' % p); continue
            r = run(p, kind)
            res['%s_%d' % (kind, p)] = r
            print('=== p=%d N=%d %s M=%d' % (p, r['N'], kind, r['M']))
            for k, v in r.items():
                if isinstance(v, dict) and 'inertia' in v:
                    print('  %-18s inertia %-12s | d vs Q_Z0 %.4f  Q_zeta %.4f  Q_eta %.4f  -Comb_Z0 %.4f  -Comb_eta %.4f  -Pole %.4f  Arch %.4f'
                          % (k, v['inertia'], v['vs Q_Z0']['d'], v['vs Q_zeta']['d'], v['vs Q_eta']['d'],
                             v['vs -Comb_Z0']['d'], v['vs -Comb_eta']['d'], v['vs -Pole']['d'], v['vs Arch108']['d']))
                elif not isinstance(v, (dict, list)):
                    print('  %s: %s' % (k, v))
    json.dump(res, open(os.path.join(HERE, 'pencil_compare.json'), 'w'), indent=1, default=float)
    print('saved pencil_compare.json')
