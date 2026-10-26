"""
fl_windows.py -- float64 window forms Q = Arch - Comb for any function in funcs.py, on the thesis / cosine / HF spans.
Machinery: jw_copy.py = verbatim copy of joint_weil.py (Window, basis, geig); only the archimedean kernel is generalised
(Gamma_C conductor q, Gamma_R(s+a) conductor q) and the Lambda lists come from funcs.py.  Tolerance rule of pontryagin_windows.py:
two resolutions (NW, GL) = (4001, 600) / (8001, 1200); tol = max(100 max|eig_hi - eig_lo|, 1e-15 cond(Nm) max|eig|).
Usage: sage -python fl_windows.py N kinds funcnames [omega_c]   e.g. fl_windows.py 46 thesis,cosine all
"""
import sys, math, json, time
import numpy as np
from scipy.special import digamma
import jw_copy as jw
import funcs

_basis_orig = jw.basis
HF = {'omega_c': None}

def basis_ext(L, kind):
    if kind == 'hf':
        delta = min(L / 4.0, 0.25)
        beta = lambda w: jw.smooth_step((L / 2.0 - np.abs(w)) / delta)
        oc = HF['omega_c']
        oms = [oc + 2 * math.pi * j / L for j in range(-3, 4)]
        fns = [lambda w, om=om: np.cos(om * w) * beta(w) for om in oms]
        return fns, ['cos(%.2f w)b' % om for om in oms]
    return _basis_orig(L, kind)
jw.basis = basis_ext


def arch(win, spec):
    A0, tt, wt, L = win.A0, win.tt, win.wt, win.L
    if spec[0] == 'C':
        q = spec[1]; z0 = 0.5
        w = np.exp(-z0 * tt) / -np.expm1(-tt)
        tail = sum(math.exp(-(z0 + k) * L) / (z0 + k) for k in range(300))
        const = math.log(q / (4 * math.pi ** 2)) + 2 * digamma(0.5)
    else:
        a, q = spec[1], spec[2]; z0 = (0.5 + a) / 2
        w = np.exp(-2 * z0 * tt) / -np.expm1(-2 * tt)
        tail = sum(math.exp(-(2 * z0 + 2 * k) * L) / (2 * z0 + 2 * k) for k in range(300))
        const = digamma(z0) + math.log(q / math.pi)
    f = (A0[None] - win.At) * w[:, None, None]
    integral = np.tensordot(wt, f, axes=1)
    return A0 * const + 2 * (integral + A0 * tail)


def comb(win, lam, N):
    C = np.zeros((win.M, win.M))
    for n in range(2, N):
        l = lam[n]
        if l != 0.0 and math.log(n) < win.L:
            C += l / math.sqrt(n) * win.A(math.log(n))
    return 2 * C


def make_window(L, kind, res):
    nw, ntgl = {'lo': (4001, 600), 'hi': (8001, 1200)}[res]
    jw.NT_GL = ntgl
    return jw.Window(L, kind, nw=nw)


def inertia(ev, tol):
    return [int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol))]


def run(N, kind, names, R, tag=''):
    L = math.log(N)
    wins = {res: make_window(L, kind, res) for res in ('lo', 'hi')}
    out = {}
    condN = float(np.linalg.cond(wins['hi'].Nm))
    for nm in names:
        spec = R[nm]['arch']; lam = [float(x) for x in R[nm]['lam']]
        Q = {}
        for res, win in wins.items():
            Q[res] = arch(win, spec) - comb(win, lam, N)
        evh = jw.geig(Q['hi'], wins['hi'].Nm)[0]
        evl = jw.geig(Q['lo'], wins['lo'].Nm)[0]
        dev = float(np.max(np.abs(evh - evl)))
        tol = max(100 * dev, 1e-15 * condN * float(np.max(np.abs(evh))))
        rec = {'inertia_Q': inertia(evh, tol), 'tol': tol, 'eig_low3': [float(x) for x in evh[:3]], 'cond_Nm': condN,
               'eig': [float(x) for x in evh]}
        if R[nm]['pole']:
            Wh = Q['hi'] + wins['hi'].pole; Wl = Q['lo'] + wins['lo'].pole
            e1 = jw.geig(Wh, wins['hi'].Nm)[0]; e2 = jw.geig(Wl, wins['lo'].Nm)[0]
            tolw = max(100 * float(np.max(np.abs(e1 - e2))), 1e-15 * condN * float(np.max(np.abs(e1))))
            rec['inertia_W'] = inertia(e1, tolw); rec['tol_W'] = tolw; rec['eigW_low3'] = [float(x) for x in e1[:3]]
        out[nm] = rec
    return out


if __name__ == '__main__':
    N = int(sys.argv[1]); kinds = sys.argv[2].split(',')
    R = funcs.build(60)
    names = list(R) if sys.argv[3] == 'all' else sys.argv[3].split(',')
    if len(sys.argv) > 4: HF['omega_c'] = float(sys.argv[4])
    res = {}
    for kind in kinds:
        t0 = time.time()
        res[kind] = run(N, kind, names, R)
        for nm, r in res[kind].items():
            print('N=%d %-8s %-8s inertia(Q)=%s %s low3=%s  [%.0fs]' % (N, kind, nm, r['inertia_Q'],
                  ('inertia(W)=%s' % r['inertia_W']) if 'inertia_W' in r else '', ['%.4g' % x for x in r['eig_low3']], time.time() - t0), flush=True)
    json.dump(res, open('fl_N%d_%s%s.json' % (N, '_'.join(kinds), '_hf' if 'hf' in kinds else ''), 'w'), indent=1)
