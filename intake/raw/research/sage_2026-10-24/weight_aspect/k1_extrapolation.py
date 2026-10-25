"""
k1_extrapolation.py -- item (3), the weight-1 member of the tower (2026-10-24).
Arch_k(p) = arch_general(win, p, [(k-1)/2, (k+1)/2]) (kernel 2 Re psi(k/2 + i tau) + log(p/4 pi^2)). At k = 1 this is
Gamma_C(s): Arch_1(108) == Arch_108 of joint_weil (identity check). The signed least-squares fit of weight_tower.py is compared
with Lagrange extrapolation of k -> Arch_k(167) from k = 2, 4, ..., 12 to k = 1, plus the conductor shift log(108/167) A0.
Usage: python3 k1_extrapolation.py   -> k1_extrapolation.json, stdout
"""
import os, json, math, importlib.util
import numpy as np
from scipy.linalg import eigh
HERE = os.path.dirname(os.path.abspath(__file__))
def _imp(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
jw = _imp('joint_weil', os.path.join(HERE, '..', 'joint_weil', 'joint_weil.py'))
pw = _imp('pentagonal_weil', os.path.join(HERE, '..', 'pentagonal_rows', 'pentagonal_weil.py'))
KS = [2, 4, 6, 8, 10, 12]
lag = [float(np.prod([(1 - ki) / (kj - ki) for ki in KS if ki != kj])) for kj in KS]
def onb(X, Nm):
    ev, V = eigh(Nm); R = V @ np.diag(ev ** -0.5) @ V.T; return R @ X @ R
out = {'lagrange weights to k=1 from k=2..12': lag, 'sum': sum(lag)}
print('Lagrange weights (k=2..12 -> k=1):', np.round(lag, 3), 'sum', sum(lag))
for N in (46, 185):
    for kind in ('thesis', 'cosine'):
        win = jw.Window(math.log(N), kind); Nm = win.Nm
        A108 = win.arch108()
        A1_108 = pw.arch_general(win, 108.0, [0.0, 1.0])
        A = {k: pw.arch_general(win, 167.0, [(k - 1) / 2.0, (k + 1) / 2.0]) for k in KS}
        A1_167 = pw.arch_general(win, 167.0, [0.0, 1.0])
        ext = sum(l * A[k] for l, k in zip(lag, KS))
        nrm = np.linalg.norm(onb(A108, Nm))
        r = {'max|Arch_1(108) - Arch_108| (identity Gamma_C(s) = Gamma_R(s)Gamma_R(s+1))': float(np.max(np.abs(A1_108 - A108))),
             'rel ||Lagrange extrapolation - Arch_1(167)||': float(np.linalg.norm(onb(ext - A1_167, Nm)) / nrm),
             'rel ||Lagrange extrapolation + log(108/167) A0 - Arch_108||': float(np.linalg.norm(onb(ext + math.log(108 / 167.) * win.A0 - A108, Nm)) / nrm),
             'rel ||Arch_2(167) - Arch_108||': float(np.linalg.norm(onb(A[2] - A108, Nm)) / nrm),
             'min gen eig Arch_1(167), Arch_108, Arch_2(167)': [float(jw.geig(X, Nm)[0][0]) for X in (A1_167, A108, A[2])]}
        out['%s_%d' % (kind, N)] = r
        print(kind, N, {k: (round(v, 6) if isinstance(v, float) else [round(x, 4) for x in v]) for k, v in r.items()})
json.dump(out, open(os.path.join(HERE, 'k1_extrapolation.json'), 'w'), indent=1)
