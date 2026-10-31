"""jitterbug (registered: compute/receipts/2026-10-30_jitterbug/proposal.md).
lambda_min of the window form of Z_Q, Q = x^2 + t*x*y + c*y^2, window half-width a, several J.
Usage: sage -python jitterbug.py <c> <t> <a> <J1,J2,...> <out.json>"""
import sys, json, math, time
import numpy as np
from scipy.linalg import eigh
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from jb_core import *

c, t, a = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
Js = [int(x) for x in sys.argv[4].split(',')]
out = sys.argv[5]
t0 = time.time()
D = disc(c, t)
L = lam_general(c, t, a)
U, Lam = L['U'], L['Lam']
tau, wts_t = tau_grid()
k = kernel_epstein(tau, D)
pr = prime_sum(U, Lam, tau)
m = k - 2 * pr
res = dict(c=c, t=t, a=a, D=D, X=L['X'], nU=int(len(U)), nV=int(len(L['V'])), rmin=float(L['rmin']),
           abs_prime_weight=float(np.sum(np.abs(Lam) / np.sqrt(U))), secs_lam=round(time.time() - t0, 1), runs=[])
for J in Js:
    w, wts_w, Phi, Gram = window_basis(a, J)
    W, Ghat = form_matrix(m, w, wts_w, Phi, tau, wts_t)
    ev, V = eigh(W, Gram)
    gh = V[:, 0] @ Ghat
    sel = tau <= 120
    ts, gs = tau[sel], gh[sel]
    zs = [float(ts[i] - gs[i] * (ts[i + 1] - ts[i]) / (gs[i + 1] - gs[i])) for i in range(len(ts) - 1) if gs[i] * gs[i + 1] < 0]
    res['runs'].append(dict(J=J, lambda_=ev[:4].tolist(), gram_cond=float(np.linalg.cond(Gram)), ground_zeros_0_120=zs[:40]))
res['secs'] = round(time.time() - t0, 1)
json.dump(res, open(out, 'w'), indent=1)
print(c, t, a, 'nU', res['nU'], 'lambda_min', [r['lambda_'][0] for r in res['runs']], 'secs', res['secs'], flush=True)
