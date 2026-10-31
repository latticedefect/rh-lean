"""photon_norm (registered: compute/receipts/2026-10-30_photon_norm/proposal.md).
Photon-free positivity and the photon norm nu = c_req/2 for zeta (levels) and the Epstein jitterbug family.
Usage (from the repo root): sage -python compute/sage/photon_norm/photon_norm.py <out.json>"""
import sys, json, math, os
import numpy as np
from scipy.linalg import eigh, null_space
sys.path.insert(0, 'compute/sage/jitterbug')
import jb_core as jb
from scipy.special import psi
OUT = sys.argv[1]; FLOOR = -1e-9
tau, wts_t = jb.tau_grid()
def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0
def analyse(F, m, G):
    N = null_space(m[None, :])
    lf = float(eigh(N.T @ F @ N, N.T @ G @ N, eigvals_only=True)[0])
    lm = lambda c: eigh(F + c * np.outer(m, m), G, eigvals_only=True)[0]
    if lf < FLOOR: return lf, float('inf'), float(lm(2.0))
    lo, hi = 0.0, 1.0
    while lm(hi) < FLOOR and hi < 1e6: hi *= 2
    if lm(hi) < FLOOR: return lf, float('inf'), float(lm(2.0))
    if lm(lo) >= FLOOR: return lf, 0.0, float(lm(2.0))
    for _ in range(60):
        mid = (lo + hi) / 2
        if lm(mid) >= FLOOR: hi = mid
        else: lo = mid
    return lf, hi, float(lm(2.0))
res = {'zeta': [], 'jitterbug': []}
for a in [0.5476366937, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0]:
    J = int(40 + 30 * a); w, wts_w, Phi, G = jb.window_basis(a, J)
    X = math.exp(2 * a); pr = np.zeros_like(tau)
    for n in range(2, int(X) + 1):
        if n < X:
            L = vm(n)
            if L: pr += L / math.sqrt(n) * np.cos(tau * math.log(n))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    F, _ = jb.form_matrix(k - 2 * pr, w, wts_w, Phi, tau, wts_t, pole=False)
    m = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    lf, creq, lW = analyse(F, m, G)
    res['zeta'].append({'x': X, 'J': J, 'lambda_free': lf, 'c_req': creq, 'nu': creq / 2, 'lmin_W': lW})
    print('zeta x=%6.2f  lambda_free=%.2e  c_req=%.6f  nu=%.6f  lmin(W)=%.1e' % (X, lf, creq, creq / 2, lW), flush=True)
for a in [1.5, 2.0]:
    J = int(40 + 30 * a); w, wts_w, Phi, G = jb.window_basis(a, J)
    m = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    for t in [round(0.1 * i, 1) for i in range(11)]:
        L = jb.lam_general(1.0, t, a); D = jb.disc(1.0, t)
        mt = jb.kernel_epstein(tau, D) - 2 * jb.prime_sum(L['U'], L['Lam'], tau)
        F, _ = jb.form_matrix(mt, w, wts_w, Phi, tau, wts_t, pole=False)
        lf, creq, lW = analyse(F, m, G)
        kind = 'ok' if lW >= FLOOR else ('photon-free failure' if lf < FLOOR else 'payment failure')
        res['jitterbug'].append({'a': a, 't': t, 'D': D, 'lambda_free': lf, 'c_req': creq, 'nu': creq / 2, 'lmin_W': lW, 'kind': kind})
        print('jb a=%.1f t=%.1f  lambda_free=%.2e  nu=%s  lmin(W)=%.2e  %s' % (a, t, lf, ('%.6f' % (creq / 2)) if creq != float('inf') else 'inf', lW, kind), flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
