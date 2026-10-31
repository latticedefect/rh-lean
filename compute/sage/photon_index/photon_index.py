"""photon_index (registered: compute/receipts/2026-10-30_photon_index/proposal.md).
Negative index of Weil window forms: zeta (with / without the pole square), L(s, chi_-4), Davenport-Heilbronn, and zeta with
deformed prime weights. Usage: sage -python photon_index.py <out.json>"""
import sys, json, math
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
OUT = sys.argv[1]; T = 300.0; FLOOR = -1e-9
xt, wt = np.polynomial.legendre.leggauss(60)
tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
def coeff(func, n):
    if func == 'DH': return [0.0, 1.0, KAPPA, -KAPPA, -1.0][n % 5]
    if func == 'L4': return [0.0, 1.0, 0.0, -1.0][n % 4]
    return 1.0
def Lam(func, N):
    L = np.zeros(N + 1); divs = [[] for _ in range(N + 1)]
    for d in range(1, N + 1):
        for m in range(2 * d, N + 1, d): divs[m].append(d)
    for n in range(2, N + 1): L[n] = coeff(func, n) * math.log(n) - sum(L[d] * coeff(func, n // d) for d in divs[n])
    return L
def basis(a, J):
    xw, ww = np.polynomial.legendre.leggauss(2400); w = (xw + 1) / 2 * a; wts_w = ww / 2 * a; u = w / a
    Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])
    Phi = Phi / np.sqrt(2 * (Phi ** 2) @ wts_w)[:, None]
    return w, wts_w, Phi, 2 * (Phi * wts_w) @ Phi.T, 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))
def forms(func, a, lam=1.0):
    J = int(40 + 30 * a); w, wts_w, Phi, G, Gh = basis(a, J)
    X = math.exp(2 * a); N = int(math.floor(X)) - (1 if X == math.floor(X) else 0)
    L = Lam(func, N); pr = np.zeros_like(tau)
    for n in range(2, N + 1):
        if L[n] != 0: pr += L[n] / math.sqrt(n) * np.cos(tau * math.log(n))
    if func == 'Z': k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    else:
        q = 5.0 if func == 'DH' else 4.0; k = math.log(q / math.pi) + psi(0.75 + 0.5j * tau).real
    Wnp = (Gh * (wts_t * (k - 2 * lam * pr))) @ Gh.T / math.pi
    M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    pole = 2 * np.outer(M0, M0) if func == 'Z' else 0 * Wnp
    return X, J, Wnp, Wnp + pole, G
def index(F, G):
    ev = eigh(F, G, eigvals_only=True); return int((ev < FLOOR).sum()), float(ev[0]), float(ev[1])
res = {'Z': [], 'L4': [], 'DH': [], 'deform': []}
for a in [0.5476366937, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0]:
    X, J, Wnp, W, G = forms('Z', a)
    i1, e1, f1 = index(Wnp, G); i0, e0, f0 = index(W, G)
    res['Z'].append({'x': X, 'J': J, 'index_without_pole': i1, 'lmin_without_pole': e1, 'second_without_pole': f1, 'index_W': i0, 'lmin_W': e0})
    print('Z  x=%6.2f  ind(W-pole)=%d (%.3f, next %.1e)  ind(W)=%d (%.1e)' % (X, i1, e1, f1, i0, e0), flush=True)
for func in ['L4', 'DH']:
    for a in [1.0, 1.5, 2.0]:
        X, J, Wnp, W, G = forms(func, a); i0, e0, f0 = index(W, G)
        res[func].append({'a': a, 'x': X, 'J': J, 'index_W': i0, 'lmin_W': e0, 'second_W': f0})
        print('%s a=%.1f  ind(W)=%d (%.3e, next %.1e)' % (func, a, i0, e0, f0), flush=True)
for lam in [1 - 1e-3, 1 - 1e-6, 1 + 1e-6, 1 + 1e-3]:
    X, J, Wnp, W, G = forms('Z', 1.5, lam)
    i1, e1, f1 = index(Wnp, G); i0, e0, f0 = index(W, G)
    res['deform'].append({'lam': lam, 'x': X, 'index_without_pole': i1, 'index_W': i0, 'lmin_W': e0, 'second_without_pole': f1})
    print('deform lam=%.6f  ind(W-pole)=%d  ind(W)=%d (lmin %.2e)' % (lam, i1, i0, e0), flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
