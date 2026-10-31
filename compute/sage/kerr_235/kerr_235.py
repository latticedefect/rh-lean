"""kerr_235 (registered: compute/receipts/2026-10-31_kerr_235/proposal.md).
Photon-free positivity of zeta's window form with the comb restricted to the powers of a prime set S:
A the cell S = {2,3,5}; B the transfer S_P = {primes <= P}, P from 5 up to the largest prime below x.
Usage (from the repo root): sage -python compute/sage/kerr_235/kerr_235.py <out.json>"""
import sys, json, math
import numpy as np
from scipy.linalg import eigh, null_space
sys.path.insert(0, 'compute/sage/jitterbug')
import jb_core as jb
from scipy.special import psi
OUT = sys.argv[1]; FLOOR = -1e-9
tau, wts_t = jb.tau_grid()
def ppow(n):
    """(p, log p) if n is a prime power p^k, else None"""
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return (p, math.log(p)) if m == 1 else None
    return None
def is_prime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def lam_free(a, S):
    J = int(40 + 30 * a); w, wts_w, Phi, G = jb.window_basis(a, J)
    X = math.exp(2 * a); pr = np.zeros_like(tau)
    for n in range(2, int(X) + 1):
        if n < X:
            pp = ppow(n)
            if pp and pp[0] in S: pr += pp[1] / math.sqrt(n) * np.cos(tau * math.log(n))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    F, _ = jb.form_matrix(k - 2 * pr, w, wts_w, Phi, tau, wts_t, pole=False)
    m = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    N = null_space(m[None, :])
    return float(eigh(N.T @ F @ N, N.T @ G @ N, eigvals_only=True)[0]), X
res = {'A': [], 'B': []}
for a in [0.5476366937, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0]:
    lf, X = lam_free(a, {2, 3, 5})
    res['A'].append({'x': X, 'lambda_free': lf})
    print('A cell{2,3,5}  x=%6.2f  lambda_free=%.3e  %s' % (X, lf, 'ok' if lf >= FLOOR else 'NEG'), flush=True)
    primes = [p for p in range(2, int(X) + 1) if is_prime(p) and p < X]
    for P in [p for p in primes if p >= 5]:
        S = {p for p in primes if p <= P}
        lfP, _ = lam_free(a, S)
        res['B'].append({'x': X, 'P': P, 'lambda_free': lfP})
        print('B   x=%6.2f  S=primes<=%-2d  lambda_free=%.3e  %s' % (X, P, lfP, 'ok' if lfP >= FLOOR else 'NEG'), flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
