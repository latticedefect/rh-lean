"""golden_cx (registered: compute/receipts/2026-10-31_golden_cx/proposal.md).
c_x = lowest generalized eigenvalue of (W_{x^phi}(h(./phi)), W_x(h)) on photon-free windows h_j = bump * cos(T_j w).
Usage (from the repo root): sage -python compute/sage/golden_cx/golden_cx.py <out.json>"""
import sys, json, math
import numpy as np
from scipy.linalg import eigh, null_space
from scipy.special import psi
sys.path.insert(0, 'compute/sage/jitterbug')
import jb_core as jb

OUT = sys.argv[1]
PHI = (1 + math.sqrt(5)) / 2
tau, wts_t = jb.tau_grid()

def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return math.log(p) if m == 1 else 0.0
    return 0.0

def kernel(X):
    pr = np.zeros_like(tau)
    for n in range(2, int(X) + 1):
        if n < X:
            L = vm(n)
            if L: pr += L / math.sqrt(n) * np.cos(tau * math.log(n))
    return psi(0.25 + 0.5j * tau).real - math.log(math.pi) - 2 * pr

def forms(fun_list, A, X, nw=2400):
    xw, ww = np.polynomial.legendre.leggauss(nw)
    w = (xw + 1) / 2 * A; wts = ww / 2 * A
    F = np.array([f(w) for f in fun_list])                      # values on [0, A]
    Ghat = 2 * (F * wts) @ np.cos(np.outer(w, tau))              # cosine transforms on the tau grid
    m = kernel(X)
    W = (Ghat * (wts_t * m)) @ Ghat.T / math.pi
    M1 = 2 * (F * wts) @ np.cosh(w / 2)
    W = W + 2 * np.outer(M1, M1)
    G = 2 * (F * wts) @ F.T
    return W, M1, G

res = []
for x in [math.e, math.e ** 2]:
    a = math.log(x) / 2
    for N in [6, 8, 10, 12, 16, 20]:
        hs = [(lambda T: (lambda w: (1 - (w / a) ** 2) ** 4 * np.cos(T * w)))(j * math.pi / a) for j in range(N)]
        gs = [(lambda h: (lambda w: h(w / PHI)))(h) for h in hs]
        Wx, M1, G = forms(hs, a, x)
        Wy, _, _ = forms(gs, PHI * a, x ** PHI)
        Nf = null_space(M1[None, :])
        Wxr, Wyr, Gr = Nf.T @ Wx @ Nf, Nf.T @ Wy @ Nf, Nf.T @ G @ Nf
        lmin_Wx = float(eigh(Wxr, Gr, eigvals_only=True)[0])
        lmin_Wy = float(eigh(Wyr, Gr, eigvals_only=True)[0])
        try:
            cx = float(eigh(Wyr, Wxr, eigvals_only=True)[0]) if lmin_Wx > 0 else float('nan')
        except Exception as e:
            cx = float('nan')
        res.append({'x': x, 'N': N, 'lmin_Wx': lmin_Wx, 'lmin_Wy_on_stretched': lmin_Wy, 'c_x': cx})
        print('x=%.4f N=%2d  lmin(W_x|pf)=%.3e  lmin(W_xphi(h/phi))=%.3e  c_x=%s'
              % (x, N, lmin_Wx, lmin_Wy, ('%.3e' % cx)), flush=True)
json.dump(res, open(OUT, 'w'), indent=1)
