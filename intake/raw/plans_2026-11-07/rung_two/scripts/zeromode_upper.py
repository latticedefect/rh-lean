# Upper bound: exact window-space form  Q(g) = k(0)|g|^2 + 2 int_0^L (|g|^2 - A_g(t)) H(t) dt + 2|g|^2 int_L^oo H - sqrt2 log2 A_g(log 2)
# H(t) = e^{t/2}/(2 sinh t) (the throat's even modes), k(0) = psi(1/4) - log pi, L = log 3; Rayleigh-Ritz on even Legendre.
import numpy as np
from numpy.polynomial.legendre import leggauss, Legendre
from scipy.linalg import eigh, null_space
from mpmath import mp, psi, log as mlog, pi as mpi, quad, exp as mexp, sinh as msinh, inf
mp.dps = 30
L = float(mlog(3)); a = L/2; l2 = float(mlog(2)); S2 = np.sqrt(2)*l2
k0 = float(psi(0, mp.mpf(1)/4) - mlog(mpi))
tailH = float(quad(lambda t: mexp(t/2)/(2*msinh(t)), [mlog(3), 10, inf]))
H = lambda t: np.exp(t/2)/(2*np.sinh(t))
xw, ww = leggauss(160)                    # exact for polynomial integrands up to degree 319
def basis(N):
    return [Legendre.basis(2*i) for i in range(N)]
def A_mat(t, N, Pl):
    # A_ij(t) = int_{-a}^{a-t} p_i(w) p_j(w+t) dw,  p_i(w) = P_{2i}(w/a)
    lo, hi = -a, a - t
    w = (hi - lo)/2*xw + (hi + lo)/2; wq = ww*(hi - lo)/2
    Pi = np.array([p(w/a) for p in Pl]); Pj = np.array([p((w + t)/a) for p in Pl])
    return (Pi*wq) @ Pj.T
for N in [16, 24, 32]:
    Pl = basis(N)
    G = np.diag([2*a/(4*i + 1) for i in range(N)])
    # t-integral by Gauss-Legendre on [0, L]: integrand (G - A(t)) H(t) is smooth (A(t) - G = O(t))
    tx, tw = leggauss(200); t = (tx + 1)/2*L; twt = tw*L/2
    I = np.zeros((N, N))
    for tk, wk in zip(t, twt):
        I += wk*(G - A_mat(tk, N, Pl))*H(tk)
    Q = k0*G + 2*I + 2*tailH*G - S2*A_mat(l2, N, Pl)
    v = np.array([a*np.sum(ww*p(xw)*np.cosh(a*xw/2)) for p in Pl])
    P = null_space(v[None, :])
    ev = eigh(P.T @ Q @ P, P.T @ G @ P, eigvals_only=True)
    print("N=%-3d (degree <= %d) lambda_1(Q) <= %.9e   lambda_2 = %.5f" % (N, 2*N - 2, ev[0], ev[1]), flush=True)
