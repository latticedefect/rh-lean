import math, numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
a = math.log(3) / 2; t = math.log(2); c = math.sqrt(2) * math.log(2)
xw, ww = np.polynomial.legendre.leggauss(4000); w = xw * a; wtw = ww * a
xt, wt = np.polynomial.legendre.leggauss(40); P = 0.25; T = 800.0
tau = np.concatenate([u + (xt + 1) * P / 2 for u in np.arange(0, T, P)]); wtt = np.tile(wt * P / 2, int(T / P))
k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
edge = ((w >= t - a) & (w <= a)).astype(float)
for J in (14, 22, 30, 38):
    u = w / a
    Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)]); Phi /= np.sqrt((Phi ** 2) @ wtw)[:, None]
    N = (Phi * wtw) @ Phi.T; G = (Phi * wtw) @ np.cos(np.outer(w, tau)); M0 = (Phi * wtw) @ np.cosh(w / 2)
    Arch = (G * (wtt * k)) @ G.T / math.pi
    E = (Phi * (wtw * edge)) @ Phi.T
    sh = np.array([np.interp(w + t, w, p, left=0, right=0) for p in Phi]); A = (Phi * wtw) @ sh.T; A = (A + A.T) / 2
    Q, _ = np.linalg.qr(M0[:, None], mode='complete'); Nn = Q[:, 1:]
    r = lambda M: eigh(Nn.T @ M @ Nn, Nn.T @ N @ Nn, eigvals_only=True)[:2]
    print(f"J={J}: arch - 0.98*edge: {r(Arch - c * E)};  true weilForm 2 (arch - 0.98*A): {r(Arch - c * A)}")
