import math, numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
a = math.log(3) / 2; c2 = math.sqrt(2) * math.log(2)
xw, ww = np.polynomial.legendre.leggauss(3000); w = xw * a; wtw = ww * a
xt, wt = np.polynomial.legendre.leggauss(40); P = 0.25; T = 800.0
tau = np.concatenate([u + (xt + 1) * P / 2 for u in np.arange(0, T, P)]); wtt = np.tile(wt * P / 2, int(T / P))
K2 = psi(0.25 + 0.5j * tau).real - math.log(math.pi) - c2 * np.cos(tau * math.log(2))
for J in (14, 22, 30, 38):
    u = w / a
    Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)]); Phi /= np.sqrt((Phi ** 2) @ wtw)[:, None]
    N = (Phi * wtw) @ Phi.T; G = (Phi * wtw) @ np.cos(np.outer(w, tau)); M0 = (Phi * wtw) @ np.cosh(w / 2)
    Wf = 2 * np.outer(M0, M0) + (G * (wtt * K2)) @ G.T / math.pi
    Wpf = (G * (wtt * K2)) @ G.T / math.pi
    Q, _ = np.linalg.qr(M0[:, None], mode='complete'); Nn = Q[:, 1:]
    print(f"J={J}: lambda_min W_full (L2) = {eigh(Wf, N, eigvals_only=True)[:2]};  photon-free W (L2) = {eigh(Nn.T@Wpf@Nn, Nn.T@N@Nn, eigvals_only=True)[:2]}")
