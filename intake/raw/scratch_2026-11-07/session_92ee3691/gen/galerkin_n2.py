# size the Galerkin certificate for the n = 2 rung: Q(h) = (1/pi) ∫ ĥ² (τ²+¼)² K2, h on [-a, a], a = log 3 / 2
import math, numpy as np
from scipy.special import psi, eval_jacobi
from scipy.linalg import eigh
a = math.log(3) / 2; c2 = math.sqrt(2) * math.log(2)
xw, ww = np.polynomial.legendre.leggauss(3000); w = xw * a; wtw = ww * a
xt, wt = np.polynomial.legendre.leggauss(40)
T = 600.0; P = 0.5
tau = np.concatenate([u + (xt + 1) * P / 2 for u in np.arange(0, T, P)]); wtt = np.tile(wt * P / 2, int(T / P))
K2 = psi(0.25 + 0.5j * tau).real - math.log(math.pi) - c2 * np.cos(tau * math.log(2))
wgt = (tau ** 2 + 0.25) ** 2 * K2
for J in (6, 10, 14, 18, 22, 26):
    u = w / a
    Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])
    Phi /= np.sqrt((Phi ** 2) @ wtw)[:, None]
    N = (Phi * wtw) @ Phi.T                               # L² Gram (identity up to quadrature)
    Ghat = (Phi * wtw) @ np.cos(np.outer(w, tau))         # ĥ_j(τ) (even)
    A = (Ghat * (wtt * wgt)) @ Ghat.T / math.pi
    H2 = (Ghat * (wtt * (tau ** 2 + 0.25) ** 2)) @ Ghat.T / math.pi   # the H²-type norm the weight induces
    lamN = eigh(A, N, eigvals_only=True)[:3]; lamH = eigh(A, H2, eigvals_only=True)[:3]
    print(f"J={J}: lambda_min(A, L2) = {lamN}   lambda_min(A, H2) = {lamH}")
