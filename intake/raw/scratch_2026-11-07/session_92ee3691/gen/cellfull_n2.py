# W_full(g) = 2 M0(g)^2 + (1/pi) ∫ ĝ² K2 on all level-3 windows, with K2 replaced by cell lower bounds on [0,T], floor beyond T
import math, numpy as np, sys
sys.path.insert(0, sys.argv[1])
from g2 import termKq, F
from scipy.special import eval_jacobi
from scipy.linalg import eigh
a = math.log(3) / 2; c2u = 1.41422 * 0.693148
def kap(t, k0):
    return float(F(k0) + sum(termKq(n, F(t).limit_denominator(10**6)) for n in range(400)))
def cosmax(lo, hi):
    L2 = math.log(2); k0 = math.ceil(lo * L2 / (2 * math.pi)); k1 = math.floor(hi * L2 / (2 * math.pi))
    return 1.0 if k1 >= k0 else max(math.cos(lo * L2), math.cos(hi * L2))
xw, ww = np.polynomial.legendre.leggauss(3000); w = xw * a; wtw = ww * a
for k0, dcell, T in ((F(-539,100), 0.125, 24.0), (F(-539,100), 0.0625, 24.0), (F(-537219,100000), 0.0625, 24.0), (F(-537219,100000), 0.03125, 24.0)):
    edges = np.arange(0, T + 1e-9, dcell)
    lb = np.array([kap(lo, k0) - c2u * cosmax(lo, hi) for lo, hi in zip(edges[:-1], edges[1:])])
    floorT = 0.02
    xt, wt = np.polynomial.legendre.leggauss(16)
    tau = np.concatenate([lo + (xt + 1) * (hi - lo) / 2 for lo, hi in zip(edges[:-1], edges[1:])]); wtt = np.tile(wt * dcell / 2, len(edges) - 1)
    wlow = np.repeat(lb, 16)
    for J in (14, 22, 30):
        u = w / a
        Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)]); Phi /= np.sqrt((Phi ** 2) @ wtw)[:, None]
        N = (Phi * wtw) @ Phi.T
        G = (Phi * wtw) @ np.cos(np.outer(w, tau))
        M0 = (Phi * wtw) @ np.cosh(w / 2)
        low = (G * (wtt * wlow)) @ G.T; lowmass = (G * wtt) @ G.T
        Wm = 2 * np.outer(M0, M0) + (low + floorT * (math.pi * N - lowmass)) / math.pi
        print(f"k0 {float(k0)}, cell {dcell}, J={J}: lambda_min(W_full⁻, L2) = {eigh(Wm, N, eigvals_only=True)[:2]}")
