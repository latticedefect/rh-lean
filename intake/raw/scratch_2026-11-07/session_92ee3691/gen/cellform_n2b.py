# Is the n = 2 form still positive with K2 replaced by certified cell lower bounds on [0, T] and by its floor beyond T?
import math, numpy as np, sys
sys.path.insert(0, sys.argv[1])
from g2 import termKq, F
from scipy.special import eval_jacobi
from scipy.linalg import eigh
a = math.log(3) / 2; c2u = 1.41422 * 0.693148   # upper bound of sqrt2*log2
def kap(t):   # certified-style lower bound of k(t): k(0) > -5.39 plus 400 series terms
    return float(F(-537219, 100000) + sum(termKq(n, F(t).limit_denominator(10**6)) for n in range(400)))
def cosmax(lo, hi):
    L2 = math.log(2); k0 = math.ceil(lo * L2 / (2 * math.pi)); k1 = math.floor(hi * L2 / (2 * math.pi))
    return 1.0 if k1 >= k0 else max(math.cos(lo * L2), math.cos(hi * L2))
for dcell, T in ((0.125, 24.0), (0.0625, 24.0), (0.03125, 24.0)):
    edges = np.arange(0, T + 1e-9, dcell)
    lb = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        kl = kap(lo) - c2u * cosmax(lo, hi)
        lb.append(((hi ** 2 + .25) ** 2 if kl < 0 else (lo ** 2 + .25) ** 2) * kl)
    floorT = 0.02 * (T ** 2 + .25) ** 2           # K2_tail: w >= 0.02 (τ²+¼)² >= this beyond T
    xw, ww = np.polynomial.legendre.leggauss(3000); w = xw * a; wtw = ww * a
    xt, wt = np.polynomial.legendre.leggauss(16)
    tau = np.concatenate([lo + (xt + 1) * (hi - lo) / 2 for lo, hi in zip(edges[:-1], edges[1:])]); wtt = np.tile(wt * dcell / 2, len(edges) - 1)
    wlow = np.repeat(lb, 16)
    for J in (14, 22, 30):
        u = w / a
        Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)]); Phi /= np.sqrt((Phi ** 2) @ wtw)[:, None]
        N = (Phi * wtw) @ Phi.T
        G = (Phi * wtw) @ np.cos(np.outer(w, tau))
        low = (G * (wtt * wlow)) @ G.T                      # ∫_0^T ĥ² w⁻
        lowmass = (G * wtt) @ G.T                           # ∫_0^T ĥ²
        Qm = (low + floorT * (math.pi * N - lowmass)) / math.pi   # high part ≥ floorT ∫_T^∞ ĥ² = floorT(π‖h‖² − ∫_0^T ĥ²)
        print(f"cell {dcell}, J={J}: lambda_min(Q⁻, L2) = {eigh(Qm, N, eigvals_only=True)[:2]}")
