"""Quick test: overlap of the cosh representer G^{-1}c with the top eigenvector of the windowed prime operator
T = -sum Pr (even sector, J = 40), and T on the representer against T's top. sage -python overlap.py"""
import numpy as np, mpmath as mp
from fractions import Fraction
import residual_map as rm
mp.mp.dps = 40; nodes = rm.gl_nodes(mp, 300); _, d = rm.load(mp, "cache40_even.json", 40)
for xs in ("3", "4", "6", "10", "16", "36", "100"):
    L = rm.level(mp, 0, d, nodes, mp.mpf(Fraction(xs)), 40)
    G = rm.tonp(L["G"]); p = np.array([float(t) for t in L["p"]])
    T = -sum(rm.tonp(M) for M in L["Pr"].values())
    e, V = rm.gen_eig(T, G); v = V[:, -1]; r = np.linalg.solve(G, p)
    ov = (v @ G @ r) ** 2 / ((v @ G @ v) * (r @ G @ r))
    print(f"x={xs}: top(T) = {e[-1]:.4f}, T(rep) = {r @ T @ r / (r @ G @ r):.4f}, overlap^2(top, rep) = {ov:.4f}, "
          f"2c^TG^-1c = {2 * p @ r:.4f}, 4 sinh(a)(...) sealed slice 2*photonK(0)=8sinh(a/2)... psi½ = "
          f"{float(sum(mp.log(rm.mangoldt(m)) / mp.sqrt(m) for m in L['ms'])):.4f}")
