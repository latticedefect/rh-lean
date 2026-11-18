"""Quick test: the joint prime operator T = -sum Pr off the photon (J = 40): its top on the pole complement, and the
off-pole residual with that diagonal, bottom_{p=0}(Ar) - top_{p=0}(T), both sectors. sage -python offpole.py"""
import numpy as np, mpmath as mp
from fractions import Fraction
import residual_map as rm
mp.mp.dps = 40; nodes = rm.gl_nodes(mp, 300)
data = {par: rm.load(mp, f"cache40_{'even' if par == 0 else 'odd'}.json", 40)[1] for par in (0, 1)}
print("| x | sector | ψ½ | top T | top T off pole | bottom Ar off pole | residual off pole |")
print("|---|---|---|---|---|---|---|")
for xs in ("5/2", "3", "4", "5", "6", "8", "10", "16", "36", "100"):
    for par in (0, 1):
        L = rm.level(mp, par, data[par], nodes, mp.mpf(Fraction(xs)), 40)
        G = rm.tonp(L["G"]); p = np.array([float(t) for t in L["p"]]); Ar = rm.tonp(L["Ar"])
        T = -sum(rm.tonp(M) for M in L["Pr"].values())
        tT = rm.gen_eig(T, G)[0][-1]; tTp = rm.perp_eig(T, G, p)[0][-1]; bA = rm.perp_eig(Ar, G, p)[0][0]
        psi = float(sum(mp.log(rm.mangoldt(m)) / mp.sqrt(m) for m in L["ms"]))
        print(f"| {xs} | {'even' if par == 0 else 'odd'} | {psi:.3f} | {tT:.3f} | {tTp:.3f} | {bA:+.3f} | {bA - tTp:+.3f} |")
