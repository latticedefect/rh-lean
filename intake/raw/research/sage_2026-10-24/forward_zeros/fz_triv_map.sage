# |F_p^0 - L0c| on a coarse grid (sigma = grid[::5] in [0,2], t = grid[::50], step 1.0) for the trivial row.
# Usage: sage fz_triv_map.sage > triv_map.log   (needs grid_<p>.npz). Rows: p, sigma, then |F-L0c| at t = 0.011, 1.011, ..., 40.011.
import sys, os; sys.path.insert(0, os.getcwd())
import numpy as np
from fz_common import *
pari.set_real_precision(30)
Zk_i = pari.lfuninit(pari('lfuncreate(x^2+x+1)'), [1, 2.1, 41])
for p in (5003, 20021, 50021):
    G = np.load("grid_%d.npz" % p); SIG = G["SIG"][::5]; TT = G["TT"][::50]
    V = G["Lam_triv"][::5, ::50] / gamma_fac(p, SIG[:, None] + 1j * TT[None, :]) / 6
    for i, a in enumerate(SIG):
        if not (0 <= a <= 2): continue
        row = []
        for j, b in enumerate(TT):
            s_ = CC(a, b)
            L = pari.lfun(Zk_i, s_) * (1 + 2 * 4 ** (-s_)) * (1 - 3 ** (-s_) + 3 * 9 ** (-s_)) - 36 / (p - 1) * pari.zeta(s_) * pari.zeta(s_ - 1) * (1 - p ** (1 - s_))
            row.append(abs(V[i, j] - complex(L)))
        print(p, "%.3f" % a, " ".join("%.0e" % x for x in row))
