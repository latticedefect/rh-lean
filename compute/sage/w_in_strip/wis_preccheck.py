# wis_preccheck.py -- node values at 256 vs 384 bits (the ball radii of Sage's polynomial evaluation are pessimistic at large
# rotation angles, so the midpoints are checked by recomputation at a higher precision).
import sys, numpy as np
for p in sys.argv[1:]:
    A = np.load("nodes_eta_%s.npz" % p); B = np.load("nodes_eta_%s_p384.npz" % p)
    for k in range(10):
        for s in ("gp", "gm"):
            a = A["b%d_%s" % (k, s)]; b = B["b%d_%s" % (k, s)]
            print(p, "band", k, s, "max |diff| / max |w g| = %.2e" % (np.max(np.abs(a - b)) / np.max(np.abs(b))), " max pointwise rel (|g|>1e-30 max) = %.2e" % np.max((np.abs(a - b) / np.abs(b))[np.abs(b) > 1e-30 * np.abs(b).max()]))
