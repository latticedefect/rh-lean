# std_basis_check.py -- written at packaging (2026-10-27), not the agent's. kappa of Q_level at 5003 in the span basis itself (the standard eigenvalues of the matrix Q_ij = Q_level(g_i, g_j), i.e. the Lean's `matForm` coordinates)
# against the generalised count used in every table (eigenvalues against A0). An eigenvalue counts as resolved when |lambda| > 10 x its shift between the contour shifts at X = 5 and X = 6.
# Usage (from a work folder holding l5core.py, weil_5003.npz, weil_5003_x6.npz): sage -python std_basis_check.py
import numpy as np, sys
sys.path.insert(0, '.')
from l5core import SPANS, sub, gen_eig
W = np.load('weil_5003.npz'); W6 = np.load('weil_5003_x6.npz')
for tag in ('L/2', 'L/4', 'L/8'):
    for spn, idx in SPANS.items():
        A0 = sub(W[tag + '_A0'], idx); Q = sub(W[tag + '_Qlevel'], idx); Q6 = sub(W6[tag + '_Qlevel'], idx)
        ev = np.linalg.eigvalsh((Q + Q.T) / 2); ev6 = np.linalg.eigvalsh((Q6 + Q6.T) / 2)
        neg = [x for x in ev if x < 0]
        resolved = [x for x, y in zip(ev, ev6) if x < 0 and abs(x) > 10 * abs(x - y) + 1e-12]
        gneg = [x for x in gen_eig(Q, A0) if x < 0]
        print(tag, spn, "cond(A0) %.2e" % np.linalg.cond(A0), "standard negatives", ["%.4g" % x for x in neg], "resolved standard kappa", len(resolved), "generalised kappa", len(gneg))
