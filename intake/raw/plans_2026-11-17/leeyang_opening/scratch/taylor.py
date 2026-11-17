"""Quick test, not a receipt (candidate C4). Even Taylor coefficients of log Phi at 0. A sum sum_j c_j log cosh(eta_j u)
(c_j >= 0) has u^4 coefficient -sum c eta^4/12 < 0 and u^6 coefficient +sum c eta^6/45 > 0; adding gamma u^2 changes only u^2.
So log Phi + gamma u^2 = const + sum c_j log cosh(eta_j u) near 0 needs (log Phi)''''(0) < 0 and (log Phi)^(6)(0) > 0."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import mpmath as mp, sampled_polya as SP
mp.mp.dps = 120
g = lambda u: mp.log(SP.Phi(mp, u))
for n in (2, 4, 6, 8):
    print(n, mp.nstr(mp.diff(g, mp.mpf(0), n), 15))
