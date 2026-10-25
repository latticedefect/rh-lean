# 21_lee_yang_zeros_on_the_circle.sage  (2026-09-03)
# Re-verifies write-up §7 (thesis receipts experiments/sage/ch14_number_theory/204_ising_lee_yang.sage,
# experiments/sage/ch04_substrate/240d_lee_yang_T3.sage): the Ising partition function on the Brandt graph
# with couplings T_q(i,j) >= 0 (Eichler), Z(beta, z) = sum_sigma exp(beta sigma^T T_q sigma) z^{sum sigma},
# multiplied by z^15 to a degree-30 polynomial; its 30 zeros and their moduli (Lee-Yang 1952: all on |z| = 1
# for ferromagnetic couplings), at q in {2, 3, 5, 7} and beta in {0.1, 0.3, 1.0}.  Numbers only.
from sage.all import *
import numpy as np

B = BrandtModule(167); n = 15
configs = np.array([[1 if (c >> i) & 1 else -1 for i in range(n)] for c in range(2**n)], dtype=float)
mags = configs.sum(axis=1).astype(int)
print("q | beta | #zeros | max | |z| - 1 | | #zeros with | |z|-1 | < 1e-6")
for q in [2, 3, 5, 7]:
    T = np.array(B.hecke_matrix(q), dtype=float)
    assert np.min(T) >= 0
    energies = np.einsum('ci,ij,cj->c', configs, T, configs)
    for beta in [0.1, 0.3, 1.0]:
        w = np.exp(beta*(energies - energies.max()))     # rescaled weights (overall factor irrelevant to zeros)
        coeffs = np.zeros(2*n + 1)
        for M in range(-n, n + 1, 2):
            coeffs[M + n] = w[mags == M].sum()
        roots = np.roots(coeffs[::-1])                  # numpy wants highest degree first
        dev = np.abs(np.abs(roots) - 1)
        print("%d | %.1f | %d | %.2e | %d" % (q, beta, len(roots), dev.max(), int(np.sum(dev < 1e-6))))
