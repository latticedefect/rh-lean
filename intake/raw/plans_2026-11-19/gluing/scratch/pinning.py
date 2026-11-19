"""Quick test (not a receipt): how tightly positivity pins the prime weights (the lock's width).

Tom, 2026-11-19: "Yes, chase it" (what fixes the weights: unique factorization). gluing.py: with every prime at its weight
Λ(n) the photon-free form is just positive; one prime left out or doubled makes it negative by 0.02 … 1.1. Here, on the same
window (joint_weil's cosine span, ζ, photon-free), at the levels the basis resolves (N = 4, 5, 6):
  each prime ℓ's weight scaled by (1 + ε), the others exact: the interval of ε keeping λ ≥ 0;
  every prime scaled by one common (1 + ε): its interval;
  the odd integers (prime 2 removed: a system with unique factorization that is not all the integers) and the integers
  prime to 3: λ.
Run (repo root): sage -python intake/raw/plans_2026-11-19/gluing/scratch/pinning.py
"""
import os, sys, math
import numpy as np
from scipy.linalg import null_space
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gluing as gl   # noqa: E402  (re-runs gluing.py's tables first)

print('\n--- pinning ---', flush=True)
for N in (4, 5, 6):
    W = gl.jw.Window(math.log(N), 'cosine'); Z = null_space(W.M0[None, :]); A = W.archzeta(); lam = gl.vonmangoldt(N)
    primes = [q for q in range(2, N) if lam[q] > 0 and all(q % d for d in range(2, int(q ** 0.5) + 1))]
    comb = {q: W.comb([n for n in range(2, N) if lam[n] > 0 and round(math.exp(lam[n])) == q],
                      [lam[n] for n in range(2, N) if lam[n] > 0 and round(math.exp(lam[n])) == q]) for q in primes}
    lmin = lambda w: gl.pf_min(A - sum(w[q] * comb[q] for q in primes), W, Z)[0]
    base = lmin({q: 1.0 for q in primes})

    def edge(f, sign):
        lo, hi = 0.0, 1.0
        while f(sign * hi) >= 0 and hi < 64: hi *= 2
        if hi >= 64: return float('inf')
        for _ in range(60):
            mid = (lo + hi) / 2
            if f(sign * mid) >= 0: lo = mid
            else: hi = mid
        return sign * lo
    out = []
    for q in primes:
        f = lambda e, q=q: lmin({p: (1 + e if p == q else 1.0) for p in primes})
        out.append(f'{q}: [{edge(f, -1):+.2e}, {edge(f, +1):+.2e}]')
    fc = lambda e: lmin({p: 1 + e for p in primes})
    print(f'N {N}: lambda {base:.3e}; one prime scaled by (1 + eps): ' + ', '.join(out) +
          f';  all primes by one (1 + eps): [{edge(fc, -1):+.2e}, {edge(fc, +1):+.2e}]', flush=True)
