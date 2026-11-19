"""Quick test (not a receipt): the memory stays, the coins flip.

Tom, 2026-11-19: "the codes, twist coinflip.. missing peice", "the dice becomes a coin flip but remembers what it was",
"does god flip coins and not roll dice". ym_gap's FlatCode: in their ℤ/2 sector a link is a bit, the partition function is a
code's weight enumerator and the duality is MacWilliams (= Poisson). gluing.py: with every prime at its weight the photon-free
form is just positive, and leaving one out or doubling one breaks it. Here: ζ's archimedean part (the phase, the memory) kept,
and each prime's stack of powers given a coin ε_p = ±1, the whole stack's sign at p (ε_p = −1: the twist at p, comb_p → −comb_p);
also the coin on the odd powers only (ε_p^m: the character value χ(p) = −1, so p^m enters with (−1)^m). For every pattern of
coins at levels N = 4, 5, 6, 8: the photon-free minimum. ζ is the pattern of all heads.
Run (repo root): sage -python intake/raw/plans_2026-11-19/gluing/scratch/coinflips.py
"""
import os, sys, math, itertools
import numpy as np
from scipy.linalg import null_space
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import gluing as gl   # its tables are not reprinted

for N in (4, 5, 6, 8):
    W = gl.jw.Window(math.log(N), 'cosine'); Z = null_space(W.M0[None, :]); A = W.archzeta(); lam = gl.vonmangoldt(N)
    primes = [q for q in range(2, N) if lam[q] > 0 and all(q % d for d in range(2, int(q ** 0.5) + 1))]
    pw = {q: [n for n in range(2, N) if lam[n] > 0 and round(math.exp(lam[n])) == q] for q in primes}
    def combs(eps, mode):
        C = np.zeros_like(A)
        for q in primes:
            for n in pw[q]:
                m = round(math.log(n) / math.log(q))
                s = eps[q] if mode == 'stack' else eps[q] ** m
                C += s * W.comb([n], [lam[n]])
        return C
    for mode in ('stack', 'character'):
        rows = []
        for signs in itertools.product((1, -1), repeat=len(primes)):
            eps = dict(zip(primes, signs))
            lm = gl.pf_min(A - combs(eps, mode), W, Z)[0]
            rows.append((''.join('+' if s > 0 else '-' for s in signs), lm))
        rows.sort(key=lambda r: -r[1])
        print(f'N {N} ({mode}; primes {primes}): ' + '  '.join(f'{p}: {v:+.2e}' for p, v in rows), flush=True)
