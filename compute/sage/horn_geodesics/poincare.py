"""V1: number of Coxeter-tree elements by word length (unpruned) vs the Steinberg growth series, W(2,3,n)."""
import sys
import numpy as np
import sympy as sp
from triangle import setup, tree

def series_counts(n, N):
    t, u = sp.symbols('t u')
    def Wp(m):  # Poincare polynomial of the dihedral group I2(m)
        return (1 + t) * sum(t**k for k in range(m))
    F = 1 - 3 / (1 + t) + 1 / Wp(2) + 1 / Wp(3) + 1 / Wp(n)
    Wu = sp.together(1 / F.subs(t, 1 / u))
    num, den = sp.fraction(sp.cancel(Wu))
    num = sp.Poly(num, u); den = sp.Poly(den, u)
    # power series num/den
    nc = [int(c) for c in reversed(num.all_coeffs())]
    dc = [int(c) for c in reversed(den.all_coeffs())]
    assert dc[0] != 0
    out = []
    for k in range(N + 1):
        s = nc[k] if k < len(nc) else 0
        for j in range(1, min(k, len(dc) - 1) + 1):
            s -= dc[j] * out[k - j]
        assert s % dc[0] == 0
        out.append(s // dc[0])
    return out

ok_all = True
for n in [int(a) for a in sys.argv[1:]]:
    env = setup(n)
    N = 22
    got = [0] * (N + 1)
    for level, M in tree(n, 0, env, maxlen=N):
        got[level] = M.shape[0]
    want = series_counts(n, N)
    ok = got == want
    ok_all &= ok
    print(n, "OK" if ok else "MISMATCH", got, want, flush=True)
print("V1", "PASS" if ok_all else "FAIL")
