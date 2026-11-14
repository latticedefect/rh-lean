"""prime_innovation, check added after the run (not registered): the admissible interval at n = 5, spacing 0.05, against the
eigenvalues of the Toeplitz matrix through the block's last lag (an independent test of the bisection).
Usage: sage -python compute/sage/prime_innovation/check_interval.py <old_005.json>"""
import sys, json
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from prime_innovation import *
from mpmath import matrix, eigsy

mp.dps = 150
delta = mpf("0.05"); M = 37
r5 = json.load(open(sys.argv[1]))["n5"]
cw = vm_table(60)
base = base_column(delta, M); comb = comb_terms(delta, M, cw)
t = column(base, comb)
A = lambda u: delta * Bspl(8, u / delta)
lp = log(mpf(5)); k1 = r5["k1"]
cp, cm, c5 = mpf(r5["c_plus"]), mpf(r5["c_minus"]), cw[5]
h = (cp - cm) / 2
for label, c in (("true", c5), ("c+ - 0.1h", cp - h / 10), ("c+ + 0.1h", cp + h / 10), ("c- + 0.1h", cm + h / 10), ("c- - 0.1h", cm - h / 10)):
    tc = [t[k] - (c - c5) * A(k * delta - lp) for k in range(k1 + 1)]
    T = matrix(k1 + 1, k1 + 1)
    for i in range(k1 + 1):
        for j in range(k1 + 1):
            T[i, j] = tc[abs(i - j)]
    ev, V = eigsy(T)
    v = [V[i, 0] for i in range(k1 + 1)]
    sym = sum(abs(v[i] - v[k1 - i]) for i in range(k1 + 1)); anti = sum(abs(v[i] + v[k1 - i]) for i in range(k1 + 1))
    print(f"{label:>10}: lambda_min/T0 = {nstr(ev[0] / t[0], 6):>14}  bottom eigenvector {'even' if sym < anti else 'odd'}", flush=True)
