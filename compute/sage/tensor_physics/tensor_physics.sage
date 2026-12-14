# tensor_physics (2026-12-14). Tom: "how does my physics work tie to this now"; "can you write this up and test it please".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_tensor_physics/RUN.md):
#   QUESTION: (a) does Dwork's root pi (pi^(p-1) = -p, OpenAI's LocalData.pi) lie in Q_p(zeta_p), the field of the split
#   torus F_p^*, for every prime p <= 31 (Hensel test: u = -p/(zeta - 1)^(p-1) is = 1 mod (1 - zeta)), and is Q(pi)
#   isomorphic to Q(zeta_p) globally? (b) across one whole period of the boost, dilations s = 3^(j/200), j = 0..199, does
#   the band (X/s, 3X/s] carry log 3 = 2 eta up to (X/s)^(-1/2) at the true primes, X = 10^4 ... 10^7?
#   HYPOTHESIS: (a) u = 1 mod (1 - zeta) for every p <= 31, so pi in Q_p(zeta_p); globally Q(pi) = Q(zeta_p) only at
#   p = 2, 3. (b) sqrt(X/s) (S - log 3) bounded over the period, O(1) to O(log^2 X), no growth from 10^4 to 10^7.
#   REFUTES: (a) any p <= 31 with u != 1 mod (1 - zeta); (b) max_s |sqrt(X/s)(S - log 3)| growing by more than a factor
#   3 per decade of X.
#   NODES: (none)
#
# Run: sage compute/sage/tensor_physics/tensor_physics.sage > compute/receipts/2026-12-14_tensor_physics/log.txt 2>&1
# Deterministic. Hensel: y^(p-1) - u has the simple root y = 1 mod (1 - zeta) when u = 1 mod (1 - zeta), since p - 1 is
# prime to p; so pi = (zeta - 1) * y lies in Q_p(zeta_p) with pi^(p-1) = (zeta - 1)^(p-1) u = -p.

import math, time, subprocess
from bisect import bisect_right

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out(f"tensor_physics  sage {version()}  commit {COMMIT}")
out()

# (a) Dwork's root and the cyclotomic field
out("(a) Dwork's root pi, pi^(p-1) = -p: Hensel test in Q(zeta_p) at the prime (1 - zeta), and the global fields")
out(f"{'p':>3} {'v(u)':>5} {'v(u-1)':>7} {'pi in Q_p(zeta_p)':>18} {'disc Q(zeta_p)':>22} {'disc Q(pi)':>34} {'isomorphic':>10}")
okA = True
R.<x> = QQ[]
for p in prime_range(2r, 32r):
    if p == 2:
        # Q(zeta_2) = Q, 1 - zeta = 2, u = -2/(-1 - 1) = 1; pi = -2 in Q.
        out(f"{p:>3} {0:>5} {'inf':>7} {'True':>18} {1:>22} {1:>34} {'True':>10}")
        continue
    K.<z> = CyclotomicField(p)
    P = K.ideal(1 - z)
    u = -p / (z - 1) ^ (p - 1)
    vu = u.valuation(P)
    v1 = (u - 1).valuation(P) if u != 1 else Infinity
    inside = (vu == 0 and v1 >= 1)
    okA = okA and inside
    L = NumberField(x ^ (p - 1) + p, 'w')
    dK, dL = K.discriminant(), L.discriminant()
    if dK != dL:
        iso = False
    else:
        iso = L.is_isomorphic(K)
    out(f"{p:>3} {vu:>5} {str(v1):>7} {str(inside):>18} {str(factor(dK)):>22} {str(factor(dL)):>34} {str(iso):>10}")
out(f"check: u = 1 mod (1 - zeta) for every prime p <= 31: {okA}")
out(f"[{time.time() - T0:.1f}s]")
out()

# (b) The band across one period of the boost
out("(b) The band (X/s, 3X/s] across one boost period s = 3^(j/200): sqrt(X/s) (S - log 3), S = sum d_p log p, d_p = (p-1)/p^2")
LOG3 = math.log(3r)
J = 200r
out(f"{'X':>10} {'#primes<=3X':>12} {'min':>9} {'max':>9} {'mean':>9} {'max|.|':>9} {'log^2 X':>8} {'growth of max|.|':>17}")
prev = None
rows = []
for X in [10 ^ 4, 10 ^ 5, 10 ^ 6, 10 ^ 7]:
    X = int(X)
    P = prime_range(2r, 3r * X + 2r, py_ints=True)
    C = [0.0r]
    acc = 0.0r
    for p in P:
        acc += (p - 1.0r) / (float(p) * p) * math.log(p)
        C.append(acc)
    vals = []
    for j in range(J):
        s = 3.0r ** (j / float(J))
        lo, hi = X / s, 3r * X / s
        S = C[bisect_right(P, hi)] - C[bisect_right(P, lo)]
        vals.append(math.sqrt(X / s) * (S - LOG3))
    mx = max(abs(v) for v in vals)
    growth = "" if prev is None else f"{mx / prev:>17.3f}"
    out(f"{X:>10} {len(P):>12} {min(vals):>9.4f} {max(vals):>9.4f} {sum(vals) / J:>9.4f} {mx:>9.4f} "
        f"{math.log(X) ** 2r:>8.1f} {growth}")
    rows.append((X, mx))
    prev = mx
out(f"[{time.time() - T0:.1f}s]")
out()
out(f"total wall time {time.time() - T0:.1f}s")
