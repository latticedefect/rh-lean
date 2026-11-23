# Quick test: twin primes over F_q[t] along the tower of finite fields, read as Frobenius cycles.
# A monic squarefree f of degree n over F_q factors as its Frobenius permutation on the roots: factor degrees = cycle type.
# f irreducible <=> Frobenius is an n-cycle. Twin pair: f and f + 1 both irreducible.
# Prediction (Bary-Soroker 2012; Sawin-Shusterman 2022): N2(q, n) = q^n / n^2 (1 + O(q^(-1/2))), and the pair of cycle types
# of (f, f + 1) becomes independent and uniform on S_n x S_n as q grows (monodromy S_n x S_n).
import itertools, math, sys
from collections import Counter

def mul(a, b, q):                      # coefficient tuples, low degree first
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % q
    return tuple(r)

def monic(d, q):                       # all monic polys of degree d, as tuples of length d + 1
    for c in itertools.product(range(q), repeat=d):
        yield tuple(c) + (1,)

def factor_types(q, N):                # types[d][f] = sorted factor degrees (None if not squarefree is not tracked)
    types = {0: {(1,): ()}}
    irred = {}
    for d in range(1, N + 1):
        t = {}
        for k in range(1, d):
            for g in irred[k]:
                for h, th in types[d - k].items():
                    f = mul(g, h, q)
                    if f not in t:
                        t[f] = tuple(sorted(th + (k,)))
        irred[d] = [f for f in monic(d, q) if f not in t]
        for f in irred[d]:
            t[f] = (d,)
        types[d] = t
    return types, irred

def mobius(n):
    r, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    return -r if m > 1 else r

def n_irred(q, k):
    return sum(mobius(k // d) * q ** d for d in range(1, k + 1) if k % d == 0) // k

def singular(q, D=12):                 # prod over primes P: (1 - 2/|P|) / (1 - 1/|P|)^2, deg P <= D
    # (1 - 2x)/(1 - x)^2 = 1 - (x/(1 - x))^2 with x = 1/|P|; summed in logs (log1p) so large |P| keep their precision
    s = 0.0
    for k in range(1, D + 1):
        x = 1.0 / q ** k
        s += n_irred(q, k) * math.log1p(-(x / (1 - x)) ** 2)
    return math.exp(s)

def partitions(n, m=None):
    m = n if m is None else m
    if n == 0:
        yield ()
        return
    for k in range(min(n, m), 0, -1):
        for p in partitions(n - k, k):
            yield (k,) + p

def class_prob(lam):                   # fraction of S_n with cycle type lam: 1 / z_lam
    z = 1
    for k, c in Counter(lam).items():
        z *= k ** c * math.factorial(c)
    return 1 / z

plan = [(3, 6), (5, 6), (7, 5), (11, 5), (13, 4), (17, 4), (19, 4), (23, 4), (29, 3), (31, 3), (37, 3), (41, 3), (43, 3)]
print(" q  n   N2(q,n)   q^n/n^2   ratio   S_q(sing.)  ratio/S_q   TV(cycle pair, S_n x S_n)")
for q, N in plan:
    types, irred = factor_types(q, N)
    for n in range(2, N + 1):
        tn = types[n]
        N2 = 0
        joint = Counter()
        tot = 0
        for f, tf in tn.items():
            g = (( f[0] + 1) % q,) + f[1:]
            tg = tn[g]
            if sum(tf) == n and sum(tg) == n:
                joint[(tf, tg)] += 1
                tot += 1
            if tf == (n,) and tg == (n,):
                N2 += 1
        pred = q ** n / n ** 2
        S = singular(q)
        parts = [tuple(sorted(p)) for p in partitions(n)]
        tv = 0.5 * sum(abs(joint[(a, b)] / q ** n - class_prob(a) * class_prob(b)) for a in parts for b in parts)
        print(f"{q:2d} {n:2d} {N2:9d} {pred:9.1f} {N2/pred:7.4f} {S:10.4f} {N2/pred/S:9.4f}   {tv:.4f}")
    sys.stdout.flush()
