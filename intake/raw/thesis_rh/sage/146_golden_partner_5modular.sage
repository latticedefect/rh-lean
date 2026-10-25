"""
146_golden_partner_5modular.sage
The golden Leech's partner lattice L1 = (Lambda, trQ), trQ(v) = q(v) +
q(theta v), G1 = G + theta^T G theta (Nebe 2012: the associated
5-modular lattice of the golden structure; 145's sigma/theta rebuilt
deterministically, seed 145). Checks: G1 even, det = 5^12; min = 4
with 37800 minimal vectors (extremal 5-modular in dim 24: min = 4
saturates 2 + 2*floor(24/(2*4))/... Quebbemann bound min <= 4);
5-modularity as similarity (5*G1^-1 in the genus of G1: rescaled dual
globally equivalent); theta coefficients of G1 at norms 4 and 6
(automorphic data, weight-12 level-Gamma0(5) form); the bigraded
kissing decomposition: the 196560 norm-4 Leech vectors distributed by
trQ (the golden split of the kissing number), sum gate = 196560.
Data only. Date 2026-07-03.
"""
from sage.all import (matrix, identity_matrix, ZZ, QQ, pari, codes, GF,
                      vector, set_random_seed, randint, QuadraticForm)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

# ---- rebuild Leech + sigma + theta exactly as 145 (deterministic) ----
Gol = codes.GolayCode(GF(2), extended=True)
rows = []
for j in range(1, 24):
    r = [0] * 24
    r[0], r[j] = 4, 4
    rows.append(r)
for crow in Gol.generator_matrix().rows():
    rows.append([2 * int(c) for c in crow])
rows.append([-3] + [1] * 23)
B = matrix(ZZ, rows).hermite_form(include_zero_rows=False)
GL = matrix(ZZ, B * B.transpose() / 8)
pari.allocatemem(2**31)
pm = pari(GL).qfminim(4)
assert int(pm[1]) == 4 and int(pm[0]) == 196560, "Leech self-cert failed"

aut = pari(GL).qfauto()
gens = []
for g in aut[1]:
    m = matrix(ZZ, 24, 24, g.list())
    if m.transpose() * GL * m != GL:
        m = m.transpose()
    assert m.transpose() * GL * m == GL
    gens.append(m)
set_random_seed(145)
I24 = identity_matrix(ZZ, 24)
R = ZZ['x']
x = R.gen()
Phi5_6 = (x**4 + x**3 + x**2 + x + 1)**6
sig = None
cur = gens[0]
for step in range(4000):
    cur = cur * gens[randint(0, len(gens) - 1)]
    if cur.trace() != -6:
        continue
    if cur**5 != I24 or cur == I24:
        continue
    if cur.charpoly() == Phi5_6:
        sig = cur
        break
if sig is None:
    set_random_seed(1450)
    for step in range(2000):
        w = gens[randint(0, len(gens) - 1)]
        for _ in range(randint(2, 6)):
            w = w * gens[randint(0, len(gens) - 1)]
        o = w.multiplicative_order()
        if o is not None and o % 5 == 0:
            cand = w**(o // 5)
            if cand != I24 and cand.charpoly() == Phi5_6:
                sig = cand
                break
assert sig is not None, "sigma not refound"
data['sigma_matrix_rows'] = [[int(e) for e in r] for r in sig.rows()]
th = sig + sig**4          # sigma^-1 = sigma^4 (order 5): stays over ZZ
assert th.minpoly() == R([-1, 1, 1]) and GL * th == th.transpose() * GL
print("rebuilt: Leech + sigma + theta ok (%.0fs)" % (time.time() - T0),
      flush=True)

# ---- the partner form G1 = G + theta^T G theta ----
G1 = matrix(ZZ, GL + th.transpose() * GL * th)
checks['T1a G1 even'] = bool(all(G1[i, i] % 2 == 0 for i in range(24)))
checks['T1b det(G1) = 5^12'] = bool(G1.det() == 5**12)

pm1 = pari(G1).qfminim(10)
minv = int(pm1[1])
sh = {}
V1 = matrix(ZZ, pm1[2]).transpose()
Q1v = (V1 * G1).elementwise_product(V1)
ones24 = vector([1] * 24)
for i in range(V1.nrows()):
    t = int(Q1v[i].dot_product(ones24))
    sh[t] = sh.get(t, 0) + 2
data['G1_theta_low'] = {str(k): sh[k] for k in sorted(sh)}
checks['T2a min(G1) = 8 (Nebe wt-6 valuation t = 4, half-norm units)'] = bool(
    min(sh) == 8)
checks['T2b kissing(G1) = 37800 at norm 8 (Nebe wt-6 table)'] = bool(
    sh.get(8, 0) == 37800)

# 5-modularity: 5*G1^{-1} integral, even, and globally equivalent to G1
D5Q = 5 * G1.inverse()
if D5Q.denominator() == 1:
    D5 = matrix(ZZ, D5Q)
    checks['T3a 5*G1^-1 integral even'] = bool(
        all(D5[i, i] % 2 == 0 for i in range(24)))
    QF_G1 = QuadraticForm(ZZ, 2 * G1)
    QF_D5 = QuadraticForm(ZZ, 2 * D5)
    checks['T3b rescaled dual globally equivalent (5-modularity)'] = bool(
        QF_G1.is_globally_equivalent_to(QF_D5))
else:
    checks['T3a 5*G1^-1 integral even'] = False
    checks['T3b rescaled dual globally equivalent (5-modularity)'] = False

# the bigraded kissing decomposition: Leech norm-4 shell by trQ
Vc = matrix(ZZ, pm[2]).transpose()
Wm = Vc * th.transpose()
QV = (Vc * GL).elementwise_product(Vc)
QW = (Wm * GL).elementwise_product(Wm)
dist = {}
for i in range(Vc.nrows()):
    t = int(QV[i].dot_product(ones24) + QW[i].dot_product(ones24))
    dist[t] = dist.get(t, 0) + 2
data['kissing_golden_split'] = {str(k): dist[k] for k in sorted(dist)}
checks['T4a golden split sums to 196560'] = bool(sum(dist.values()) == 196560)
checks['T4b split min entry = 37800 at trQ = 8'] = bool(
    dist.get(8, 0) == 37800)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  G1 theta:", data['G1_theta_low'])
print("  golden kissing split:", data['kissing_golden_split'])
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "146_golden_partner_5modular.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2, default=str)
print("saved -> _out/146_golden_partner_5modular.json")
