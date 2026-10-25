"""
148_golden_leech_witness_feed.sage
Witness feed for the Lean GoldenLeechWitness module: rebuilds the
Golay-constructed Leech Gram GL (deterministic, as 145/146) and the
order-5 automorphism sigma (seeds 145/1450, as 146), verifies the
certificate identities (sigma^T GL sigma = GL, sigma^5 = 1, theta =
sigma + sigma^4 with theta^2 + theta = 1, Gram-symmetric, charpoly
(x^2+x-1)^12), and saves BOTH integer matrices row-by-row for Lean
transcription. Data only. Date 2026-07-03.
"""
from sage.all import (matrix, identity_matrix, ZZ, pari, codes, GF,
                      set_random_seed, randint)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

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
checks['C1 Leech self-cert: det 1, min 4, kissing 196560'] = bool(
    GL.det() == 1 and int(pm[1]) == 4 and int(pm[0]) == 196560)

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
checks['C2 sigma found (order 5, fpf, charpoly Phi5^6)'] = bool(sig is not None)

th = sig + sig**4
checks['C3 sigma preserves Gram'] = bool(sig.transpose() * GL * sig == GL)
checks['C4 theta minpoly x^2+x-1'] = bool(th.minpoly() == R([-1, 1, 1]))
checks['C5 theta Gram-symmetric'] = bool(GL * th == th.transpose() * GL)
checks['C6 charpoly(theta) = (x^2+x-1)^12'] = bool(
    th.charpoly() == (x**2 + x - 1)**12)

data['gram_rows'] = [[int(e) for e in r] for r in GL.rows()]
data['sigma_rows'] = [[int(e) for e in r] for r in sig.rows()]
data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "148_golden_leech_witness_feed.json"),
          "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2)
print("saved -> _out/148_golden_leech_witness_feed.json")
