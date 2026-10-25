"""
140_golden_cycle_witness_feed.sage
Certificate feed for GoldenCycleWitness.lean at p = 167: B2 and
W = hecke_matrix(167) as integer literals; an integer basis {v1, v2}
of the golden block ker(B2^2 + B2 - I) (denominators cleared); exact
checks (B2^2 + B2 - I)v = 0, W v = -v, W^2 = I, W B2 = B2 W. Receipt
saves matrices/vectors as integer arrays AND Lean literal strings
(pure data for transcription). Date 2026-07-03.
"""
from sage.all import BrandtModule, QQ, ZZ, identity_matrix, lcm
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}

B = BrandtModule(167)
B2 = B.hecke_matrix(2).change_ring(QQ)
W = B.hecke_matrix(167).change_ring(QQ)
I15 = identity_matrix(QQ, 15)

K = (B2 * B2 + B2 - I15).right_kernel()
vs = []
for b in K.basis():
    den = lcm([QQ(x).denominator() for x in b])
    vi = [ZZ(QQ(x) * den) for x in b]
    from sage.all import gcd
    g = gcd([x for x in vi if x != 0])
    vs.append([int(x // g) for x in vi])
checks['golden block dimension = 2'] = bool(K.dimension() == 2)

from sage.all import vector, Matrix
B2z = B.hecke_matrix(2).change_ring(ZZ)
Wz = B.hecke_matrix(167).change_ring(ZZ)
ok_rel, ok_parity = [], []
for v in vs:
    vv = vector(ZZ, v)
    ok_rel.append(bool(B2z * (B2z * vv) + B2z * vv - vv == 0))
    ok_parity.append(bool(Wz * vv == -vv))
checks['P-140a (B2^2+B2-I)v = 0, both basis vectors'] = bool(all(ok_rel))
checks['P-140a W v = -v, both basis vectors'] = bool(all(ok_parity))
checks['P-140a W^2 = I'] = bool(Wz * Wz == identity_matrix(ZZ, 15))
checks['P-140a W B2 = B2 W'] = bool(Wz * B2z == B2z * Wz)


def lean_mat(M):
    return "!![" + "; ".join(", ".join(str(x) for x in row)
                             for row in M.rows()) + "]"


def lean_vec(v):
    return "![" + ", ".join(str(x) for x in v) + "]"


data['B2'] = [[int(x) for x in row] for row in B2z.rows()]
data['W'] = [[int(x) for x in row] for row in Wz.rows()]
data['v'] = vs
data['max_v_entry'] = max(abs(x) for v in vs for x in v)
data['lean_literals'] = {'B2': lean_mat(B2z), 'W': lean_mat(Wz),
                         'v1': lean_vec(vs[0]), 'v2': lean_vec(vs[1])}

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  max |v entry| =", data['max_v_entry'])
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "140_golden_cycle_witness_feed.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data, "params": {"p": 167}}, f, indent=2,
              default=str)
print("saved -> _out/140_golden_cycle_witness_feed.json")
