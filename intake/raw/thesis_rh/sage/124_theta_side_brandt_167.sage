"""
124_theta_side_brandt_167.sage
Fresh Brandt computation at level 167 (n <= 30) against independent
modular-symbols Hecke traces. Checks: Eichler relation B_n*D = D*B_n^T for
all n <= 30; row sums of B_n = sigma_1(n) (the Eisenstein/photon line);
Tr B_n - sigma_1(n) = Tr T_n on S2(167) (dim 14, computed independently);
charpoly factorization of B_2 over QQ (degree pattern + presence of the
x^2 + x - 1 factor); class-permutation data for B_2 recorded raw.
Date 2026-07-02.
"""
from sage.all import (BrandtModule, ModularForms, Matrix, QQ, ZZ,
                      sigma, gcd, PolynomialRing, diagonal_matrix)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}


def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    try:
        import sage.rings.integer
        if isinstance(o, sage.rings.integer.Integer):
            return int(o)
    except Exception:
        pass
    if hasattr(o, 'is_integer') and not isinstance(o, (int, float, bool)):
        try:
            return int(o)
        except Exception:
            return str(o)
    return o


B = BrandtModule(167)
dimB = B.dimension()
data['brandt_dimension'] = int(dimB)
checks['dim Brandt(167) = 15'] = bool(dimB == 15)

# Eichler weights: w_i = |unit group of right order| / 2
ideals = B.right_ideals()
weights = []
for I in ideals:
    O = I.right_order()
    weights.append(ZZ(O.unit_ideal().norm() and 1))  # placeholder replaced below
# standard: weights from the theta series q^0..: use B.hecke_matrix(1)? Take
# w_i via the order's unit count: len(O.units()) not available; use the
# classical relation: sum over classes of 1/w_i = mass = (167-1)/24
# Recover w_i from B_p rows: Eichler relation requires D = diag(w_i) with
# B*D symmetric; solve for D from B_2 (up to scale, BFS on the support).
B2 = B.hecke_matrix(2)
n = int(dimB)
Dw = [None] * n
Dw[0] = QQ(1)
import collections
queue = collections.deque([0])
seen = {0}
while queue:
    i = queue.popleft()
    for j in range(n):
        if j not in seen and B2[i, j] != 0 and B2[j, i] != 0:
            Dw[j] = Dw[i] * B2[j, i] / B2[i, j]
            seen.add(j)
            queue.append(j)
checks['Eichler weight vector recovered (connected support)'] = \
    bool(all(w is not None for w in Dw))
scale = 1 / min(Dw)
Dw = [w * scale for w in Dw]
data['eichler_weights_recovered'] = _san(Dw)
D = diagonal_matrix(QQ, Dw)

# T1: Eichler relation for all n <= 30
t1_fail = []
for m in range(1, 31):
    Bm = B.hecke_matrix(m)
    if Bm * D != D * Bm.transpose():
        t1_fail.append(int(m))
checks['T1 Eichler relation B_n*D = D*B_n^T all n<=30'] = bool(not t1_fail)
data['T1_failures'] = t1_fail

# T2: row sums = sigma_1(n) for gcd(n,167)=1
t2 = []
for m in range(1, 31):
    if gcd(m, 167) != 1:
        continue
    Bm = B.hecke_matrix(m)
    rs = set(sum(Bm[i, j] for j in range(n)) for i in range(n))
    ok = (len(rs) == 1 and rs.pop() == sigma(m, 1))
    t2.append({'n': int(m), 'sigma1': int(sigma(m, 1)), 'ok': bool(ok)})
checks['T2 row sums = sigma_1(n), all n<=30 coprime'] = \
    bool(all(r['ok'] for r in t2))
data['T2_rows'] = t2

# T3: Tr B_n - sigma_1(n) = Tr T_n on S2(167), independent computation
MF = ModularForms(167, 2)
S = MF.cuspidal_subspace()
data['dim_S2_167'] = int(S.dimension())
checks['dim S2(167) = 14'] = bool(S.dimension() == 14)
t3 = []
for m in range(2, 31):
    trB = B.hecke_matrix(m).trace()
    trS = S.hecke_matrix(m).trace()
    ok = (trB - sigma(m, 1) == trS) if gcd(m, 167) == 1 else None
    t3.append({'n': int(m), 'tr_brandt': int(trB),
               'sigma1': int(sigma(m, 1)), 'tr_cusp': int(trS),
               'ok': bool(ok) if ok is not None else None})
checks['T3 Tr B_n - sigma1 = Tr T_n|S2, all n<=30 coprime'] = \
    bool(all(r['ok'] for r in t3 if r['ok'] is not None))
data['T3_rows'] = t3

# T4: charpoly factorization of B_2 over QQ + permutation-structure data
R = PolynomialRing(QQ, 'x')
cp = R(B2.charpoly())
fac = cp.factor()
degs = sorted(int(f[0].degree()) for f in fac)
data['T4_charpoly_factor_degrees'] = degs
x = R.gen()
has_orbit_a = any(f[0] == x ** 2 + x - 1 for f in fac)
checks['T4 degree split 1+2+12'] = bool(degs == [1, 2, 12])
checks['T4 orbit-a factor x^2+x-1 present'] = bool(has_orbit_a)
data['T4_factors'] = [str(f[0]) for f in fac]
# permutation/rotation raw data: B_2 support structure period
supp = Matrix(ZZ, n, n, lambda i, j: 1 if B2[i, j] != 0 else 0)
powers_conn = []
P = supp
for k in range(1, 8):
    powers_conn.append(int(sum(1 for i in range(n) for j in range(n)
                               if P[i, j] != 0)))
    P = P * supp
data['T4_support_growth_B2_powers'] = powers_conn

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  charpoly(B_2) factors: %s" % data['T4_factors'])
print("  support growth of B_2 powers: %s" % powers_conn)
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))

with open(os.path.join(OUTDIR, "124_theta_side_brandt_167.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": _san(data),
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/124_theta_side_brandt_167.json")
