"""
126_clip_the_three_block_decomposition.sage
The distance-5 missing entry of supp(B_2) at level 167, identified; the
excess-automorphism classes (w = 2, w = 3) located; the pair vectors
u_pm = e_i +- e_j decomposed through exact QQ-rational CRT projectors onto
the three charpoly blocks (x - 3) / (x^2 + x - 1) / (degree 12), with block
mass fractions in the Eichler metric (all arithmetic exact over QQ).
Date 2026-07-02.
"""
from sage.all import (BrandtModule, Matrix, QQ, ZZ, vector, PolynomialRing,
                      xgcd)
import json, os, time, collections

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}

B = BrandtModule(167)
n = int(B.dimension())
B2 = B.hecke_matrix(2)

# ---------- (i) the missing entry at distance 5 ----------
supp = Matrix(ZZ, n, n, lambda i, j: 1 if B2[i, j] != 0 else 0)
P = supp
for _ in range(4):
    P = P * supp
missing = [(i, j) for i in range(n) for j in range(n) if P[i, j] == 0]
data['missing_entries_at_power5'] = [[int(a), int(b)] for a, b in missing]
checks['exactly one missing entry at power 5'] = bool(len(missing) == 1)

# ---------- (ii) the excess-automorphism classes ----------
Dw = [None] * n
Dw[0] = QQ(1)
queue = collections.deque([0])
seen = {0}
while queue:
    i = queue.popleft()
    for j in range(n):
        if j not in seen and B2[i, j] != 0 and B2[j, i] != 0:
            Dw[j] = Dw[i] * B2[j, i] / B2[i, j]
            seen.add(j)
            queue.append(j)
mn = min(Dw)
w = [x / mn for x in Dw]
data['weights'] = [str(x) for x in w]
excess = sorted([i for i in range(n) if w[i] != 1])
data['excess_classes'] = [[int(i), str(w[i])] for i in excess]
checks['exactly two excess-automorphism classes'] = bool(len(excess) == 2)

if missing:
    mi, mj = missing[0]
    pair_is_excess = (sorted([mi, mj]) == excess) if mi != mj else False
    checks['P-126a missing entry IS the excess (CM) pair'] = bool(pair_is_excess)
    data['missing_is_diagonal'] = bool(mi == mj)

# ---------- (iii) the clip: exact CRT projectors ----------
R = PolynomialRing(QQ, 'x')
x = R.gen()
cp = R(B2.charpoly())
fac = [f for f, m in cp.factor()]
fac.sort(key=lambda f: f.degree())
data['blocks'] = [str(f) for f in fac]
checks['blocks are 1+2+12'] = bool([f.degree() for f in fac] == [1, 2, 12])

Bq = B2.change_ring(QQ)
Iden = Matrix(QQ, n, n, 1)


def poly_at(poly, M):
    acc = Matrix(QQ, n, n, 0)
    for k, ck in enumerate(poly.list()):
        acc += ck * M ** k
    return acc


projs = {}
for f in fac:
    cof = cp // f
    g, s, t = xgcd(cof, f)
    projs[str(f)] = poly_at(R(s * cof * (1 / QQ(g.constant_coefficient()))), Bq)

# projector sanity: sum = identity, idempotent
psum = sum(projs.values())
checks['projectors sum to identity'] = bool(psum == Iden)
checks['projectors idempotent'] = bool(all(
    (pr * pr) == pr for pr in projs.values()))


def dnorm2(u):
    # Eichler metric: B self-adjoint under <u,v> = sum u_i v_i / w_i
    # (w_j B_ij = w_i B_ji  <=>  B_ij/w_i = B_ji/w_j)
    return sum(u[i] * u[i] / QQ(w[i]) for i in range(n))


def fractions(u):
    tot = dnorm2(u)
    out = {}
    for name, pr in projs.items():
        out[name] = dnorm2(pr * u) / tot
    return out, tot


# clip vectors: the defect vertex itself, the other CM class, and the
# CM-pair combinations (the registered clip data; diagonal-defect branch)
ca, cb = excess[0], excess[1]
vecs = [('e_defect', vector(QQ, [1 if k == mi else 0 for k in range(n)])),
        ('e_other_cm', vector(QQ, [1 if k == (ca if mi == cb else cb) else 0
                                   for k in range(n)])),
        ('u_minus_cm', vector(QQ, [1 if k == ca else (-1 if k == cb else 0)
                                   for k in range(n)])),
        ('u_plus_cm', vector(QQ, [1 if k == ca else (1 if k == cb else 0)
                                  for k in range(n)]))]
f12 = [f for f in fac if f.degree() == 12][0]
for tag, u in vecs:
    fr, tot = fractions(u)
    data[tag] = {'fractions': {k: str(v) for k, v in fr.items()},
                 'fractions_float': {k: float(v) for k, v in fr.items()},
                 'D_norm2': str(tot)}
    checks['%s fractions sum to 1' % tag] = bool(sum(fr.values()) == 1)
checks['P-126b u_minus_cm 12-block fraction > 1/2'] = bool(
    data['u_minus_cm']['fractions_float'][str(f12)] > 0.5)
# graph anatomy of the two CM classes (raw data)
data['cm_graph_anatomy'] = {
    'row_of_defect': [int(B2[mi, k]) for k in range(n)],
    'selfloop_other_cm': int(B2[ca if mi == cb else cb,
                                ca if mi == cb else cb])}

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  missing: %s ; excess classes: %s" % (missing, data['excess_classes']))
for tag in ['e_defect', 'e_other_cm', 'u_minus_cm', 'u_plus_cm']:
    if tag in data:
        print("  %-11s fractions: %s" % (tag, data[tag]['fractions_float']))
if 'cm_graph_anatomy' in data:
    print("  defect row: %s ; other CM selfloop: %d"
          % (data['cm_graph_anatomy']['row_of_defect'],
             data['cm_graph_anatomy']['selfloop_other_cm']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "126_clip_the_three_block_decomposition.json"),
          "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/126_clip_the_three_block_decomposition.json")
