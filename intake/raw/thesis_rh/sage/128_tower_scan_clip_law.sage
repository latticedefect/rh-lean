"""
128_tower_scan_clip_law.sage
Tower scan of the 2026-07-02 167-discoveries. For each prime p in the scan:
BrandtModule(p) at q = 2; Eichler weights recovered by BFS from B2's
support; exact QQ photon fractions of the excess-weight class basis
vectors in the D^{-1} metric (photon projector = spectral projector at
eigenvalue 3, computed via CRT polynomial projectors) compared against
12/((p-1)*w_i); charpoly factorization degrees over QQ + presence of
x^2 + x - 1; graph anatomy: diagonal entries of supp(B2)^5 (classes with
no 5-return), pendant classes (support row = single vertex); controls:
row sums = sigma_1(2) = 3, Eichler relation. Date 2026-07-02.
"""
from sage.all import (BrandtModule, Matrix, QQ, ZZ, vector, PolynomialRing,
                      xgcd, primes, diagonal_matrix)
import json, os, time, collections

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {'per_prime': {}}

SCAN = [23, 31, 43, 47, 59, 61, 67, 71, 79, 83, 101, 103, 107, 109, 113,
        127, 131, 139, 151, 157, 163, 167, 179, 191, 199]

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLD = x ** 2 + x - 1

law_fails = []
golden_primes = []
anatomy = {}

for p in SCAN:
    B = BrandtModule(p)
    n = int(B.dimension())
    B2 = B.hecke_matrix(2)
    row = {}

    # controls
    rs = set(sum(B2[i, j] for j in range(n)) for i in range(n))
    row['rowsum3'] = bool(len(rs) == 1 and rs.pop() == 3)

    # weights by BFS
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
    if any(w is None for w in Dw):
        row['weights_ok'] = False
        data['per_prime'][str(p)] = row
        continue
    mn = min(Dw)
    w = [v / mn for v in Dw]
    row['weights_ok'] = True
    D = diagonal_matrix(QQ, w)
    row['eichler'] = bool(B2 * D == D * B2.transpose())

    # charpoly factorization
    cp = R(B2.charpoly())
    fac = [f for f, m in cp.factor()]
    degs = sorted(int(f.degree()) for f in fac)
    row['charpoly_degrees'] = degs
    has_gold = any(f == GOLD for f in fac)
    row['golden_factor'] = bool(has_gold)
    if has_gold:
        golden_primes.append(int(p))

    # photon projector (CRT over the factor containing eigenvalue 3: x - 3)
    Bq = B2.change_ring(QQ)
    fphoton = x - 3
    cof = cp // fphoton
    g, s, t = xgcd(cof, fphoton)
    poly = R(s * cof * (1 / QQ(g.constant_coefficient())))
    Pi = sum(c * Bq ** k for k, c in enumerate(poly.list()))

    def dnorm2(u):
        return sum(u[i] * u[i] / QQ(w[i]) for i in range(n))

    excess = [i for i in range(n) if w[i] != 1]
    row['excess'] = [[int(i), str(w[i])] for i in excess]
    row['photon_fractions'] = {}
    for i in excess:
        e = vector(QQ, [1 if k == i else 0 for k in range(n)])
        fr = dnorm2(Pi * e) / dnorm2(e)
        pred = QQ(12) / ((p - 1) * w[i])
        ok = (fr == pred)
        row['photon_fractions'][str(i)] = {
            'measured': str(fr), 'predicted_12_over_pm1_w': str(pred),
            'ok': bool(ok)}
        if not ok:
            law_fails.append((int(p), int(i), str(fr), str(pred)))

    # graph anatomy: 5-returns and pendants
    supp = Matrix(ZZ, n, n, lambda i, j: 1 if B2[i, j] != 0 else 0)
    P5 = supp ** 5
    no5 = [int(i) for i in range(n) if P5[i, i] == 0]
    pend = [int(i) for i in range(n)
            if sum(1 for j in range(n) if supp[i, j] != 0) == 1]
    row['no_5_return_classes'] = no5
    row['pendant_classes'] = pend
    row['no5_weights'] = [str(w[i]) for i in no5]
    anatomy[str(p)] = {'no5': no5, 'pend': pend}

    data['per_prime'][str(p)] = row
    print("  p=%-4d n=%-3d degs=%s gold=%s excess=%s law_ok=%s no5=%s pend=%s"
          % (p, n, degs, has_gold, row['excess'],
             all(v['ok'] for v in row['photon_fractions'].values()),
             no5, pend), flush=True)

checks['P-128a photon fraction law 12/((p-1)w) exact everywhere'] = bool(
    not law_fails)
checks['P-128b golden factor at 167 and ONLY 167 in scan'] = bool(
    golden_primes == [167])
checks['P-128d row sums = 3 at all scanned primes'] = bool(
    all(r.get('rowsum3') for r in data['per_prime'].values()))
checks['P-128d Eichler relation exact at all scanned primes'] = bool(
    all(r.get('eichler') for r in data['per_prime'].values()
        if r.get('weights_ok')))
data['law_fails'] = law_fails
data['golden_primes'] = golden_primes

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  golden primes in scan: %s" % golden_primes)
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "128_tower_scan_clip_law.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"scan": [int(q) for q in SCAN]},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/128_tower_scan_clip_law.json")
