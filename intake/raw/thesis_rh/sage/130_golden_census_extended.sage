"""
130_golden_census_extended.sage
Golden-prime census: for every prime p in [1201, 2600] (extension of 129), test whether
x^2 + x - 1 divides charpoly(B_2(p)) (BrandtModule at q = 2). Per golden
prime: H(p), h(-p), p mod {4, 5, 8, 12}, multiplicity of the golden
factor, full factor-degree pattern. Control totals and the mod-4
distribution of the non-golden primes recorded. Extension of 129 (multiplicity/24-block hunt). Date 2026-07-02.
"""
from sage.all import (BrandtModule, QQ, ZZ, PolynomialRing, primes,
                      QuadraticField)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {'golden': [], 'scan_count': 0}

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLD = x ** 2 + x - 1

PMIN, PMAX = 1201, 2600
golden = []
nongolden_mod4 = {1: 0, 3: 0}

for p in primes(PMIN, PMAX + 1):
    B = BrandtModule(p)
    cp = R(B.hecke_matrix(2).charpoly())
    mult = 0
    q = cp
    while (q % GOLD) == 0:
        mult += 1
        q = q // GOLD
    if mult > 0:
        hK = ZZ(QuadraticField(-p, 'a').class_number())
        fac = [(str(f), int(m)) for f, m in cp.factor()]
        degs = sorted(int(R(f).degree()) for f, m in cp.factor()
                      for _ in range(m))
        entry = {'p': int(p), 'H': int(B.dimension()), 'h_minus_p': int(hK),
                 'mod4': int(p % 4), 'mod5': int(p % 5), 'mod8': int(p % 8),
                 'mod12': int(p % 12), 'gold_multiplicity': int(mult),
                 'factor_degrees': degs}
        golden.append(entry)
        print("  GOLDEN p=%-5d H=%-4d h(-p)=%-4d mod4=%d mod5=%d mod8=%d "
              "mult=%d degs=%s" % (p, entry['H'], hK, p % 4, p % 5, p % 8,
                                   mult, degs), flush=True)
    else:
        nongolden_mod4[int(p % 4)] += 1
    data['scan_count'] += 1

data['golden'] = golden
data['nongolden_mod4_counts'] = {str(k): int(v)
                                 for k, v in nongolden_mod4.items()}
data['golden_list'] = [g['p'] for g in golden]

checks['P-130a multiplicity >= 2 present in extension'] = bool(
    any(g['gold_multiplicity'] >= 2 for g in golden))
checks['P-130b any 24-block beyond 383'] = bool(
    any(24 in g['factor_degrees'] for g in golden))

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  golden primes (%d of %d scanned): %s"
      % (len(golden), data['scan_count'], data['golden_list']))
print("  non-golden mod4 counts: %s" % data['nongolden_mod4_counts'])
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "130_golden_census_extended.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data, "params": {"pmin": PMIN, "pmax": PMAX},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=str)
print("saved -> _out/130_golden_census_extended.json")
