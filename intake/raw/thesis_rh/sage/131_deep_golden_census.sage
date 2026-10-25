"""
131_deep_golden_census.sage
Deep golden census, primes in (2600, 3600]: golden detection
(x^2 + x - 1 | charpoly B_2(p)), multiplicity, factor degrees, H(p),
h(-p), residues. Instrument pattern per the 2026-07-02 process rule:
@parallel(ncpus=6) workers, per-prime ATOMIC incremental JSON cells in
_out/131_cells/ (write tmp + rename), RESUMABLE (existing cells skipped).
Summary receipt assembled from cells at the end. Date 2026-07-02.
"""
from sage.all import (BrandtModule, QQ, ZZ, PolynomialRing, primes,
                      QuadraticField, parallel)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
CELLS = os.path.join(OUTDIR, "131_cells")
os.makedirs(CELLS, exist_ok=True)

PMIN, PMAX = 2601, 3600

R = PolynomialRing(QQ, 'x')
x = R.gen()
GOLD = x ** 2 + x - 1


def cell_path(p):
    return os.path.join(CELLS, "p%d.json" % p)


def save_cell(p, rec):
    tmp = cell_path(p) + ".tmp"
    with open(tmp, "w") as f:
        json.dump(rec, f, default=str)
    os.replace(tmp, cell_path(p))


@parallel(ncpus=6)
def golden_check(p):
    B = BrandtModule(p)
    cp = R(B.hecke_matrix(2).charpoly())
    mult = 0
    q = cp
    while (q % GOLD) == 0:
        mult += 1
        q = q // GOLD
    rec = {'p': int(p), 'H': int(B.dimension()), 'gold_multiplicity': int(mult)}
    if mult > 0:
        rec['h_minus_p'] = int(QuadraticField(-p, 'a').class_number())
        rec['mod4'] = int(p % 4)
        rec['mod5'] = int(p % 5)
        rec['mod8'] = int(p % 8)
        rec['factor_degrees'] = sorted(
            int(R(f).degree()) for f, m in cp.factor() for _ in range(m))
    return rec


todo = [int(p) for p in primes(PMIN, PMAX + 1)
        if not os.path.exists(cell_path(int(p)))]
print("cells present: %d ; to compute: %d"
      % (len([f for f in os.listdir(CELLS) if f.endswith('.json')]),
         len(todo)), flush=True)

for (args, kwds), rec in golden_check(todo):
    p = int(args[0])
    if isinstance(rec, str):
        save_cell(p, {'p': p, 'error': rec})
        print("  p=%d ERROR %s" % (p, rec[:80]), flush=True)
        continue
    save_cell(p, rec)
    if rec['gold_multiplicity'] > 0:
        print("  GOLDEN p=%-5d H=%-4d h=%-4s mult=%d degs=%s"
              % (p, rec['H'], rec.get('h_minus_p'),
                 rec['gold_multiplicity'], rec.get('factor_degrees')),
              flush=True)

# assemble summary from ALL cells (this run + prior)
cells = []
for fn in sorted(os.listdir(CELLS)):
    if fn.endswith('.json'):
        with open(os.path.join(CELLS, fn)) as f:
            cells.append(json.load(f))
golden = sorted([c for c in cells if c.get('gold_multiplicity', 0) > 0],
                key=lambda c: c['p'])
checks = {}
checks['P-131c new mult-3 primes have h = 45'] = bool(all(
    int(c.get('h_minus_p', -1)) == 45 for c in golden
    if int(c['gold_multiplicity']) >= 3))
checks['no errors'] = bool(all('error' not in c for c in cells))
data = {'golden': golden, 'golden_list': [c['p'] for c in golden],
        'mult3_or_more': [c['p'] for c in golden
                          if int(c['gold_multiplicity']) >= 3],
        'mult4_or_more': [c['p'] for c in golden
                          if int(c['gold_multiplicity']) >= 4],
        'cells_total': len(cells),
        'runtime_seconds': float(time.time() - T0)}
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  golden in window: %s" % data['golden_list'])
print("  mult>=3: %s ; mult>=4: %s"
      % (data['mult3_or_more'], data['mult4_or_more']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "131_deep_golden_census.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"pmin": PMIN, "pmax": PMAX, "ncpus": 6}},
              f, indent=2, default=str)
print("saved -> _out/131_deep_golden_census.json")
