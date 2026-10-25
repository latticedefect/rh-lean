"""
194_krein_signature_golden_census.sage
Extends 25_krein_ward_phi4_quarks.sage's Krein-signature test (currently
run on only the 4 cascade primes {23,67,107,167}) to the FULL golden-prime
census assembled in 193 (37 golden primes in [23,6000]).

For each golden prime p: H(p), Hecke T_2 eigenvalue signature (n+,n-),
product n+*n-, whether it's a perfect square, index n+-n-, whether
balanced (n+=n-), and H(p) parity. Tests whether "167 breaks Krein
balance" is unique to 167 among golden primes, or common among the
33 non-cascade ("overflow") golden primes, and whether balance
correlates with H(p) parity (n+=n- is impossible when H(p) is odd,
so odd H(p) trivially forces imbalance -- the open question is what
happens at EVEN H(p) golden primes beyond 67/107).
Data only. Date 2026-07-09.
"""
from sage.all import (BrandtModule, RR, ZZ, isqrt, parallel)
import json, os, time

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

with open(os.path.join(OUTDIR, "193_golden_prime_rules_pass1.json")) as f:
    golden_ps = json.load(f)['golden_list_full']

print("golden primes to test: %d" % len(golden_ps), flush=True)


@parallel(ncpus=6)
def krein_signature(p):
    B = BrandtModule(p).hecke_matrix(2)
    H = B.nrows()
    eigs = [RR(e) for e in B.eigenvalues()]
    n_pos = sum(1 for e in eigs if e > 0)
    n_neg = sum(1 for e in eigs if e < 0)
    n_zero = sum(1 for e in eigs if e == 0)
    prod = n_pos * n_neg
    is_sq = bool(ZZ(prod).is_square()) if prod > 0 else True
    return {'p': int(p), 'H': int(H), 'n_pos': int(n_pos), 'n_neg': int(n_neg),
            'n_zero': int(n_zero), 'product': int(prod), 'is_perfect_square': is_sq,
            'index': int(n_pos - n_neg), 'balanced': bool(n_pos == n_neg),
            'H_parity': 'even' if H % 2 == 0 else 'odd'}


rows = []
for (args, kwds), rec in krein_signature(golden_ps):
    p = int(args[0])
    if isinstance(rec, str):
        print("  p=%d ERROR %s" % (p, rec[:80]), flush=True)
        continue
    rows.append(rec)
    print("  p=%-5d H=%-4d (n+,n-)=(%2d,%2d) n0=%d prod=%-5d sq=%-5s idx=%+3d "
          "balanced=%-5s Hparity=%s"
          % (rec['p'], rec['H'], rec['n_pos'], rec['n_neg'], rec['n_zero'],
             rec['product'], rec['is_perfect_square'], rec['index'],
             rec['balanced'], rec['H_parity']), flush=True)

rows.sort(key=lambda r: r['p'])

# --- cross-tab: H parity vs balanced ---
crosstab = {}
for r in rows:
    key = r['H_parity']
    crosstab.setdefault(key, {'balanced': 0, 'unbalanced': 0})
    crosstab[key]['balanced' if r['balanced'] else 'unbalanced'] += 1

print("=" * 78, flush=True)
print("H(p) parity vs Krein balance, across %d golden primes:" % len(rows), flush=True)
for k, v in crosstab.items():
    print("  H %s: balanced=%d unbalanced=%d" % (k, v['balanced'], v['unbalanced']), flush=True)

even_balanced = [r['p'] for r in rows if r['H_parity'] == 'even' and r['balanced']]
even_unbalanced = [r['p'] for r in rows if r['H_parity'] == 'even' and not r['balanced']]
odd_all_unbalanced = all(not r['balanced'] for r in rows if r['H_parity'] == 'odd')

print("even-H, balanced:   %s" % even_balanced, flush=True)
print("even-H, UNbalanced: %s" % even_unbalanced, flush=True)
print("odd-H all unbalanced (necessary, not a finding): %s" % odd_all_unbalanced, flush=True)
print("167's own row: %s" % next((r for r in rows if r['p'] == 167), None), flush=True)

out = {
    'params': {'source': '193_golden_prime_rules_pass1.json'},
    'rows': rows,
    'crosstab_H_parity_vs_balance': crosstab,
    'even_H_balanced': even_balanced,
    'even_H_unbalanced': even_unbalanced,
    'runtime_seconds': float(time.time() - T0),
}
with open(os.path.join(OUTDIR, "194_krein_signature_golden_census.json"), "w") as f:
    json.dump(out, f, indent=2, default=str)
print("=" * 78, flush=True)
print("saved -> _out/194_krein_signature_golden_census.json (%.0fs)" % out['runtime_seconds'], flush=True)
