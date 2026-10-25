import json, sys, math
from collections import Counter
P, K = [], []
for fn in sys.argv[1:]:
    d = json.load(open(fn)); P += d["P"]; K += d["KS"]
n = len(P)
def chi2(table):
    rows = list(table); cols = sorted({c for r in rows for c in table[r]})
    tot = sum(sum(table[r].values()) for r in rows)
    rs = {r: sum(table[r].values()) for r in rows}; cs = {c: sum(table[r][c] for r in rows) for c in cols}
    x = sum((table[r][c] - rs[r]*cs[c]/tot)**2 / (rs[r]*cs[c]/tot) for r in rows for c in cols)
    return x, (len(rows)-1)*(len(cols)-1)
mod30 = {r: Counter() for r in (1, 7, 13, 19)}
side = {"parallel {1,19}": Counter(), "perpendicular {7,13}": Counter()}
for p, k in zip(P, K):
    mod30[p % 30][k] += 1
    side["parallel {1,19}" if p % 30 in (1, 19) else "perpendicular {7,13}"][k] += 1
print(f"{n} split primes p = 1 mod 3, 7 < p < 4000")
for r, c in mod30.items(): print(f"  p = {r:2d} mod 30: sheets {dict(sorted(c.items()))}")
x, df = chi2(mod30); print(f"  sheet vs p mod 30: chi2 = {x:.2f} on {df} df (5% cut 12.59)")
for r, c in side.items(): print(f"  {r}: sheets {dict(sorted(c.items()))}")
x, df = chi2(side); print(f"  sheet vs Elser-Sloane side: chi2 = {x:.2f} on {df} df (5% cut 5.99)")
