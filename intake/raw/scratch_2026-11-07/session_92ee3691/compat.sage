import json
d = json.load(open('intake/raw/plans_2026-11-03/fill/m8_levels.json'))
items = d if isinstance(d, list) else d.get('levels', d)
items = items if isinstance(items, list) else [dict(v, q=int(k)) for k, v in items.items()]
R.<x> = QQ[]
iso = {}
for e in items:
    q = e.get('q') or e.get('p'); B = matrix(QQ, e['B']).transpose(); n = B.nrows(); fr = e['fr']
    P = matrix(QQ, n, n, lambda i, j: 1 if fr[i] == j else 0)
    blocks = {}
    for f, mult in B.charpoly().factor():
        K = f(B).right_kernel(); Mb = matrix(K.basis()).transpose(); A = Mb.solve_right(P * Mb)
        for sgn in (1, -1):
            dim = (A - sgn).right_kernel().dimension()
            if dim: blocks[(f, sgn)] = dim // f.degree()
    iso[q] = blocks
qs = sorted(iso)
def ok(p, q): return all(iso[q].get(k, 0) >= m for k, m in iso[p].items())
succ = {p: [q for q in qs if q > p and ok(p, q)] for p in qs}
print("from 167:", succ[167]); print("from 199:", succ[199]); print("golden even:", [q for q in qs if iso[q].get((x^2+x-1,1),0)]); print("golden odd:", [q for q in qs if iso[q].get((x^2+x-1,-1),0)])
print("into 167:", [p for p in qs if p < 167 and ok(p, 167)])
print("into 107:", [p for p in qs if p < 107 and ok(p, 107)])
# longest chain starting at 23
from functools import lru_cache
@lru_cache(None)
def longest(p): return max([[p] + longest(q) for q in succ[p]] or [[p]], key=len)
print("longest chain from 23:", longest(23))
print("pairs compatible total:", sum(len(v) for v in succ.values()), "of", len(qs)*(len(qs)-1)//2)
