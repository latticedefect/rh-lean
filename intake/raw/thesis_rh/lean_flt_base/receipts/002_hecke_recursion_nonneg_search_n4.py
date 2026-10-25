"""002 (2026-09-23): as 001, n = 4, l in {2,3}, k <= 12 (Hecke recursion nonnegativity on reversible
nonnegative integer matrices with row sums l+1)."""
import itertools, json
from fractions import Fraction
exec(open("001_hecke_recursion_nonneg_search.py").read().split("out=open")[0])
out=open("_out/002_hecke_recursion_nonneg_search_n4.jsonl","w"); found=0; checked=0
for n in (4,):
    for l in (2,3):
        s=l+1
        rows=[r for r in itertools.product(range(s+1),repeat=n) if sum(r)==s]
        for A in itertools.product(rows,repeat=n):
            A=[list(r) for r in A]
            if not reversible(A): continue
            checked+=1
            r=first_negative(A,l,12)
            if r:
                found+=1; out.write(json.dumps({"n":n,"l":l,"A":A,"k":r[0],"T_k":r[1]})+"\n"); out.flush()
print("checked",checked,"counterexamples",found)
