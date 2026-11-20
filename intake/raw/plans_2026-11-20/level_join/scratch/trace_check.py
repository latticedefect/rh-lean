# quick test: at the certified levels q (frozen data c<q> in Definitions/Def_RH_Tower_FillM8.lean)
#   n - (sum mass)/6      against (1-chi4(q))/4 + (1-chi3(q))/3            (the n = 1 case, the join)
#   tr B_2(q)             against (1-chi8m(q))/2 + (1-chi7m(q)) + (1-chi4(q))/2   (the n = 2 case: Q(sqrt-2), Q(sqrt-7), Q(i))
#   tr B_2(q)^2           against the n = 4 case: 2*h + tr B_4, with tr B_4 from orders of discriminant t^2 - 16
import re, sys
from fractions import Fraction as F
src = open(sys.argv[1]).read()
def kron(D, p):                      # Kronecker symbol (D/p), p an odd prime not dividing... (0 if p | D)
    if D % p == 0: return 0
    return 1 if pow(D % p, (p - 1) // 2, p) == 1 else -1
pat = re.compile(r"def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[(.*?)\],\s*!\[(.*?)\]⟩", re.S)
rows = []
for m in pat.finditer(src):
    q, n = int(m.group(1)), int(m.group(2))
    B = eval(m.group(3)); mass = [int(t) for t in m.group(4).split(",")]
    B = [r + [0] * (n - len(r)) for r in B] + [[0] * n] * (n - len(B))
    rows.append((q, n, B, mass))
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
seen = set(); uniq = []
for r in rows:
    if r[0] not in seen: seen.add(r[0]); uniq.append(r)
skipped = [r[0] for r in uniq if not isprime(r[0])]
print("definitions parsed:", len(rows), "; distinct levels:", len(uniq), "; composite levels skipped (the claim is for primes):", skipped)
rows = [r for r in uniq if isprime(r[0])]
print("prime levels tested:", len(rows), "from", rows[0][0], "to", rows[-1][0])
bad1 = bad2 = 0
print(" q   n  n-mass  swap-weight  trB2  predicted  trB2^2")
for q, n, B, mass in rows:
    lhs1 = F(n) - F(sum(mass), 6)
    rhs1 = F(1 - kron(-4, q), 4) + F(1 - kron(-3, q), 3)
    tr2 = sum(B[i][i] for i in range(n))
    pred2 = F(1 - kron(-8, q), 2) + F(1 - kron(-7, q), 1) + F(1 - kron(-4, q), 2)
    tr22 = sum(B[i][j] * B[j][i] for i in range(n) for j in range(n))
    ok1 = lhs1 == rhs1; ok2 = F(tr2) == pred2
    bad1 += not ok1; bad2 += not ok2
    print(f"{q:4d} {n:3d}  {str(lhs1):>6}  {str(rhs1):>6} {'ok' if ok1 else 'BAD'}  {tr2:4d}  {str(pred2):>5} {'ok' if ok2 else 'BAD'}  {tr22}")
print("n = 1 case failures:", bad1, " n = 2 case failures:", bad2, "of", len(rows))
