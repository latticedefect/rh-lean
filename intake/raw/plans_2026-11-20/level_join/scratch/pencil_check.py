# quick test on the frozen certificates c11 .. c293 (prime levels): the Hecke-2 pencil's trace on the cusp space.
#   tr B_2^2 = tr B_4 + 2 h,   12 tr B_4 = (q-1) + 9(1-chi_{-4}) + 24(1-chi_{-15}) + 16(1-chi_{-3}) + 12(1-chi_{-7})   (Eichler, m = 4)
#   pencil trace on the cusp space = 8 (h - 1) - (tr B_2^2 - 9)  >= 0  (Ramanujan at 2)
import re, sys
from fractions import Fraction as F
src = open(sys.argv[1]).read()
def kron(D, p): return 0 if D % p == 0 else (1 if pow(D % p, (p - 1) // 2, p) == 1 else -1)
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
pat = re.compile(r"def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[(.*?)\],\s*!\[(.*?)\]⟩", re.S)
bad = 0; rows = 0; mn = None
print("  q   h  trB2^2  predicted  pencil trace  (5/12)(q-1)+1+...")
for m in pat.finditer(src):
    q, n = int(m.group(1)), int(m.group(2))
    if not isprime(q): continue
    B = eval(m.group(3)); B = [r + [0] * (n - len(r)) for r in B] + [[0] * n] * (n - len(B))
    t22 = sum(B[i][j] * B[j][i] for i in range(n) for j in range(n))
    w = lambda D: 1 - kron(D, q)
    pred = F(q - 1, 12) + F(3, 4) * w(-4) + 2 * w(-15) + F(4, 3) * w(-3) + w(-7) + 2 * n
    pen = 8 * (n - 1) - (t22 - 9)
    penpred = F(5, 12) * (q - 1) + 1 + F(3, 4) * w(-4) + F(2, 3) * w(-3) - 2 * w(-15) - w(-7)
    ok = (F(t22) == pred) and (F(pen) == penpred)
    bad += not ok; rows += 1; mn = pen if mn is None else min(mn, pen)
    print(f"{q:4d} {n:3d} {t22:6d}  {str(pred):>8} {'ok' if F(t22)==pred else 'BAD'}  {pen:6d}  {str(penpred):>8} {'ok' if F(pen)==penpred else 'BAD'}")
print("levels:", rows, "failures:", bad, "least pencil trace:", mn)
