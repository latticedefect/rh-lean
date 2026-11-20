# generator for Phi4Cert.lean section 3: reads the 58 prime-level certificates of the frozen definitions file, forms
# M = B^2 + B - 1 exactly (integers), and for each level either a kernel basis with pivot pattern and a left-inverse
# certificate of the augmented matrix [M; E_P] (golden levels), or N = d M^{-1} with d the least common denominator
# (other levels). Exact arithmetic with fractions only. Prints the Lean block on stdout, a summary on stderr.
import re, sys
from fractions import Fraction as Fr
from math import gcd
src = open(sys.argv[1]).read()
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
levels = []
for m in re.finditer(r"^def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),", src, re.M | re.S):
    q, n = int(m.group(1)), int(m.group(2))
    if not isprime(q): continue
    rows = eval(m.group(3))
    B = [[(rows[i][j] if i < len(rows) and j < len(rows[i]) else 0) for j in range(n)] for i in range(n)]
    levels.append((q, n, B))
assert len(levels) == 58, len(levels)

def lcm(a, b): return a * b // gcd(a, b)
def rref(A):
    A = [r[:] for r in A]; R, C = len(A), len(A[0]); piv = []; r = 0
    for c in range(C):
        p = next((i for i in range(r, R) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; pv = A[r][c]; A[r] = [x / pv for x in A[r]]
        for i in range(R):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == R: break
    return A[:r], piv
def inverse(A):
    n = len(A); aug = [[Fr(x) for x in A[i]] + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    Rr, piv = rref(aug); assert piv == list(range(n)), "singular"
    return [row[n:] for row in Rr]
def intscale(v):
    L = 1
    for x in v: L = lcm(L, x.denominator)
    w = [int(x * L) for x in v]; g = 0
    for x in w: g = gcd(g, abs(x))
    return [x // g for x in w]
def lean_rows(A): return "[" + ", ".join("[" + ", ".join(str(x) for x in r) + "]" for r in A) + "]"
def lean_vec(v): return "![" + ", ".join(str(x) for x in v) + "]"

out = []; golden = []; maxd = (0, 0)
for q, n, B in levels:
    M = [[sum(B[i][k] * B[k][j] for k in range(n)) + B[i][j] - (1 if i == j else 0) for j in range(n)] for i in range(n)]
    Rr, piv = rref([[Fr(x) for x in r] for r in M]); rank = len(piv); k = n - rank
    out.append(f"/-- `B² + B − 1` at level {q}, entrywise. -/")
    out.append(f"def M{q} : Fin {n} → Fin {n} → ℤ := mkMat {n} {lean_rows(M)}")
    out.append(f"theorem gold_{q} : ∀ i j, goldZ c{q}.B i j = M{q} i j := by decide +kernel")
    if k == 0:
        Inv = inverse(M); d = 1
        for r in Inv:
            for x in r: d = lcm(d, x.denominator)
        N = [[int(x * d) for x in r] for r in Inv]
        assert all(sum(M[i][l] * N[l][j] for l in range(n)) == (d if i == j else 0) for i in range(n) for j in range(n))
        if abs(d) > maxd[0]: maxd = (abs(d), q)
        out.append(f"def N{q} : Fin {n} → Fin {n} → ℤ := mkMat {n} {lean_rows(N)}")
        out.append(f"theorem inv_{q} : ∀ i j, ∑ l, M{q} i l * N{q} l j = if i = j then ({d} : ℤ) else 0 := by decide +kernel")
        out.append(f"theorem noGolden_{q} : NoGolden c{q}.B := noGolden_of_inv c{q}.B M{q} N{q} {d} gold_{q} inv_{q} (by decide)")
    else:
        free = [c for c in range(n) if c not in piv]
        vs = []
        for f in free:  # kernel vector with 1 at free column f, 0 at the other free columns
            v = [Fr(0)] * n; v[f] = Fr(1)
            for r, pc in enumerate(piv): v[pc] = -Rr[r][f]
            vs.append(intscale(v))
        for v in vs: assert all(sum(M[i][j] * v[j] for j in range(n)) == 0 for i in range(n))
        # left inverse of A = [M; E_free]: choose rank independent rows of M, plus the free coordinate rows
        T = [[Fr(x) for x in M[i]] for i in range(n)]
        Rt, prow = rref([list(col) for col in zip(*T)])  # pivots of M^T = independent rows of M
        sel = prow; assert len(sel) == rank
        S = [M[i] for i in sel] + [[int(j == f) for j in range(n)] for f in free]
        Sinv = inverse(S); d = 1
        for r in Sinv:
            for x in r: d = lcm(d, x.denominator)
        # L (n x (n + k)) with L·A = d·1: columns of Sinv on rows sel of M, then the free coordinate rows
        Lm = [[0] * n for _ in range(n)]; Lp = [[0] * k for _ in range(n)]
        for i in range(n):
            for t, r in enumerate(sel): Lm[i][r] = int(Sinv[i][t] * d)
            for t in range(k): Lp[i][t] = int(Sinv[i][rank + t] * d)
        assert all(sum(Lm[i][l] * M[l][j] for l in range(n)) + sum(Lp[i][t] * (1 if j == free[t] else 0) for t in range(k))
                   == (d if i == j else 0) for i in range(n) for j in range(n))
        golden.append((q, k, free))
        vecs = "![" + ", ".join(lean_vec(v) for v in vs) + "]"
        out.append(f"def V{q} : Fin {k} → Fin {n} → ℤ := {vecs}")
        out.append(f"def P{q} : Fin {k} → Fin {n} := ![{', '.join(str(f) for f in free)}]")
        out.append(f"def Lm{q} : Fin {n} → Fin {n} → ℤ := mkMat {n} {lean_rows(Lm)}")
        out.append(f"def Lp{q} : Fin {n} → Fin {k} → ℤ := mkRect {n} {k} {lean_rows(Lp)}")
        out.append(f"theorem ker_{q} : ∀ t i, ∑ j, M{q} i j * V{q} t j = 0 := by decide +kernel")
        out.append(f"theorem pattern_{q} : ∀ s t, (V{q} s (P{q} t) = 0 ↔ s ≠ t) := by decide +kernel")
        out.append(f"theorem left_{q} : ∀ i j, ∑ l, Lm{q} i l * M{q} l j + ∑ t, Lp{q} i t * (if j = P{q} t then 1 else 0)"
                   f" = if i = j then ({d} : ℤ) else 0 := by decide +kernel")
        out.append(f"theorem goldenSector_{q} : GoldenSectorSpan c{q}.B V{q} := goldenSectorSpan_of_cert c{q}.B M{q} V{q} P{q} Lm{q} Lp{q} {d} gold_{q} ker_{q} pattern_{q} left_{q} (by decide)")
        if abs(d) > maxd[0]: maxd = (abs(d), q)
    out.append("")
tr = []
for q, n, B in levels:
    t = sum(B[i][j] * B[j][i] for i in range(n) for j in range(n)); tr.append((q, t - 9)); assert t >= 9
    out.append(f"theorem trSq_sub_nine_nonneg_{q} : 0 ≤ trBSq c{q} - 9 := by decide +kernel")
    if t > 9: out.append(f"theorem trSq_gt_nine_{q} : 9 < trBSq c{q} := by decide +kernel")
    out.append(f"theorem qeTwo_nonneg_{q} (a : ℝ) : 0 ≤ qeTwo (toM c{q}.B) (massR c{q}) a :=")
    out.append(f"  qeTwo_nonneg_of_cert c{q} (by decide +kernel) trSq_sub_nine_nonneg_{q} a")
print("\n".join(out))
print("tr(B^2) - 9 per level:", tr, file=sys.stderr)
print("golden levels (q, dim, free coordinates):", golden, file=sys.stderr)
print("non-golden levels:", [q for q, n, B in levels if q not in [g[0] for g in golden]], file=sys.stderr)
print("largest d (|d|, level):", maxd, "digits", len(str(maxd[0])), file=sys.stderr)
