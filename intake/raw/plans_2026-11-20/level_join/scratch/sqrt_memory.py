# quick test (not a receipt): the sqrt(x) scale with memory, exact main terms (no fit).
# All-n fluctuations: Gz = Sz - x log x + (1+gamma) x;  g_chi = S_chi + l_chi x  (l_chi = L'/L(1, chi), PARI).
# Prime letters only (first windings): S1 = S - Q, Q the proper prime powers' part, so
#   fluct1 = (all-n fluctuation) + (C x - Q(x)),  C = sum over proper prime powers of chi(p^k) log p / p^k  (x-coefficient of Q).
# A coin's second winding is always heads (chi(p^2) = 1 for p unramified), so C x - Q(x) is about 2 sqrt(x) for zeta and for
# every coin, and it cancels in the tails (1 - chi) and doubles in the heads (1 + chi).
import sys, math
N = int(float(sys.argv[1])); l = {-4: float(sys.argv[2]), -3: float(sys.argv[3])}; g = 0.5772156649015329
def chi(D, n):
    if D == 1: return 1
    if D == -4: return (0, 1, 0, -1)[n % 4]
    if D == -3: return (0, 1, -1)[n % 3]
sieve = bytearray([1]) * (N + 1); sieve[0:2] = b'\0\0'
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
Ds = (1, -4, -3)
ev1 = []; ev2 = []; C = {D: 0.0 for D in Ds}
for p in range(2, N + 1):
    if sieve[p]:
        lp = math.log(p); ev1.append((p, lp, 1)); q = p * p; k = 2
        # x-coefficient of Q: all proper powers, summed in closed form: sum_{k>=2} (c/p)^k = (c/p)^2 / (1 - c/p)
        for D in Ds:
            c = chi(D, p)
            if c: C[D] += lp * (c / p) ** 2 / (1 - c / p)
        while q <= N: ev2.append((q, lp, k, p)); q *= p; k += 1
for D in Ds: C[D] += (1.0 / N if D else 0)      # tail p > N of sum log p / p^2, about 1/N (chi(p)^2 = 1)
ev = sorted([(n, lp, 1, n) for (n, lp, _) in ev1] + ev2)
grid = sorted(set(int(round(10 ** (4 + 3 * k / 48))) for k in range(49)))
A = {D: 0.0 for D in Ds}; P = {D: 0.0 for D in Ds}; AQ = {D: 0.0 for D in Ds}; PQ = {D: 0.0 for D in Ds}
j = 0; rows = []
for x in grid:
    while j < len(ev) and ev[j][0] <= x:
        n, lp, k, p = ev[j]
        for D in Ds:
            c = chi(D, p) ** k
            if c:
                A[D] += c * lp / n; P[D] += c * lp
                if k >= 2: AQ[D] += c * lp / n; PQ[D] += c * lp
        j += 1
    r = math.sqrt(x); main = x * math.log(x) - (1 + g) * x
    allf = {1: (x * A[1] - P[1]) - main, -4: (x * A[-4] - P[-4]) + l[-4] * x, -3: (x * A[-3] - P[-3]) + l[-3] * x}
    mem = {D: C[D] * x - (x * AQ[D] - PQ[D]) for D in Ds}          # C x - Q(x)
    f1 = {D: allf[D] + mem[D] for D in Ds}                          # prime letters only
    rows.append((x, allf[1] / r, mem[1] / r, f1[1] / r, f1[-4] / r, f1[-3] / r, (f1[1] - f1[-4]) / r, (f1[1] + f1[-4]) / r,
                 ((f1[1] - f1[-4]) / 4 + (f1[1] - f1[-3]) / 3) / r))
names = ["Gz (all n)", "memory term C x - Q(x), zeta", "zeta, prime letters only", "coin -4, prime letters only",
         "coin -3, prime letters only", "tails -4, prime letters only", "heads -4, prime letters only",
         "Brandt level count (1/4 tails_-4 + 1/3 tails_-3), prime letters only"]
print("over sqrt(x), x in [1e4, %g], %d points" % (N, len(rows)))
for i, nm in enumerate(names, start=1):
    v = [row[i] for row in rows]
    sc = sum(1 for a, b in zip(v, v[1:]) if a * b < 0)
    print("%-70s min %8.4f  max %8.4f  mean %8.4f  sign changes %2d" % (nm, min(v), max(v), sum(v) / len(v), sc))
