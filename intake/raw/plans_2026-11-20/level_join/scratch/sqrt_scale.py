# quick test (not a receipt): the sqrt(x) scale on our side.  FamilyJoin.lean: Gm = (a0 + 14) Gz - 24 levelFluct,
#   levelFluct = levelTails - (7/12)(x log x - (1+gamma) x) - (l4/4 + l3/3) x,  levelTails = (1/4) T_4 + (1/3) T_3,
#   T_d(x) = sum_{n <= x} Lambda(n)(1 - chi_d(n))(x/n - 1)   (primes: the Brandt level's dimension minus mass, Riesz weight)
# and the Hecke-2 twin: Gm = (a0 + 8) Gz - 4 traceFluct, traceTails = (1/2) T_8 + T_7 + (1/2) T_4.
# Prints, over sqrt(x): Gz, levelFluct, traceFluct, and the two family sums with a0 = 1.
import sys, math
N = int(float(sys.argv[1])); l4, l3, l8, l7 = map(float, sys.argv[2:6])
g = 0.5772156649015329
def chi(D, n):
    if D == -4: return (0, 1, 0, -1)[n % 4]
    if D == -3: return (0, 1, -1)[n % 3]
    if D == -8: return 0 if n % 2 == 0 else (1 if n % 8 in (1, 3) else -1)
    if D == -7: return 0 if n % 7 == 0 else (1 if n % 7 in (1, 2, 4) else -1)
sieve = bytearray([1]) * (N + 1); sieve[0:2] = b'\0\0'
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
ev = []
for p in range(2, N + 1):
    if sieve[p]:
        lp = math.log(p); q = p
        while q <= N: ev.append((q, lp)); q *= p
ev.sort()
grid = sorted(set(int(round(10 ** (3 + 4 * k / 64))) for k in range(65)))
Ds = (-4, -3, -8, -7)
A = 0.0; P = 0.0; AC = {D: 0.0 for D in Ds}; PC = {D: 0.0 for D in Ds}
rows = []; gi = 0; j = 0
for x in grid:
    while j < len(ev) and ev[j][0] <= x:
        n, lam = ev[j]; A += lam / n; P += lam
        for D in Ds:
            c = chi(D, n)
            if c: AC[D] += c * lam / n; PC[D] += c * lam
        j += 1
    Sz = x * A - P
    S = {D: x * AC[D] - PC[D] for D in Ds}
    main = x * math.log(x) - (1 + g) * x
    Gz = Sz - main
    T = {D: Sz - S[D] for D in Ds}
    levelTails = T[-4] / 4 + T[-3] / 3
    levelFluct = levelTails - (7 / 12) * main - (l4 / 4 + l3 / 3) * x
    traceTails = T[-8] / 2 + T[-7] + T[-4] / 2
    traceFluct = traceTails - 2 * main - (l8 / 2 + l7 + l4 / 2) * x
    r = math.sqrt(x)
    rows.append((x, Gz / r, levelFluct / r, traceFluct / r, (15 * Gz - 24 * levelFluct) / r, (9 * Gz - 4 * traceFluct) / r))
print("     x        Gz/sqrt   levelFluct/sqrt  traceFluct/sqrt   Gm(3,4)/sqrt   Gm(1,2,1)/sqrt")
for r in rows[::4]: print("%9d  %10.4f  %12.4f  %14.4f  %13.4f  %13.4f" % r)
for name, k in (("Gz", 1), ("levelFluct", 2), ("traceFluct", 3), ("Gm(3,4) = 15 Gz - 24 levelFluct", 4), ("Gm(1,2,1) = 9 Gz - 4 traceFluct", 5)):
    v = [r[k] for r in rows if r[0] >= 10000]
    print("%-34s over sqrt(x), x in [1e4, %g], %d points: min %9.4f  max %9.4f" % (name, N, len(v), min(v), max(v)))
