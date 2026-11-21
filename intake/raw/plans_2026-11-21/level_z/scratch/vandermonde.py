# Quick test (not a receipt): the Vandermonde determinant V_N = prod_{1<=i<j<=N} (j - i) as the auxiliary integer Z of the
# Gz door (RH.GzAuxiliary.GzAuxM / RH.LevelZ at the trivial character), with multiplicity m = N/2 and x = N.
# Divisibility: v_p(V_N) = sum_k sum_{j>=1, j p^k < N} (N - j p^k)  (pairs at distance a multiple of p^k).
# Count condition: m * Sz(N) <= sum_p v_p log p.  Size: log|V_N| = sum_{d<N} (N - d) log d.
# Excess per copy E/m = (log V_N - m (N log N - (1+gamma) N)) / m; the door then gives Gz(N) <= E/m.
import math
GAMMA = 0.5772156649015329

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def run(N):
    P = primes_upto(N)
    Sz = 0.0
    vsum = 0.0
    surplus = 0.0
    for p in P:
        lp = math.log(p); q = p
        while q <= N:
            Sz += lp * (N / q - 1)
            J = (N - 1) // q
            v = J * N - q * J * (J + 1) // 2           # sum_{j=1}^{J} (N - j q)
            vsum += v * lp
            r = N % q
            surplus += lp * r * (q - r) / (2 * q)
            q *= p
    logV = sum((N - d) * math.log(d) for d in range(1, N))
    m = N / 2
    main = N * math.log(N) - (1 + GAMMA) * N
    Gz = Sz - main
    E = logV - m * main
    fact_excess = math.lgamma(N + 1) - main        # m = 1 factorial: log N! - main
    return dict(N=N, Gz=Gz, count_ok=(m * Sz <= vsum + 1e-6 * vsum), vsum_minus_logV=vsum - logV,
                E_per_copy=E / m, predicted=(GAMMA - 0.5) * N + math.log(2 * math.pi),
                surplus_per_copy=surplus / m, factorial_per_copy=fact_excess, sqrtN=math.sqrt(N))

print(f"{'N':>6} {'Gz(N)':>10} {'count':>6} {'Σv log p − log V':>17} {'E/m (Vandermonde)':>18} {'(γ−½)N+log2π':>14} {'surplus/m':>10} {'factorial E':>12} {'√N':>8}")
for N in [50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000]:
    d = run(N)
    print(f"{d['N']:>6} {d['Gz']:>10.3f} {str(d['count_ok']):>6} {d['vsum_minus_logV']:>17.3e} {d['E_per_copy']:>18.3f} "
          f"{d['predicted']:>14.3f} {d['surplus_per_copy']:>10.3f} {d['factorial_per_copy']:>12.3f} {d['sqrtN']:>8.2f}")
