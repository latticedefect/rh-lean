# Quick test (not a receipt): weighted Vandermonde Z_k = prod_{a<b} (b - a)^(k_a k_b) on the points 1..N with integer
# weights k_a >= 0 (a confluent Vandermonde: multiplicity k_a at a). For every modulus q,
#   D_q := sum_{a<b, q | b-a} k_a k_b = m (x/q - 1) + (1/2) sum_c (K_c - K/q)^2,   m = S2/2, x = K^2/S2,
# (K = sum k, S2 = sum k^2, K_c the class sums mod q), so the count condition of the Gz door holds for every weight vector
# with no knowledge of the primes, and the door gives  Gz(x) <= E/m := log Z_k / m - (x log x - (1+gamma) x).
# log Z_k = sum_d R(d) log d, R the weights' autocorrelation. Measured: E/m, its coefficient c = (E/m)/x, the true Gz(x).
import math
GAMMA = 0.5772156649015329

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def Gz(x, P):
    s = 0.0
    for p in P:
        if p > x: break
        lp = math.log(p); q = p
        while q <= x:
            s += lp * (x / q - 1); q *= p
    return s - x * math.log(x) + (1 + GAMMA) * x

def run(N, phi, K0, P):
    k = [max(0, round(K0 * phi((a - 0.5) / N))) for a in range(1, N + 1)]
    K = sum(k); S2 = sum(v * v for v in k)
    m = S2 / 2; x = K * K / S2
    logZ = 0.0
    for d in range(1, N):
        R = 0
        for a in range(N - d):
            ka = k[a]
            if ka: R += ka * k[a + d]
        if R: logZ += R * math.log(d)
    main = x * math.log(x) - (1 + GAMMA) * x
    E = logZ / m - main
    return x, E, E / x, Gz(x, P)

phis = {
    'flat (Vandermonde)': lambda t: 1.0,
    'sin': lambda t: math.sin(math.pi * t),
    'sin^2': lambda t: math.sin(math.pi * t) ** 2,
    't(1-t)': lambda t: 4 * t * (1 - t),
    'arcsine 1/sqrt(t(1-t))': lambda t: 0.5 / math.sqrt(t * (1 - t)),
}
P = primes_upto(5000)
print(f"{'weights':>24} {'N':>5} {'K0':>4} {'x=K²/S2':>9} {'E/m':>10} {'c=(E/m)/x':>10} {'Gz(x)':>8}")
for name, phi in phis.items():
    for N, K0 in [(500, 12), (1000, 12), (2000, 12)]:
        x, E, c, g = run(N, phi, K0, P)
        print(f"{name:>24} {N:>5} {K0:>4} {x:>9.1f} {E:>10.3f} {c:>10.5f} {g:>8.3f}")
print(f"reference: gamma - 1/2 = {GAMMA - 0.5:.5f}")
