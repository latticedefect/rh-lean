# Quick test (not a receipt), continuation of weighted_vandermonde.py: the sin weights at finer integer resolution K0,
# to separate the weights' rounding noise from the smooth part of the excess. Same quantities.
import math, sys
sys.path.insert(0, '.')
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
    E = logZ / m - (x * math.log(x) - (1 + GAMMA) * x)
    return x, E, Gz(x, P)

P = primes_upto(10000)
phi = lambda t: math.sin(math.pi * t)
print(f"{'N':>5} {'K0':>6} {'x':>9} {'E/m':>10} {'(E/m)/x':>9} {'(E/m)/sqrt x':>12} {'Gz(x)':>8}")
for N in [500, 1000, 2000, 4000]:
    for K0 in [12, 50, 200, 1000]:
        x, E, g = run(N, phi, K0, P)
        print(f"{N:>5} {K0:>6} {x:>9.1f} {E:>10.3f} {E / x:>9.5f} {E / math.sqrt(x):>12.4f} {g:>8.3f}", flush=True)
