# Quick test: why the circle method reaches odd Goldbach and not even Goldbach, measured.
# S(a) = sum_{p <= N} log p e(p a). r2(n) = int_0^1 S(a)^2 e(-n a) da, r3(n) = int S^3 e(-n a). Exact on the grid a = j/M, M = 4N > 3N.
# Major arcs: |a - b/q| <= P/(qN), q <= P, (b, q) = 1 (disjoint for 2P^2 < N). Minor arcs: the rest. Two sizes of P:
#   P = N^(1/4), the size reached without GRH; P = sqrt(N)/4, the size GRH allows (S near b/q is mu(q)/phi(q) v + O(sqrt(qN) log^2)).
# Ternary: |minor part of r3(n)| <= sup_minor |S| * int_minor |S|^2. R3 = that bound / min_n major part; below 1 proves r3(n) > 0.
# Binary: the only general bound is |minor part of r2(n)| <= int_minor |S|^2 (Parseval), about N log(N/P) against a main term
#   about N. R2 = that bound / min_n major part; below 1 would prove r2(n) > 0. Expected to grow like log(N/P) for both P.
#   true = max_n |minor part of r2(n)| / major part of r2(n): what the minor arcs actually do at each n (the cancellation a
#   proof would have to find). E_bd/N: sum_n |minor part|^2 = int_minor |S|^4 (Parseval) bounds the count of n where the minor
#   part could beat the major part by int_minor |S|^4 / min major^2 (the "almost all n" argument), as a fraction of N.
# n runs over [N/2, N] (even n for r2, odd n for r3). M2/HL: median major part of r2(n) over S(n) n, S(n) the singular series.
# Run: sage -python even_barrier.py
import math, time
import numpy as np

C2 = 0.6601618158468696

def run(k, regime):
    t0 = time.time()
    N = 2 ** k
    M = 4 * N
    sieve = np.ones(N + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0]
    a = np.zeros(M); a[primes] = np.log(primes)
    S = np.fft.ifft(a) * M                       # S_j = sum_m a_m exp(2 pi i m j / M)
    P = int(round(N ** 0.25)) if regime == "N^1/4" else int(math.sqrt(N) / 4)
    major = np.zeros(M, dtype=bool)
    for q in range(1, P + 1):
        w = P * M / (q * N)
        bs = np.array([b for b in range(q) if math.gcd(b, q) == 1])
        c = bs * M / q
        lo = np.ceil(c - w).astype(np.int64)
        width = int(math.floor(2 * w)) + 2
        idx = (lo[:, None] + np.arange(width)[None, :])
        keep = np.abs(idx - c[:, None]) <= w
        major[idx[keep] % M] = True
    minor = ~major
    S2 = S * S
    r2 = np.fft.fft(S2).real / M
    M2 = np.fft.fft(np.where(major, S2, 0)).real / M
    m2n = r2 - M2
    S3 = S2 * S
    M3 = np.fft.fft(np.where(major, S3, 0)).real / M
    absS2 = np.abs(S) ** 2
    T2 = absS2.sum() / M
    m2 = absS2[minor].sum() / M
    m4 = (absS2[minor] ** 2).sum() / M
    sup = np.abs(S[minor]).max()
    ev = np.arange(N // 2, N + 1, 2)            # even n in [N/2, N]
    od = ev[:-1] + 1                            # odd n in [N/2, N]
    sing = np.full(N + 1, 2 * C2)
    for p in primes[1:]:
        sing[p::p] *= (p - 1) / (p - 2)
    hl = np.median(M2[ev] / (sing[ev] * ev))
    minM2 = M2[ev].min()
    R2 = m2 / minM2
    true = (np.abs(m2n[ev]) / M2[ev]).max()
    Ebd = m4 / minM2 ** 2
    R3 = sup * m2 / M3[od].min()
    meas = major.mean()
    exact = abs(T2 - (np.log(primes) ** 2).sum()) / T2
    return (f"{k:3d} {N:9d} {P:4d} {meas:6.3f} {m2 / T2:6.3f} {m2 / (N * math.log(N / P)):6.3f} {R2:7.2f} {true:7.3f}"
            f" {Ebd / N:9.2e} {R3:7.3f} {sup / N:7.4f} {hl:6.3f} {exact:8.1e} {time.time() - t0:5.1f}s")

for regime in ("N^1/4", "sqrt(N)/4"):
    print(f"P = {regime}")
    print("  k         N    P  meas  m2/T2 m2/NlgNP     R2    true     E_bd/N      R3   sup/N  M2/HL parseval  time")
    for k in range(12, 22):
        print(run(k, regime), flush=True)
