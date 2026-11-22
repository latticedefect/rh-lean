# Quick test (scratch, not a receipt): the cusp parts of rungs 24 (Leech: Delta, weight 12, k = 11) and 32 (Delta*E4, the
# weight-16 eigenform, k = 15) against the photon sigma_k(p) at the touch (RungsTouch.cusp_gap_weight: Deligne's bound gives
# (1 + p^k) - |a_p| >= (p^(k/2) - 1)^2). Also the Leech shell r(2p) = (65520/691)(sigma_11(p) - tau(p)): the photon minus the cusp.
import math
N = 1000
def mul(a, b):
    c = [0] * N
    for i, x in enumerate(a):
        if x:
            for j in range(N - i):
                c[i + j] += x * b[j]
    return c
P = [0] * N  # prod (1 - q^n) by the pentagonal theorem
k = 0
while True:
    done = True
    for s in (1, -1):
        e = (k * (3 * k - s)) // 2 if k else 0
        if e < N:
            P[e] += (-1) ** k if (k or s == 1) else 0; done = False
    if done: break
    k += 1
P2 = mul(P, P); P4 = mul(P2, P2); P8 = mul(P4, P4); P16 = mul(P8, P8); P24 = mul(P16, P8)
tau = [0] + P24[:N - 1]           # tau(n) = coeff of q^n in q * prod(1 - q^n)^24
def sigma(k, n): return sum(d ** k for d in range(1, n + 1) if n % d == 0)
E4 = [1] + [240 * sigma(3, n) for n in range(1, N)]
a16 = mul(tau, E4)                # Delta * E4, the normalized weight-16 eigenform
assert tau[1] == 1 and tau[2] == -24 and a16[1] == 1
primes = [p for p in range(2, N) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
for name, a, kk in (("rung 24 (Leech, Delta)", tau, 11), ("rung 32 (Delta*E4)", a16, 15)):
    worst, wp, closest, cp = 1e300, 0, 0, 0
    for p in primes:
        ap = a[p]
        assert ap * ap <= 4 * p ** kk, (name, p)           # Deligne, exactly in integers
        gap = (1 + p ** kk) - abs(ap); need = (math.sqrt(p ** kk) - 1) ** 2
        r = gap / need
        if r < worst: worst, wp = r, p
        f = abs(ap) / (2 * math.sqrt(p ** kk))
        if f > closest: closest, cp = f, p
    print(f"{name}: {len(primes)} primes < {N}: |a_p| <= 2 p^(k/2) at every prime (exact, a_p^2 <= 4 p^k in integers); "
          f"closest |a_p|/(2 p^(k/2)) = {closest:.4f} at p = {cp}, so the gap exceeds (p^(k/2) - 1)^2 by 2 p^(k/2) - |a_p| >= "
          f"{1 - closest:.4f} * 2 p^(k/2) (the ratio gap/(p^(k/2) - 1)^2 is 1 + O(p^(-k/2)) at these weights: {worst:.12f} at p = {wp})")
shells = [(p, 65520 * (sigma(11, p) - tau[p]) // 691) for p in primes[:6]]
assert all(65520 * (sigma(11, p) - tau[p]) % 691 == 0 for p in primes)
print("Leech shells r(2p) = (65520/691)(sigma_11(p) - tau(p)), the photon minus the cusp:", shells)
print("check r(4) = 196560:", 65520 * (sigma(11, 2) - tau[2]) // 691)
