r"""
Kronecker-Hurwitz in the RHClose convention (2026-09-15).

H by reduced positive definite binary forms (a,b,c), b^2-4ac=-N, |b|<=a<=c,
b>=0 when |b|=a or a=c; weight 1/2 for (b=0,a=c), 1/3 for (b=a=c), else 1.
H(0)=0 (RHClose.BrandtEichlerTrace.hurwitzClassNumber, empty sum at N=0).

Tests:  untwisted(N) = sum_{s^2 < 4N} H(4N - s^2)
        maxdiv(N)   = sum_{d | N} max(d, N/d)
        claim: untwisted(N) == maxdiv(N) + 1/6 * [N is a square]
"""
import json, os, time

NMAX = 400
OUT = os.path.join("_out", "351_kronecker_hurwitz.jsonl")

Hcache = {}
def H(M):
    M = int(M)
    if M in Hcache:
        return Hcache[M]
    if M == 0:
        Hcache[0] = QQ(0)
        return Hcache[0]
    tot = QQ(0)
    amax = Integer(M // 3).isqrt() + 1
    for a in range(1, amax + 1):
        for b in range(-a, a + 1):
            num = b * b + M
            if num % (4 * a) != 0:
                continue
            c = num // (4 * a)
            if c < a:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            if b == 0 and a == c:
                tot += QQ(1) / 2
            elif b == a and a == c:
                tot += QQ(1) / 3
            else:
                tot += QQ(1)
    Hcache[M] = tot
    return tot

def untwisted(N):
    tot = QQ(0)
    s = 0
    bound = 4 * N
    while s * s < bound:
        term = H(bound - s * s)
        tot += term if s == 0 else 2 * term
        s += 1
    return tot

def maxdiv(N):
    return sum(Integer(max(d, N // d)) for d in Integer(N).divisors())

t0 = time.time()
bad = 0
with open(OUT, "w") as fh:
    for N in range(1, NMAX + 1):
        u = untwisted(N)
        m = QQ(maxdiv(N))
        sq = Integer(N).is_square()
        pred = m + (QQ(1) / 6 if sq else QQ(0))
        ok = bool(u == pred)
        if not ok:
            bad += 1
        fh.write(json.dumps({"N": int(N), "untwisted": str(u), "maxdiv": str(m),
                             "is_square": bool(sq), "predicted": str(pred),
                             "match": ok}) + "\n")
        fh.flush()
        if N % 50 == 0:
            print("N=%d  elapsed=%.1fs  mismatches=%d" % (N, time.time() - t0, bad))

print("range 1..%d  mismatches=%d" % (NMAX, bad))
print("H(0)=%s H(3)=%s H(4)=%s H(7)=%s H(12)=%s H(16)=%s" % (H(0), H(3), H(4), H(7), H(12), H(16)))
print("N=4: untwisted=%s maxdiv=%s" % (untwisted(4), maxdiv(4)))
