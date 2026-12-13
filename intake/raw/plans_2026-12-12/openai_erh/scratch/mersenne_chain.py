# Quick test (Tom: "its doubling from z2 -> e8 the ergosphere and teh frobenius inversion show it").
# Rung D = 2^m is the Kerr hole with Frobenius pair {1, p}, p = D - 1 = 2^m - 1 (record: foldKerr_horizons, r- = 1/2,
# r+ = (D-1)/2). The doubling side gives the cube code RM(r, m) of length 2^m; the Frobenius side gives, when p is prime and
# 2 is a square mod p, the extended quadratic-residue code on the p + 1 points of P^1(F_p). At m = 3 they are the same code
# (record: RH.TwoSheets.qr7_eq_cube). Here: for m = 2..7, is p prime, is 2 a square mod p, is the extended QR code
# doubly even and self-dual, and is it the same code as RM((m-1)/2, m), tested by an invariant of equivalence:
# the multiset of intersection sizes of pairs of minimum-weight words.
import itertools
from collections import Counter

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def span_words(rows, limit=1 << 17):
    words = {0}
    for g in rows:
        words |= {w ^ g for w in words}
        if len(words) > limit:
            return None
    return words

def rank2(rows):
    rows = list(rows); r = 0
    basis = []
    for v in rows:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v); r += 1
    return r

def ext_qr(p):
    Q = {(x * x) % p for x in range(1, p)}
    # coordinates 0..p-1 are F_p, coordinate p is infinity; generators: translates of the indicator of {0} u N (N nonresidues)
    # extended by parity, plus the all-ones word
    N = set(range(1, p)) - Q
    rows = []
    for t in range(p):
        S = {(t + x) % p for x in (N | {0})}
        w = sum(1 << j for j in S)
        if len(S) % 2:
            w |= 1 << p
        rows.append(w)
    rows.append((1 << (p + 1)) - 1)
    return rows

def rm(r, m):
    pts = list(itertools.product([0, 1], repeat=m))
    rows = []
    for k in range(r + 1):
        for S in itertools.combinations(range(m), k):
            rows.append(sum(1 << j for j, x in enumerate(pts) if all(x[i] for i in S)))
    return rows

def profile(words):
    ws = [w for w in words if w]
    d = min(bin(w).count("1") for w in ws)
    mins = [w for w in ws if bin(w).count("1") == d]
    inter = Counter(bin(a & b).count("1") for a, b in itertools.combinations(mins, 2))
    return d, len(mins), dict(sorted(inter.items()))

for m in range(2, 8):
    D = 2 ** m; p = D - 1
    line = f"m={m} D={D} p={p} prime={is_prime(p)} p%8={p % 8}"
    if is_prime(p) and p % 8 in (1, 7):
        Q = ext_qr(p)
        k = rank2(Q)
        line += f" extQR dim={k} self_dual={2 * k == D and all(bin(a & b).count('1') % 2 == 0 for a in Q for b in Q)}"
        if m % 2 == 1:
            R = rm((m - 1) // 2, m)
            WQ, WR = span_words(Q), span_words(R)
            if WQ is not None and WR is not None:
                pq, pr = profile(WQ), profile(WR)
                line += f"\n   extQR: dmin={pq[0]} count={pq[1]} intersections={pq[2]}"
                line += f"\n   RM({(m - 1) // 2},{m}): dmin={pr[0]} count={pr[1]} intersections={pr[2]}"
                line += f"\n   same invariant: {pq == pr}"
            else:
                line += " (span too large for this test)"
    print(line)

# Finer invariant at m = 5: how many minimum-weight words contain each 4-subset of the 32 coordinates.
# In RM(2,5) the weight-8 words are the affine 3-flats of F_2^5: every 4-set lies in 1 of them, or in 7 when it is a 2-flat.
def four_profile(words):
    mins = [w for w in words if bin(w).count("1") == 8]
    cnt = Counter()
    for w in mins:
        S = [j for j in range(32) if w >> j & 1]
        for T in itertools.combinations(S, 4):
            cnt[T] += 1
    total = 32 * 31 * 30 * 29 // 24
    hist = Counter(cnt.values())
    hist[0] = total - len(cnt)
    return dict(sorted(hist.items()))

print("4-subset multiplicities, extQR(31):", four_profile(span_words(ext_qr(31))))
print("4-subset multiplicities, RM(2,5):  ", four_profile(span_words(rm(2, 5))))
