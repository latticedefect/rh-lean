# Quick test: an upper bound on the minimum (odd) weight of the binary QR code of length p by random information sets
# (Leon-type search: codewords with at most 2 nonzero coordinates on a random information set). Pure Python, bitmasks.
import json, random, sys, time, math
gens = {int(k): v for k, v in json.load(open("qr_gens.json")).items()}
ITERS = int(sys.argv[1]) if len(sys.argv) > 1 else 400
PMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 260
PMIN = int(sys.argv[3]) if len(sys.argv) > 3 else 0
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 20261120)
def rows_of(p):
    g = sum(1 << i for i, c in enumerate(gens[p]) if c)
    k = p - (len(gens[p]) - 1)
    return [g << i for i in range(k)], k
def search(p, iters):
    base, k = rows_of(p)
    best, bestodd = p, p
    for _ in range(iters):
        cols = list(range(p)); random.shuffle(cols)
        rows = list(base); piv = []
        r = 0
        for c in cols:
            if r == k: break
            m = 1 << c
            j = next((i for i in range(r, k) if rows[i] & m), None)
            if j is None: continue
            rows[r], rows[j] = rows[j], rows[r]
            for i in range(k):
                if i != r and rows[i] & m: rows[i] ^= rows[r]
            r += 1
        cand = rows[:]
        for i in range(k):
            ri = rows[i]
            for j in range(i + 1, k): cand.append(ri ^ rows[j])
        for w in cand:
            b = bin(w).count("1")
            if b < best: best = b
            if b & 1 and b < bestodd: bestodd = b
    return best, bestodd
print("p p%8 k best_weight best_odd_weight sqrt(p) d/sqrt(p) hi(eps=0.1)=p^0.55 in_hi(0.1) hi(eps=0.25)=p^0.625 in_hi(0.25) p^0.75 in_hi(eps=0.5) iters secs")
for p in sorted(gens):
    if p > PMAX or p < PMIN: continue
    t = time.time(); b, bo = search(p, ITERS)
    s = math.sqrt(p)
    print(p, p % 8, (p + 1) // 2, b, bo, "%.3f" % s, "%.3f" % (bo / s), "%.2f" % p ** 0.55, bo <= p ** 0.55,
          "%.2f" % p ** 0.625, bo <= p ** 0.625, "%.2f" % p ** 0.75, bo <= p ** 0.75, ITERS, "%.1f" % (time.time() - t))
    sys.stdout.flush()
