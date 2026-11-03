"""Primitive hyperbolic conjugacy classes of PSL2(Z) up to trace T, from cyclic words in R, L; check against sum of h+(D).

usage: sage -python psl2z.py [T=200] [OUTDIR]
Every hyperbolic class contains a cyclic word in R=[[1,1],[0,1]], L=[[1,0],[1,1]] with both letters; rotate to start with R, end with L.
Entries of R, L products are monotone (>= I entrywise), so a word w extended by u (ending in L) has trace >= tr(w L) = a+b+d: prune on it.
"""
import sys, os, math
from collections import Counter, defaultdict

T = int(sys.argv[1]) if len(sys.argv) > 1 else 200
outdir = sys.argv[2] if len(sys.argv) > 2 else None
nocheck = len(sys.argv) > 3 and sys.argv[3] == "nocheck"     # skip the class-number check (T large); writes classes_psl2z_T<T>.csv

def minrot(w):
    # least rotation (Booth) -- strings are short enough for the doubled-string min
    n = len(w)
    ww = w + w
    best = 0
    i, j, k = 0, 1, 0
    while i < n and j < n and k < n:
        a, b = ww[(i + k)], ww[(j + k)]
        if a == b:
            k += 1; continue
        if a > b:
            i = i + k + 1
        else:
            j = j + k + 1
        if i == j:
            j += 1
        k = 0
    return ww[min(i, j):min(i, j) + n]

def is_power(w):
    n = len(w)
    return (w + w).find(w, 1) != n

words = set()
# iterative DFS: (word, a, b, c, d)
stack = [("R", 1, 1, 0, 1)]
nodes = 0
while stack:
    w, a, b, c, d = stack.pop()
    nodes += 1
    if w[-1] == "L" and a + d <= T:
        words.add(w)
    # extension by u ending in L: need tr(w L) = a+b+d <= T
    if a + b + d > T:
        continue
    # w R = [[a, a+b],[c, c+d]]; w L = [[a+b, b],[c+d, d]]
    stack.append((w + "R", a, a + b, c, c + d))
    stack.append((w + "L", a + b, b, c + d, d))

def tr_of(w):
    a, b, c, d = 1, 0, 0, 1
    for ch in w:
        if ch == "R":
            a, b, c, d = a, a + b, c, c + d
        else:
            a, b, c, d = a + b, b, c + d, d
    return a + d

classes = {}
for w in words:
    classes[minrot(w)] = 1
prim = [w for w in classes if not is_power(w)]
nonprim = [w for w in classes if is_power(w)]
trace_prim = Counter(tr_of(w) for w in prim)
trace_all = Counter(tr_of(w) for w in classes)
print("nodes", nodes, "words(R..L, tr<=T)", len(words), "cyclic classes", len(classes), "primitive", len(prim), flush=True)

if nocheck:
    os.makedirs(outdir, exist_ok=True)
    import gzip
    with gzip.open(os.path.join(outdir, f"classes_psl2z_T{T}.csv.gz"), "wt") as f:
        f.write("t2,ell,wordlen,primitive,word\n")
        for w in sorted(classes, key=tr_of):
            t = tr_of(w)
            f.write(f"{float(t):.12f},{2*math.acosh(t/2):.12f},{len(w)},{0 if is_power(w) else 1},{w}\n")
    sys.exit(0)
# --- class-number check
from sage.all import BinaryQF_reduced_representatives, Integer, is_square
def fund_t(D):
    # minimal t with t^2 - D u^2 = 4, u >= 1, t <= T ; None if beyond T
    u = 1
    while True:
        t2 = D * u * u + 4
        if t2 > T * T:
            return None
        r = math.isqrt(t2)
        if r * r == t2:
            return r
        u += 1

hplus = defaultdict(int)
seenD = {}
for t in range(3, T + 1):
    N = t * t - 4
    u = 1
    while u * u <= N:
        if N % (u * u) == 0:
            D = N // (u * u)
            if D % 4 in (0, 1) and not is_square(D) and D > 4 - 1:
                if D not in seenD:
                    seenD[D] = (fund_t(D), len(BinaryQF_reduced_representatives(D, primitive_only=True)))
                ft, h = seenD[D]
                if ft == t:
                    hplus[t] += 0  # placeholder; add below once per D
        u += 1
for D, (ft, h) in seenD.items():
    if ft is not None:
        hplus[ft] += h
bad = []
for t in range(3, T + 1):
    if hplus[t] != trace_prim.get(t, 0):
        bad.append((t, hplus[t], trace_prim.get(t, 0)))
print("V2 mismatches (t, h+ sum, words):", bad[:20], "of", T - 2, "traces;", "PASS" if not bad else "FAIL", flush=True)
print("total primitive classes", sum(trace_prim.values()), "sum h+", sum(hplus.values()))
if outdir:
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "classes_psl2z.csv"), "w") as f:
        f.write("t2,ell,wordlen,primitive,word\n")
        for w in sorted(classes, key=tr_of):
            t = tr_of(w)
            f.write(f"{float(t):.12f},{2*math.acosh(t/2):.12f},{len(w)},{0 if is_power(w) else 1},{w}\n")
    with open(os.path.join(outdir, "psl2z_v2.txt"), "w") as f:
        f.write(f"T={T} words={len(words)} cyclic_classes={len(classes)} primitive={len(prim)} sum_hplus={sum(hplus.values())}\n")
        f.write(f"mismatches={bad}\n")
        f.write("t, primitive classes (words), sum h+(D) (class numbers)\n")
        for t in range(3, T + 1):
            f.write(f"{t} {trace_prim.get(t,0)} {hplus[t]}\n")
