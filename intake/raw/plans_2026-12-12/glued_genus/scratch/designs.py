# Copied 2026-12-12 unchanged below this line from another session's scratchpad (/private/tmp/claude-501/s/824713970963/scratchpad/designs.py), read end to end before copying; the receipt version is compute/sage/glued_genus_designs/.
"""Design strength of the glued objects: the largest t with every harmonic polynomial of degree <= t averaging to 0 on
the set (equivalently: moments of (x.u) match the sphere's). Checked for random directions u."""
import numpy as np, itertools, math
rng = np.random.default_rng(1)
def sphere_moment(n, k):              # E[(x.u)^k] for x uniform on S^{n-1}, |u| = 1, k even
    num = math.prod(range(k - 1, 0, -2)); den = math.prod(n + 2*j for j in range(k // 2)); return num / den
def strength(X, kmax=14, trials=4):
    X = np.asarray(X, float); n = X.shape[1]; X = X / np.linalg.norm(X, axis=1, keepdims=True)
    t = 0
    for k in range(2, kmax + 1, 2):
        ok = True
        for _ in range(trials):
            u = rng.normal(size=n); u /= np.linalg.norm(u)
            if abs(np.mean((X @ u) ** k) - sphere_moment(n, k)) > 1e-9: ok = False
        if not ok: return k - 1
        t = k + 1                       # odd moments vanish by x -> -x symmetry
    return t
# E8 roots (D8 + Z2 glue)
E8 = [v for v in itertools.product([-2, -1, 0, 1, 2], repeat=8) if sum(x*x for x in v) == 2 and sum(v) % 2 == 0]
E8 += [tuple(s/2 for s in sg) for sg in itertools.product([1, -1], repeat=8) if sg.count(-1) % 2 == 0]
# 120 unit icosians (600-cell)
phi = (1 + 5**0.5)/2; sig = 1/phi
ic = [tuple(s if i == p else 0 for i in range(4)) for p in range(4) for s in (1, -1)]
ic += [tuple(x/2 for x in sg) for sg in itertools.product([1, -1], repeat=4)]
even = [p for p in itertools.permutations(range(4)) if sum(1 for i in range(4) for j in range(i+1, 4) if p[i] > p[j]) % 2 == 0]
for p in even:
    for sg in itertools.product([1, -1], repeat=3):
        vals = [0, sg[0], sg[1]*sig, sg[2]*phi]; c = [0]*4
        for a, b in zip(range(4), p): c[b] = vals[a]
        ic.append(tuple(x/2 for x in c))
# Leech minimal vectors from the Golay code (sqrt8-scaled coordinates)
g = [0, 2, 4, 5, 6, 10, 11]; rows = []
for s in range(12):
    w = 0
    for e in g: w |= 1 << (e + s)
    rows.append(w)
code = set()
for c in itertools.product((0, 1), repeat=12):
    w = 0
    for b, r in zip(c, rows):
        if b: w ^= r
    code.add(w | ((bin(w).count("1") % 2) << 23))
L = []
for i in range(24):
    for j in range(i+1, 24):
        for si in (4, -4):
            for sj in (4, -4):
                v = [0]*24; v[i] = si; v[j] = sj; L.append(v)
for w in code:
    if bin(w).count("1") == 8:
        pos = [i for i in range(24) if w >> i & 1]
        for sg in itertools.product([1, -1], repeat=8):
            if sg.count(-1) % 2 == 0:
                v = [0]*24
                for p_, s_ in zip(pos, sg): v[p_] = 2*s_
                L.append(v)
for w in code:
    for j in range(24):
        v = [(-1 if (w >> i & 1) else 1) for i in range(24)]
        v[j] = 3 if (w >> j & 1) else -3
        L.append(v)
print(f"E8 roots: {len(E8)} vectors, design strength {strength(E8)}")
print(f"unit icosians (600-cell): {len(ic)} vectors, design strength {strength(ic)}")
print(f"Leech minimal vectors: {len(L)} vectors, design strength {strength(L)}")
