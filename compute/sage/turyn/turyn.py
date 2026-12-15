# Turyn: Golay from three copies of the rung-3 code (OpenAI's tensor) and one twist; Leech from three E8s.
# Checks the statements of Vendor/Whole/Dec14/Turyn/Turyn.lean (RH.Turyn) and prints the certificates it uses.
# Run: sage -python compute/sage/turyn/turyn.py > compute/receipts/2026-12-14_turyn/log.txt
from sage.all import *
import itertools, time, cypari2

pari = cypari2.Pari()
T_START = time.time()
FAIL = []
def check(name, ok):
    print(("ok   " if ok else "FAIL ") + name)
    if not ok:
        FAIL.append(name)

F = GF(2)
print("== Part 1: the cube's code H, the twist pi = x^-1 on F8, Turyn's code ==")
R = PolynomialRing(F, 'z'); z = R.gen()
K = GF(8, 'al', modulus=z**3 + z + 1); al = K.gen()
def el(x): return sum(((x >> k) & 1) * al**k for k in range(3))
def idx(e):
    v = e.polynomial().list() + [0, 0, 0]
    return int(v[0]) + 2 * int(v[1]) + 4 * int(v[2])
inv = [idx(el(x)**-1) if x else 0 for x in range(8)]
print("pi = inversion on F2[al]/(al^3+al+1), on the 8 points by bits:", inv)
check("pi equals Lean inv8 = ![0,1,5,6,7,2,3,4]", inv == [0, 1, 5, 6, 7, 2, 3, 4])
def bit(k, x): return (x >> k) & 1
def rmword(av, b): return tuple((sum(av[k] * bit(k, x) for k in range(3)) + b) % 2 for x in range(8))
H = set(rmword(av, b) for av in itertools.product([0, 1], repeat=3) for b in [0, 1])
piH = set(tuple(w[inv[x]] for x in range(8)) for w in H)
check("H ∩ pi(H) = {0, 1}", sorted(H & piH) == [(0,)*8, (1,)*8])
for g, target, nm in [(z**3 + z + 1, H, "H"), (z**3 + z**2 + 1, piH, "pi(H)")]:
    C = codes.CyclicCode(generator_pol=g, length=7)
    words = set()
    for c in C:
        w = [0]*8
        for i in range(7):
            w[idx(al**i)] = int(c[i])
        w[0] = sum(int(t) for t in c) % 2
        words.add(tuple(w))
    check("%s = extended cyclic code of %s (position al^i, parity at 0)" % (nm, g), words == target)
def xs(*v):
    r = 0
    for t in v: r ^= t
    return r
check("APN, 2-flat form", all(xs(inv[x], inv[x ^ a], inv[x ^ b], inv[x ^ a ^ b]) != 0
      for x in range(8) for a in range(1, 8) for b in range(1, 8) if a != b))
check("APN, x -> pi(x+a)+pi(x) at most 2-to-1", all(sum(1 for x in range(8) if inv[x ^ a] ^ inv[x] == c) <= 2
      for a in range(1, 8) for c in range(8)))
def dot(u, x): return bin(u & x).count('1') % 2
def walsh(f, u, v): return sum((-1)**((dot(u, f[x]) + dot(v, x)) % 2) for x in range(8))
W = {(u, v): walsh(inv, u, v) for u in range(8) for v in range(8)}
print("Walsh spectrum of pi, rows u = 1..7:")
for u in range(1, 8): print("  u =", u, [W[(u, v)] for v in range(8)])
check("Walsh values of pi (u != 0) are {0, ±4}", set(W[(u, v)] for u in range(1, 8) for v in range(8)) == {0, 4, -4})
check("each row u != 0: Parseval 64, four nonzero values", all(sum(W[(u, v)]**2 for v in range(8)) == 64 and
      sum(1 for v in range(8) if W[(u, v)] != 0) == 4 for u in range(1, 8)))
def vec(x): return vector(F, [(x >> k) & 1 for k in range(3)])
def num(v): return int(v[0]) + 2 * int(v[1]) + 4 * int(v[2])
agl = []
for M in GL(3, F):
    M = M.matrix()
    for c in range(8):
        agl.append([num(M * vec(x) + vec(c)) for x in range(8)])
check("|AGL(3,2)| = 1344", len(agl) == 1344)
check("every affine map sends H onto H", all(set(tuple(w[f[x]] for x in range(8)) for w in H) == H for f in agl))
check("every affine map: each Walsh row u != 0 is a single ±8", all(sorted(abs(walsh(f, u, v)) for v in range(8)) == [0]*7 + [8]
      for f in agl for u in range(1, 8)))
check("pi is not affine (pi(H) != H)", inv not in agl and piH != H)
# Weil side: Walsh = Kloosterman sums = #E_a(F8) - 8
def tr(e): return int(e.trace())
lam = {}
for u in range(8):
    for l in K:
        if all(tr(l * el(y)) == dot(u, y) for y in range(8)):
            lam[u] = l
check("each bit functional y -> u.y is y -> Tr(lam_u y)", len(lam) == 8)
def kl(a): return sum((-1)**(tr((x**-1 if x != 0 else K(0)) + a * x)) for x in K)
check("W(u, v) = Kloosterman sum K(lam_u lam_v) for u != 0", all(W[(u, v)] == kl(lam[u] * lam[v]) for u in range(1, 8) for v in range(8)))
ell = []
for a in K:
    if a == 0: continue
    E = EllipticCurve(K, [1, 0, 0, 0, a])
    ell.append((a, E.cardinality(), kl(a)))
print("E_a: y^2 + xy = x^3 + a over F8: (a, #E_a(F8), K(a)) =", [(str(a), n, k) for a, n, k in ell])
check("#E_a(F8) = 8 + K(a) for all a != 0 (Lachaud-Wolfmann)", all(n == 8 + k for a, n, k in ell))
check("Hasse |#E_a - 9| <= 2 sqrt 8 for all a != 0", all(abs(n - 9) <= 2 * sqrt(8.0) for a, n, k in ell))

hamGen = matrix(F, [[1]*8, [0,1,0,1,0,1,0,1], [0,0,1,1,0,0,1,1], [0,0,0,0,1,1,1,1]])
hamPi = matrix(F, [[hamGen[i][inv[x]] for x in range(8)] for i in range(4)])
Z8 = [0]*8
def turyn_gen(g, gp):
    rows = []
    for r in range(12):
        i, j = r % 4, r // 4
        if j == 0: rows.append(list(g[i]) + Z8 + list(g[i]))
        elif j == 1: rows.append(Z8 + list(g[i]) + list(g[i]))
        else: rows.append(list(gp[i]) * 3)
    return matrix(F, rows)
TG = turyn_gen(hamGen, hamPi)
T = LinearCode(TG)
wd = T.weight_distribution()
print("T weight distribution (weights 0..24):", wd)
check("T: dim 12, weights 1 + 759 + 2576 + 759 + 1", T.dimension() == 12 and
      [(i, c) for i, c in enumerate(wd) if c] == [(0, 1), (8, 759), (12, 2576), (16, 759), (24, 1)])
check("T self-dual", T.dual_code() == T)
print("turynMask =", [sum(int(TG[r][c]) << c for c in range(24)) for r in range(12)])
golay = matrix(F, [[int(t) for t in r.split(',')] for r in """1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1;0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,1,0,0,1,0;0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,1,0,1,0,1,1;0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,1,0,1,1,0;0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,0,0,1;0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,0,1;0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1;0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,0,0,0;0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,0,0;0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,0;0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1,0,1;0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1,1""".split(';')])
Gc = LinearCode(golay)
ok, p = T.is_permutation_equivalent(Gc, algorithm="verbose")
sigma = [p(i + 1) - 1 for i in range(24)]
Tset = set(tuple(int(t) for t in w) for w in T)
Gset = set(tuple(int(t) for t in w) for w in Gc)
print("turynSigma (Golay letter i = T letter sigma i):", sigma)
check("sigma = Lean turynSigma", sigma == [0, 1, 2, 3, 4, 8, 22, 5, 12, 21, 7, 23, 6, 19, 11, 13, 14, 10, 18, 15, 17, 16, 20, 9])
check("{w o sigma : w in T} = <golayGen>", set(tuple(w[sigma[i]] for i in range(24)) for w in Tset) == Gset)
check("T is permutation-equivalent to Sage's GolayCode(GF(2))", T.is_permutation_equivalent(codes.GolayCode(F)))
T0G = turyn_gen(hamGen, hamGen)
T0 = LinearCode(T0G)
wd0 = T0.weight_distribution()
print("control T0 (no twist) weight distribution:", [(i, c) for i, c in enumerate(wd0) if c])
check("control: 42 words of weight 4, = Hamming^3", wd0[4] == 42 and
      T0 == LinearCode(block_diagonal_matrix([hamGen]*3, subdivide=False)))

print()
print("== Part 2: Leech from three E8s ==")
rootB = matrix(ZZ, [[-1,0,0,-1,0,-1,1,0],[0,2,0,0,0,0,0,0],[2,0,0,0,0,0,0,0],[-1,-1,-1,1,0,0,0,0],
                    [0,0,2,0,0,0,0,0],[0,0,-1,-1,-1,1,0,0],[0,0,0,0,2,0,0,0],[0,0,0,0,-1,-1,-1,1]])
E8 = (rootB * rootB.T / 2).change_ring(ZZ)
check("rootB rootB^T = 2 E8 (Cartan)", E8 == CartanMatrix(['E', 8]))
had = matrix(ZZ, 8, 8)
for x in range(0, 8, 2):
    had[x, x] = 1; had[x, x+1] = 1; had[x+1, x] = 1; had[x+1, x+1] = -1
KA = (rootB * had.T * rootB.inverse()).change_ring(ZZ)
S = []
for i in range(8):
    e = matrix(ZZ, 8, 1); e[i, 0] = 1
    S.append(identity_matrix(ZZ, 8) - (E8 * e) * e.T)
KB = KA * S[0] * S[1] * S[3] * S[5]
check("KA, KB similarities of norm 2", KA * E8 * KA.T == 2 * E8 and KB * E8 * KB.T == 2 * E8)
SA = matrix(F, KA).row_space(); SB = matrix(F, KB).row_space()
check("A/2E, B/2E: 4-dim, A ∩ B = 2E", SA.dimension() == 4 and SB.dimension() == 4 and SA.intersection(SB).dimension() == 0)
# shortest Weyl word: BFS over words in simple reflections
start = identity_matrix(ZZ, 8); start.set_immutable()
seen = {start: ()}; frontier = [start]; shortest = None
for L in range(1, 6):
    nf = []
    for Wm in frontier:
        for i in range(8):
            W2 = Wm * S[i]; W2.set_immutable()
            if W2 in seen: continue
            seen[W2] = seen[Wm] + (i,); nf.append(W2)
            if shortest is None and matrix(F, KA * W2).row_space().intersection(SA).dimension() == 0:
                shortest = seen[W2]
    frontier = nf
    if shortest: break
print("shortest word in simple reflections moving A off itself:", shortest)
check("shortest twisting word has length 4", shortest is not None and len(shortest) == 4)
Z = zero_matrix(ZZ, 8, 8); A = KA * rootB; Bm = KB * rootB
Lit = block_matrix(ZZ, [[A, Z, A], [Z, A, A], [Bm, Bm, Bm]], subdivide=False)
G = (Lit * Lit.T / 4)
check("dot products of the Turyn basis divisible by 4", all(t in ZZ for t in G.list()))
G = G.change_ring(ZZ)
check("Gram det = 1, even", G.det() == 1 and all(G[i, i] % 2 == 0 for i in range(24)))
# with the 2E fudge in the third slot the lattice is the same (index 1)
MR = block_matrix(ZZ, [[Z, Z, 2 * rootB]], subdivide=False)
check("{(a+x, b+x, a+b+x)} already contains (0, 0, 2E): index 1", Lit.row_module(ZZ) == block_matrix(ZZ, [[Lit], [MR]], subdivide=False).row_module(ZZ))
mm2 = pari.qfminim(pari(G), 2, 0)
mm4 = pari.qfminim(pari(G), 4, 0)
mm6 = pari.qfminim(pari(G), 6, 0)
print("vectors of norm <= 2, <= 4, <= 6 (pari counts ±):", mm2[0], mm4[0], mm6[0])
check("no roots (norm 2), minimum norm 4", int(mm2[0]) == 0 and int(mm4[1]) == 4)
check("196560 minimal vectors", int(mm4[0]) == 196560)
check("16773120 vectors of norm 6", int(mm6[0]) - int(mm4[0]) == 16773120)
# Sage's Leech: from Sage's own GolayCode, sqrt(8)-scaled standard construction
Cg = codes.GolayCode(F).generator_matrix()
gens = [[2 * int(t) for t in r] for r in Cg.rows()]
for i in range(23):
    v = [0]*24; v[i] = 4; v[i+1] = 4; gens.append(v)
v = [0]*24; v[0] = 8; gens.append(v)
gens.append([-3] + [1]*23)
Bl = matrix(ZZ, gens).row_module(ZZ).basis_matrix()
GL_ = (Bl * Bl.T / 8).change_ring(ZZ)
check("Sage-Golay Leech: det 1, 196560 minimal vectors", GL_.det() == 1 and int(pari.qfminim(pari(GL_), 4, 0)[0]) == 196560)
t = time.time()
X = pari.qfisom(pari(G), pari(GL_))
Xs = matrix(ZZ, 24, 24, lambda i, j: int(X[i, j]))
print("qfisom time %.1f s" % (time.time() - t))
check("isometry X: G = X^T G_Leech X, det X = ±1", Xs.T * GL_ * Xs == G and abs(Xs.det()) == 1)
print()
print("checks failed:", FAIL)
print("VERDICT:", "positive" if not FAIL else "negative")
print("wall time %.1f s" % (time.time() - T_START))
