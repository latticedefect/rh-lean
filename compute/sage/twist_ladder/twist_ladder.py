# twist_ladder (2026-12-14). Tom: "or hamming, we seem to have a match and see how it changes in dimension or
# projection", then "Yes, build it".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_twist_ladder/RUN.md):
#   QUESTION: The twist is inversion pi(x) = x^-1 (0 -> 0) on F_{2^n}. (A) For n = 3..8, on the bit-vector models of
#   RH.TwistLadder (F_2[X]/(X^n + R(X)), trace = bit b): differential uniformity, the Walsh spectrum
#   W(u, v) = sum_x (-1)^Tr(u pi(x) + v x) (u != 0) by direct summation, its maximum against 2^((n+1)/2), 2*2^(n/2)
#   and 1 + 2*2^(n/2); W(u, v) = K(uv); the Kloosterman value counts against the Lean tables spectrum_n.
#   (B) #E_a(F_q) for E_a: y^2 + xy = x^3 + a by Sage's EllipticCurve.cardinality() (a != 0, n = 3..8) and by brute
#   force (all a, n = 3..6), against q + K(a); the sign of the trace of Frobenius t = q + 1 - #E; Hasse |t| <= 2 sqrt q.
#   (C) n = 3, k = 1..4: K over F_{8^k} at a in F_8 against 1 - V_k(1 - K_8(a), 8), the Lucas tower; a = 0 as a
#   control; the angle form 1 - 2 q^{k/2} cos(k theta); Tr_{nk} = Tr_n o Tr_rel; the embedding tables F_8 -> F_{2^{3k}}
#   for the Lean models. (D) Turyn one level up: C = RM(2,5) [32,16,8] on F_32 (Lean model n = 5), pi(C) its twist by
#   inversion, T = {(a+x, b+x, a+b+x) : a, b in C, x in pi(C)}; dimension, self-duality, double evenness, C cap pi(C),
#   minimum weight (Sage's minimum_distance under a time limit, then a two-information-set enumeration, then
#   random-information-set sampling for low-weight counts); the untwisted control x in C.
#   HYPOTHESIS: (A) DU = 2 for odd n, 4 for even n; spectra as in the Lean tables; max |W| = 4, 8, 12, 16, 20, 32;
#   almost bent only at n = 3. (B) #E_a = q + K(a) for every a, so t = 1 - K(a). (C) the tower holds for every a != 0,
#   k = 1..4, and fails at a = 0 (K = 0 at every level). (D) T and the control are [96, 48] doubly-even self-dual
#   (forced by the construction); C cap pi(C) = {0, 1} (the Golay pattern); d(T) = 16; d(control) = 8.
#   REFUTES (stop, a Lean statement contradicted): any mismatch in (A)-(C) with the Lean statements (spectrum tables,
#   DU, the curve count, the Lucas identity for a != 0, the trace tower). The hypotheses in (D) are predictions only;
#   a different d or intersection refutes them, not a theorem.
#   NODES: (none)
# Run: sage -python compute/sage/twist_ladder/twist_ladder.py > compute/receipts/2026-12-14_twist_ladder/log.txt
import itertools
import math
import os
import random
import re
import time

import numpy as np
import multiprocessing as mp

from sage.all import GF, EllipticCurve, LinearCode, PolynomialRing, VectorSpace, codes, matrix

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "..", "..", "Vendor", "Whole", "Dec14", "TwistLadder", "TwistLadder.lean")
SRC = open(LEAN).read()
STOP = []
P2 = PolynomialRing(GF(2), "x")
X = P2.gen()

# The Lean models: n -> (R, b), field F_2[X]/(X^n + R(X)), trace = bit b.
MODELS = {3: (3, 0), 4: (3, 3), 5: (9, 0), 6: (3, 5), 7: (3, 0), 8: (29, 5), 9: (33, 0), 12: (83, 11)}


def stop(msg):
    STOP.append(msg)
    print("STOP:", msg)


class Model:
    """F_{2^n} on bit vectors, as in RH.TwistLadder.BinField: step = multiply by alpha."""

    def __init__(self, n, R, b):
        self.n, self.R, self.b = n, R, b
        self.q = 1 << n
        self.m = self.q - 1
        self.exp = [1]
        x = 1
        for _ in range(self.m):
            x = self.step(x)
            self.exp.append(x)
        order = self.exp.index(1, 1)
        self.primitive = order == self.m
        self.log = {self.exp[i]: i for i in range(self.m)}
        self.inv = [0] * self.q
        for z in range(1, self.q):
            self.inv[z] = self.exp[(self.m - self.log[z]) % self.m]
        self.chi = np.array([-1 if (z >> b) & 1 else 1 for z in range(self.q)], dtype=np.int64)

    def step(self, x):
        y = (x << 1) % self.q
        return y ^ (self.R if (x >> (self.n - 1)) & 1 else 0)

    def mul(self, a, c):
        if a == 0 or c == 0:
            return 0
        return self.exp[(self.log[a] + self.log[c]) % self.m]

    def pw(self, a, k):
        if a == 0:
            return 0 if k > 0 else 1
        return self.exp[(self.log[a] * k) % self.m]

    def abs_tr(self, z, n=None):
        n = self.n if n is None else n
        t, y = 0, z
        for _ in range(n):
            t ^= y
            y = self.mul(y, y)
        return t

    def rel_tr(self, z, n, k):
        t, y = 0, z
        for _ in range(k):
            t ^= y
            y = self.pw(y, 1 << n)
        return t

    def kloosterman(self, a):
        idx = np.array([self.inv[x] ^ self.mul(a, x) for x in range(self.q)], dtype=np.int64)
        return int(self.chi[idx].sum())

    def sage_field(self):
        Q = X ** self.n + sum(((self.R >> i) & 1) * X ** i for i in range(self.n))
        F = GF(self.q, "g", modulus=Q)
        g = F.gen()
        pows = [g ** i for i in range(self.n)]
        return F, Q, (lambda z: sum((pows[i] for i in range(self.n) if (z >> i) & 1), F(0)))


def lean_tables():
    tabs = {}
    for n in range(3, 9):
        m = re.search(r"theorem spectrum_%d .*?∀ p ∈ \(\[(.*?)\] : List" % n, SRC, re.S)
        pairs = re.findall(r"\((-?\d+), (\d+)\)", m.group(1))
        tabs[n] = sorted((int(s), int(c)) for s, c in pairs)
    return tabs


def lucas_v(t, q, k):
    a, b = 2, t
    for _ in range(k):
        a, b = b, t * b - q * a
    return a


print("=" * 100)
print("(A) the twist at n = 3..8: models, trace bit, DU, Walsh spectrum by direct summation")
print("=" * 100)
LT = lean_tables()
M = {}
SPEC = {}
for n in range(3, 9):
    R, b = MODELS[n]
    md = Model(n, R, b)
    M[n] = md
    q = md.q
    F, Q, emb = md.sage_field()
    ok_prim = md.primitive and Q.is_primitive()
    tr_ok = all(md.abs_tr(z) == ((z >> b) & 1) for z in range(q))
    sage_tr_ok = all(int(emb(z).trace()) == ((z >> b) & 1) for z in range(q))
    if not (ok_prim and tr_ok and sage_tr_ok):
        stop("n=%d model: primitive %s, trace bit %s, Sage trace %s" % (n, ok_prim, tr_ok, sage_tr_ok))
    # differential uniformity, every a != 0 and b
    inv = np.array(md.inv, dtype=np.int64)
    xs = np.arange(q, dtype=np.int64)
    du = 0
    du_dist = {}
    for a in range(1, q):
        d = inv[xs ^ a] ^ inv
        cnt = np.bincount(d, minlength=q)
        du = max(du, int(cnt.max()))
        for c in cnt:
            du_dist[int(c)] = du_dist.get(int(c), 0) + 1
    # Walsh spectrum, direct: W(u, v) = sum_x chi(u inv(x) + v x)
    mult = np.array([[md.mul(u, x) for x in range(q)] for u in range(q)], dtype=np.int64)
    W = np.zeros((q, q), dtype=np.int64)
    for u in range(1, q):
        uinv = mult[u][inv]
        W[u] = md.chi[uinv[None, :] ^ mult[:, :]].sum(axis=1)
    K = np.array([md.kloosterman(a) for a in range(q)], dtype=np.int64)
    wk_ok = all(W[u, v] == K[md.mul(u, v)] for u in range(1, q) for v in range(q))
    vals, cnts = np.unique(W[1:], return_counts=True)
    wdist = sorted((int(v), int(c)) for v, c in zip(vals, cnts))
    kvals, kcnts = np.unique(K, return_counts=True)
    kdist = sorted((int(v), int(c)) for v, c in zip(kvals, kcnts))
    SPEC[n] = (K, kdist)
    w_from_k = sorted((s, (q - 1) * c) for s, c in kdist)
    mx = int(np.abs(W[1:]).max())
    ab = all(abs(int(v)) in (0, 1 << ((n + 1) // 2)) for v in vals) and n % 2 == 1
    if not wk_ok:
        stop("n=%d: W(u,v) != K(uv)" % n)
    if wdist != w_from_k:
        stop("n=%d: Walsh distribution != (q-1) x Kloosterman counts" % n)
    if kdist != LT[n]:
        stop("n=%d: Kloosterman counts %s != Lean table %s" % (n, kdist, LT[n]))
    expect_du = 2 if n % 2 else 4
    if du != expect_du:
        stop("n=%d: DU %d != %d" % (n, du, expect_du))
    weil_ok = all((int(s) - 1) ** 2 <= 4 * q for s, _ in kdist)
    print("n=%d  R=%d (X^%d + R(X) primitive: %s)  trace = bit %d: %s/%s" % (n, R, n, ok_prim, b, tr_ok, sage_tr_ok))
    print("      DU = %d   (count distribution over (a!=0, b): %s)" % (du, dict(sorted(du_dist.items()))))
    print("      K(a) counts over a in F_q: %s   (= Lean spectrum_%d: %s)" % (kdist, n, kdist == LT[n]))
    print("      W(u,v), u != 0, direct: %s   (= (q-1) x K counts: %s; W(u,v) = K(uv) for all: %s)"
          % (wdist, wdist == w_from_k, wk_ok))
    print("      max|W| = %d   2^((n+1)/2) = %.4f   2*2^(n/2) = %.4f   1 + 2*2^(n/2) = %.4f   almost bent: %s"
          % (mx, 2 ** ((n + 1) / 2), 2 * 2 ** (n / 2), 1 + 2 * 2 ** (n / 2), ab))
    print("      nonlinearity 2^(n-1) - max|W|/2 = %d   (K-1)^2 <= 4q for all a: %s   sum K = %d   sum K^2 = %d (q^2 = %d)"
          % ((q >> 1) - mx // 2, weil_ok, int(K.sum()), int((K * K).sum()), q * q))

print()
print("=" * 100)
print("(B) #E_a(F_q), E_a: y^2 + xy = x^3 + a, against q + K(a)")
print("=" * 100)
for n in range(3, 9):
    md = M[n]
    q = md.q
    K = SPEC[n][0]
    F, Q, emb = md.sage_field()
    bad = 0
    hasse = True
    tvals = {}
    for a in range(1, q):
        E = EllipticCurve(F, [1, 0, 0, 0, emb(a)])
        N = int(E.cardinality())
        if N != q + int(K[a]):
            bad += 1
        t = q + 1 - N
        tvals[t] = tvals.get(t, 0) + 1
        if t * t > 4 * q:
            hasse = False
        if t != 1 - int(K[a]):
            bad += 1
    brute = "-"
    if n <= 6:
        sq = [md.mul(y, y) for y in range(q)]
        cube = [md.mul(md.mul(x, x), x) for x in range(q)]
        bb = 0
        for a in range(q):
            cnt = 1
            for x in range(q):
                rhs = cube[x] ^ a
                for y in range(q):
                    if sq[y] ^ md.mul(x, y) == rhs:
                        cnt += 1
            if cnt != q + int(K[a]):
                bb += 1
        brute = "all %d a (a = 0 included): %s" % (q, "match" if bb == 0 else "%d mismatches" % bb)
        if bb:
            stop("n=%d: brute-force count != q + K(a) for %d values" % (n, bb))
    if bad:
        stop("n=%d: Sage #E != q + K(a) or t != 1 - K(a) (%d)" % (n, bad))
    print("n=%d  Sage cardinality, a != 0: #E_a = q + K(a) for all %d: %s; t = q + 1 - #E = 1 - K(a): %s; Hasse: %s"
          % (n, q - 1, bad == 0, bad == 0, hasse))
    print("      brute force: %s;  traces t over a != 0: %s" % (brute, dict(sorted(tvals.items()))))

print()
print("=" * 100)
print("(C) the Lucas tower n = 3 -> 3k, k = 1..4; the trace tower")
print("=" * 100)
small = M[3]
K8 = [small.kloosterman(a) for a in range(8)]
ok_all = True
for k in range(1, 5):
    N = 3 * k
    big = M[N] if N in M else Model(N, *MODELS[N])
    c = big.m // 7
    # gamma = beta^(u c) must be a root of X^3 + X + 1 (the F_8 model) for the map alpha^j -> gamma^j to be a field map
    us = [u for u in range(1, 7) if math.gcd(u, 7) == 1 and
          (big.pw(big.exp[(u * c) % big.m], 3) ^ big.exp[(u * c) % big.m] ^ 1) == 0]
    e = us[0] * c
    tab = [0] * 8
    for j in range(7):
        tab[small.exp[j]] = big.exp[(j * e) % big.m]
    additive = all(tab[x ^ y] == tab[x] ^ tab[y] for x in range(8) for y in range(8))
    mult = all(tab[small.mul(x, y)] == big.mul(tab[x], tab[y]) for x in range(8) for y in range(8))
    rows = []
    for a in range(8):
        Kb = big.kloosterman(tab[a])
        pred = 1 - lucas_v(1 - K8[a], 8, k)
        rows.append((a, K8[a], Kb, pred))
        if a != 0 and Kb != pred:
            ok_all = False
            stop("Lucas tower fails: k=%d a=%d K_big=%d predicted %d" % (k, a, Kb, pred))
    print("k=%d  F_{2^%d} = F_2[X]/(X^%d + R), R=%d; F_8 -> F_{2^%d}: alpha^j -> beta^(%d j), table %s; ring map: %s %s"
          % (k, N, N, MODELS[N][0], N, e, tab, additive, mult))
    for a, k8, kb, pred in rows:
        print("      a=%d  K_8(a)=%3d  K_{8^%d}(a)=%6d  1 - V_%d(1 - K_8(a), 8)=%6d  %s"
              % (a, k8, k, kb, k, pred, "ok" if kb == pred else ("(a = 0: singular cubic)" if a == 0 else "FAIL")))
print("Lucas tower holds for every a != 0, k = 1..4:", ok_all)
# the angle form
for a in range(1, 8):
    t = 1 - K8[a]
    th = math.acos(t / (2 * math.sqrt(8)))
    for k in range(1, 5):
        pred = 1 - 2 * 8 ** (k / 2) * math.cos(k * th)
        if abs(pred - (1 - lucas_v(t, 8, k))) > 1e-9:
            stop("angle form fails a=%d k=%d" % (a, k))
print("angle form K_k = 1 - 2 q^(k/2) cos(k theta), theta = arccos((1 - K_1)/(2 sqrt 8)): checked to 1e-9 for a != 0")
# a = 0 control in more detail: E_0 is the nodal cubic y^2 + xy = x^3, #E_0(F_{q^k}) = q^k, so K = 0 at every level
# the trace tower Tr_{2^{nk}} = Tr_{2^n} o Tr_rel, all x in F_64 (n=3,k=2), F_512 (n=3,k=3), F_256 (n=4,k=2)
for (n, k) in [(3, 2), (3, 3), (4, 2), (2, 3)]:
    N = n * k
    big = M[N] if N in M else Model(N, *MODELS[N])
    good = all(big.abs_tr(x) == big.abs_tr(big.rel_tr(x, n, k), n) for x in range(big.q))
    inside = all(big.pw(big.rel_tr(x, n, k), 1 << n) == big.rel_tr(x, n, k) for x in range(big.q))
    if not (good and inside):
        stop("trace tower fails n=%d k=%d" % (n, k))
    print("trace tower n=%d k=%d (all %d x): Tr_%d = Tr_%d o Tr_rel: %s; Tr_rel lands in F_{2^%d}: %s"
          % (n, k, big.q, N, n, good, n, inside))

print()
print("=" * 100)
print("(D) Turyn one level up: RM(2,5) and its inversion twist on F_32")
print("=" * 100)
md5 = M[5]
RM = codes.ReedMullerCode(GF(2), 2, 5)
G0 = RM.generator_matrix()
# Build RM(2,5) directly on z in F_2^5 (bits of z): monomials of degree <= 2 in the 5 coordinate bits.
mons = [()] + [(i,) for i in range(5)] + [(i, j) for i in range(5) for j in range(i + 1, 5)]
G = matrix(GF(2), [[int(all((z >> i) & 1 for i in mon)) for z in range(32)] for mon in mons])
C = LinearCode(G)
print("C = RM(2,5) on bit vectors z in F_2^5 = F_32 (model X^5 + X^3 + 1): [%d, %d], same code as Sage's RM(2,5) up "
      "to coordinate order: weight distribution %s / Sage %s"
      % (C.length(), C.dimension(), C.weight_distribution(), LinearCode(G0).weight_distribution()))
perm = md5.inv  # pi(z) = z^-1, 0 -> 0
Gpi = matrix(GF(2), [[G[r, perm[z]] for z in range(32)] for r in range(G.nrows())])  # c o pi
Cpi = LinearCode(Gpi)
V32 = VectorSpace(GF(2), 32)
inter = V32.subspace(G.rows()).intersection(V32.subspace(Gpi.rows()))
iw = sorted(sum(1 for t in v if t) for v in inter)
print("pi(C) = {c o pi}: [32, %d], self-dual %s; C cap pi(C) has dimension %d, weights %s"
      % (Cpi.dimension(), Cpi.is_self_dual(), inter.dimension(), iw if len(iw) <= 64 else "(%d words)" % len(iw)))


def turyn(GA, GB):
    rows = []
    z = [0] * 32
    for r in GA.rows():
        r = list(r)
        rows.append(r + z + r)
        rows.append(z + r + r)
    for r in GB.rows():
        r = list(r)
        rows.append(r + r + r)
    return matrix(GF(2), rows)


def words_info(Gm):
    rows = [int("".join(str(int(t)) for t in r), 2) for r in Gm.rows()]
    return rows


def popcount(x):
    return bin(x).count("1")


def systematic(Gm, cols):
    """Row-reduce Gm so that the columns `cols` carry the identity; returns rows as ints (bit 95 - col)."""
    A = Gm.matrix_from_columns(cols)
    if A.rank() < Gm.nrows():
        return None
    Ainv = A.inverse()
    S = Ainv * Gm
    return [int("".join(str(int(t)) for t in r), 2) for r in S.rows()]


def enumerate_low(rows, wmax, nbits=96, cap_report=16):
    """All XORs of <= wmax of the rows (the messages of weight <= wmax on the information set). Returns
    {weight: set(words)} for weights <= cap_report."""
    k = len(rows)
    lo = np.array([r & ((1 << 64) - 1) for r in rows], dtype=np.uint64)
    hi = np.array([r >> 64 for r in rows], dtype=np.uint64)
    found = {}
    # suffix table: all subsets of size s2 (s2 = min(wmax, 3)), with their min index
    s2 = min(wmax, 3)
    suf = {}
    for s in range(1, s2 + 1):
        combs = np.array(list(itertools.combinations(range(k), s)), dtype=np.int64)
        L = np.zeros(len(combs), dtype=np.uint64)
        H = np.zeros(len(combs), dtype=np.uint64)
        for j in range(s):
            L ^= lo[combs[:, j]]
            H ^= hi[combs[:, j]]
        suf[s] = (combs[:, 0], L, H)

    def record(L, H):
        wt = np.bitwise_count(L).astype(np.int64) + np.bitwise_count(H).astype(np.int64)
        sel = np.nonzero(wt <= cap_report)[0]
        for i in sel:
            w = int(wt[i])
            found.setdefault(w, set()).add((int(H[i]) << 64) | int(L[i]))
    for s in range(1, s2 + 1):
        record(suf[s][1], suf[s][2])
    for p in range(1, wmax - s2 + 1):
        for pre in itertools.combinations(range(k), p):
            pl = np.uint64(0)
            ph = np.uint64(0)
            for j in pre:
                pl ^= lo[j]
                ph ^= hi[j]
            mins, L, H = suf[s2]
            start = int(np.searchsorted(mins, pre[-1], side="right"))
            record(L[start:] ^ pl, H[start:] ^ ph)
    return found


SAGE_LIMIT = 300


def _sage_mindist(rows, out):
    out.put(int(LinearCode(matrix(GF(2), rows)).minimum_distance()))


def study(name, GT, wmax, sample_sets, seed):
    T = LinearCode(GT)
    n_, k_ = T.length(), T.dimension()
    sd = T.is_self_dual()
    de = all(popcount(r) % 4 == 0 for r in words_info(GT)) and sd
    print("%s: [%d, %d], self-dual %s, doubly even %s" % (name, n_, k_, sd, de))
    # (1) Sage's own minimum distance (GAP method; Guava is not installed), in a child process with a time limit
    t1 = time.time()
    ctx = mp.get_context("fork")
    out = ctx.Queue()
    rows = [[int(t) for t in r] for r in GT.rows()]
    proc = ctx.Process(target=_sage_mindist, args=(rows, out))
    proc.start()
    proc.join(SAGE_LIMIT)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        print("   Sage minimum_distance() (GAP method): did not finish within %d s; stopped" % SAGE_LIMIT)
    else:
        print("   Sage minimum_distance() (GAP method): %s (%.1f s)" % (out.get(), time.time() - t1))
    # (2) two disjoint information sets covering all 96 coordinates
    rng = random.Random(seed)
    cols = list(range(96))
    # I1 = the pivot columns of the echelon form; for a self-dual code its complement I2 is an information set too
    I1 = list(GT.echelon_form().pivots())
    I2 = [c for c in range(96) if c not in I1]
    pair = (systematic(GT, I1), systematic(GT, I2))
    if pair[0] is None or pair[1] is None:
        stop("%s: the pivot columns and their complement are not both information sets" % name)
        return None
    t2 = time.time()
    found = {}
    for s in pair:
        f = enumerate_low(s, wmax)
        for w, ws in f.items():
            found.setdefault(w, set()).update(ws)
    exact_to = 2 * wmax + 1
    low = sorted((w, len(ws)) for w, ws in found.items() if w > 0)
    dmin = low[0][0] if low else None
    print("   two disjoint information sets, every message of weight <= %d on each (%.1f s): every codeword of "
          "weight <= %d is found." % (wmax, time.time() - t2, exact_to))
    print("   found, weight: count (exact for weight <= %d): %s" % (exact_to, low[:6]))
    if dmin is not None and dmin <= exact_to:
        print("   => minimum weight = %d exactly, with exactly %d words of that weight" % (dmin, low[0][1]))
    else:
        print("   => minimum weight >= %d (no word of weight <= %d); upper bound from words found: %s"
              % (exact_to + 1, exact_to, dmin))
    # (3) random information sets: low-weight words seen (counts are lower bounds)
    t3 = time.time()
    seen = {}
    for _ in range(sample_sets):
        rng.shuffle(cols)
        s = systematic(GT, sorted(cols[:48]))
        if s is None:
            continue
        f = enumerate_low(s, 2)
        for w, ws in f.items():
            seen.setdefault(w, set()).update(ws)
    for w, ws in found.items():
        seen.setdefault(w, set()).update(ws)
    lows = sorted((w, len(ws)) for w, ws in seen.items() if w > 0)[:5]
    print("   + %d random information sets, messages of weight <= 2 (%.1f s): distinct low-weight words seen "
          "(lower bounds on the counts): %s" % (sample_sets, time.time() - t3, lows))
    return dmin


GT = turyn(G, Gpi)
GC = turyn(G, G)
d_twist = study("T (twisted, x in pi(C))", GT, 8, 400, 1)
d_ctrl = study("control (untwisted, x in C)", GC, 4, 50, 2)
print("note: the control is C x C x C (a + x, b + x range over C, and a + b + x = (a + x) + (b + x) + x), so its "
      "minimum weight is d(C) = 8")
print("extremal bound at length 96 (doubly-even self-dual): d <= 4*floor(96/24) + 4 = 20; not claimed")

print()
print("STOP conditions hit: %d" % len(STOP))
for s_ in STOP:
    print("  ", s_)
print("wall time %.1f s" % (time.time() - T0))
