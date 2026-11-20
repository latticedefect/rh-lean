"""Quick test (not a receipt): the level join for the Hurwitz order over Q and the octahedral order over Q(sqrt2), and the
Hecke powers B_p(2^k) over Q through Eichler's trace formula.
T2  Hurwitz order (24 units, mod +-1 = A4, profile 1 + 3 + 8): orbits on P^1(F_p), odd p < 300, through the reduction
    i -> [[0,1],[-1,0]], j -> [[x,y],[y,-x]], x^2 + y^2 = -1 mod p; against
    h = (1/12)[(p+1) + 3(1 + chi_-4(p)) + 8(1 + chi_-3(p))] and against Sage's BrandtModule(2, p).dimension().
T3  octahedral order over F = Q(sqrt2) (the 24 Hurwitz units and the 24 (+-a +-b)/sqrt2, a != b in {1,i,j,k}; mod +-1 = S4,
    profile 1 + 9 + 8 + 6): orbits on P^1(Z[sqrt2]/P) for the primes P of norm <= 300 (P = (sqrt2) through O/(sqrt2)O itself);
    against h = (1/24)[(N+1) + 9(1 + chi4) + 8(1 + chi3) + 6(1 + chi8)], chi4, chi3, chi8 from the factorisation of P in
    F(i), F(sqrt-3), F(sqrt-2) = Q(zeta8). No independent class count over Q(sqrt2) here.
T4  over Q, levels p = 11, 23, 37, 59, 101: tr B_p(2^k), k = 1..8, Sage against Tr B_p(m) = sum_{s^2 <= 4m} H_p(4m - s^2) with
    H_p(0) = (p-1)/24, H_p(N) = sum_{O containing O_{-N}, disc d} (1/2)(1 - {O/p}) h(d)/u(d) (latch_levels/NOTES.md); the
    orders by field and conductor; the class numbers h(4^j d0) of the orders of conductor 2^j.
Run (repository root): sage -python intake/raw/plans_2026-11-20/level_join/scratch/towers.py
"""
import time
from fractions import Fraction
from itertools import product
from sage.all import (QQ, ZZ, GF, QuadraticField, QuaternionAlgebra, PolynomialRing, matrix, prime_range, BrandtModule,
                      kronecker_symbol, pari, fundamental_discriminant, isqrt, identity_matrix)

T0 = time.time()


def order_pm(u):
    v = u; n = 1
    while v != 1 and v != -1:
        v = v * u; n += 1
    return n


def reps_pm(units):
    out = []
    for u in units:
        if -u not in out:
            out.append(u)
    return out


def orbit_count(k, mats):
    """orbits and fixed points of a list of 2x2 matrices over k on P^1(k) (direct)."""
    pts = [(e, k(1)) for e in k] + [(k(1), k(0))]
    idx = {p: n for n, p in enumerate(pts)}
    def act(m, p):
        a = m[0] * p[0] + m[1] * p[1]; b = m[2] * p[0] + m[3] * p[1]
        return idx[(a / b, k(1))] if b != 0 else idx[(k(1), k(0))]
    parent = list(range(len(pts)))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    fix = []
    for m in mats:
        f = 0
        for n, p in enumerate(pts):
            t = act(m, p)
            f += (t == n)
            ra, rb = find(n), find(t)
            if ra != rb:
                parent[ra] = rb
        fix.append(f)
    return len(set(find(n) for n in range(len(pts)))), fix


# 2x2 matrices as tuples (a, b, c, d): Sage's matrix() over a degree-2 residue field multiplied wrongly in a first run
mul = lambda m, n: (m[0] * n[0] + m[1] * n[2], m[0] * n[1] + m[1] * n[3], m[2] * n[0] + m[3] * n[2], m[2] * n[1] + m[3] * n[3])
add = lambda m, n: tuple(a + b for a, b in zip(m, n))
sc = lambda c, m: tuple(c * a for a in m)
det = lambda m: m[0] * m[3] - m[1] * m[2]


def red(k, u, I2, Mi, Mj, Mk):
    a, b, c, d = u.coefficient_tuple()
    return add(add(sc(k(a), I2), sc(k(b), Mi)), add(sc(k(c), Mj), sc(k(d), Mk)))


def splitting(k):
    for x in k:
        t = -1 - x * x
        if t.is_square():
            y = t.sqrt()
            I2 = (k(1), k(0), k(0), k(1)); Mi = (k(0), k(1), k(-1), k(0)); Mj = (x, y, y, -x)
            assert mul(Mi, Mi) == sc(k(-1), I2) and mul(Mj, Mj) == sc(k(-1), I2)
            assert add(mul(Mi, Mj), mul(Mj, Mi)) == sc(k(0), I2)
            return I2, Mi, Mj, mul(Mi, Mj)
    raise RuntimeError


def profile_str(ords, fix, classes):
    prof = {}
    for o, f in zip(ords, fix):
        o = classes[o]
        prof[(o, f)] = prof.get((o, f), 0) + 1
    return " ".join(f"{o}:{n}x{f}" for (o, f), n in sorted(prof.items()))


# ------------------------------------------------------------------ T2
print("== T2 Hurwitz order over Q: orbits of A4 on P^1(F_p), odd p < 300")
B = QuaternionAlgebra(QQ, -1, -1); i, j, kq = B.gens()
H = set()
for e in [B(1), i, j, kq]:
    H.add(e); H.add(-e)
for sg in product([1, -1], repeat=4):
    H.add((sg[0] + sg[1] * i + sg[2] * j + sg[3] * kq) / 2)
H = sorted(H, key=str); assert len(H) == 24 and all(u.reduced_norm() == 1 for u in H)
HR = reps_pm(H); HORD = [order_pm(u) for u in HR]
assert len(HR) == 12
cls4 = {1: 1, 2: 2, 3: 3}
nag = 0; nall = 0; badT2 = []
for p in map(int, prime_range(3, 300)):
    k = GF(p); I2, Mi, Mj, Mk = splitting(k)
    mats = [red(k, u, I2, Mi, Mj, Mk) for u in HR]
    assert all(det(m) == 1 for m in mats)
    assert all(red(k, u * v, I2, Mi, Mj, Mk) == mul(mats[a], mats[b]) for a, u in enumerate(HR) for b, v in enumerate(HR))
    orb, fix = orbit_count(k, mats)
    c4 = int(kronecker_symbol(-4, p)); c3 = int(kronecker_symbol(-3, p))
    pred = Fraction((p + 1) + 3 * (1 + c4) + 8 * (1 + c3), 12)
    burn = Fraction(sum(fix), 12)
    dimB = int(BrandtModule(2, p).dimension())
    ok = orb == burn == pred == dimB
    nall += 1; nag += ok
    if not ok:
        badT2.append(p)
    if p < 60 or not ok:
        print(f"p {p:3d} | chi-4 {c4:+d} chi-3 {c3:+d} | orbits {orb:3d} | Burnside {burn} | {profile_str(HORD, fix, cls4)} | "
              f"Brandt(2,p) dim {dimB:3d} | predicted {pred} | {ok}")
print(f"T2: {nall} odd primes p < 300; orbits = Burnside = formula = BrandtModule(2,p).dimension() at {nag}; failures {badT2}")

# ------------------------------------------------------------------ T3
print("\n== T3 octahedral order over Q(sqrt2): orbits of S4 on P^1(Z[sqrt2]/P), N(P) <= 300")
F = QuadraticField(2, 'r'); r = F.gen()
BF = QuaternionAlgebra(F, -1, -1); fi, fj, fk = BF.gens(); E = [BF(1), fi, fj, fk]
Oc = set()
for e in E:
    Oc.add(e); Oc.add(-e)
for sg in product([1, -1], repeat=4):
    Oc.add((sg[0] * E[0] + sg[1] * fi + sg[2] * fj + sg[3] * fk) / 2)
for a in range(4):
    for b in range(a + 1, 4):
        for s1, s2 in product([1, -1], repeat=2):
            Oc.add((s1 * E[a] + s2 * E[b]) / r)
Oc = sorted(Oc, key=str)
assert len(Oc) == 48 and all(u.reduced_norm() == 1 for u in Oc)
Ocs = set(Oc)
assert all(u * v in Ocs for u in Oc for v in Oc), "not closed"
OR = reps_pm(Oc); OORD = [order_pm(u) for u in OR]
assert len(OR) == 24
from collections import Counter
print("orders mod +-1 of the 24:", dict(sorted(Counter(OORD).items())))
cls8 = {1: 1, 2: 2, 3: 3, 4: 4}
RF = PolynomialRing(F, 'x'); X = RF.gen()
EXT = {4: F.extension(X ** 2 + 1, 'b4'), 3: F.extension(X ** 2 + X + 1, 'b3'), 8: F.extension(X ** 2 + 2, 'b8')}


def symbol(L, P):
    fac = L.ideal(P.gens()).factor()
    if len(fac) == 2:
        return 1
    (Q, e), = fac
    return 0 if e == 2 else -1


def kco2(c):
    a, b = F(c).vector(); return [a, b]


def coords2(q):
    out = []
    for c in q.coefficient_tuple():
        out += kco2(c)
    from sage.all import vector
    return vector(QQ, out)


def elt2(v):
    return sum((v[2 * t] + v[2 * t + 1] * r) * E[t] for t in range(4))


def hnfQ(M):
    M = matrix(QQ, M); d = M.denominator()
    return matrix(QQ, (d * M).change_ring(ZZ).hermite_form(include_zero_rows=False)) / d


def count_ramified():
    """P = (sqrt2), k = F_2: the three lines of P^1(F_2) as the classes x mod sqrt2*O, x not in sqrt2*O, x^2 in sqrt2*O."""
    MO = hnfQ([coords2(u) for u in Oc]); assert MO.nrows() == 8
    MP = hnfQ([coords2(r * elt2(b)) for b in MO.rows()])
    MPinv = MP.inverse(); MOinv = MO.inverse()
    inP = lambda q: all(c in ZZ for c in coords2(q) * MPinv)
    elts = [elt2((matrix(QQ, [cf]) * MO).row(0)) for cf in product(range(2), repeat=8)]
    reps = []
    for x in elts:
        if not any(inP(x - y) for y in reps):
            reps.append(x)
    assert len(reps) == 16, len(reps)          # O / sqrt2 O = M_2(F_2)
    nil = [x for x in reps if not inP(x) and inP(x * x)]
    assert len(nil) == 3, len(nil)
    def which(y):
        return next(n for n, x in enumerate(nil) if inP(x - y))
    fix = []
    parent = [0, 1, 2]
    for u in OR:
        f = 0
        for n, x in enumerate(nil):
            t = which(u * x * u ** -1)
            f += (t == n)
            a_, b_ = n, t
            while parent[a_] != a_: a_ = parent[a_]
            while parent[b_] != b_: b_ = parent[b_]
            if a_ != b_: parent[a_] = b_
        fix.append(f)
    def fd(a_):
        while parent[a_] != a_: a_ = parent[a_]
        return a_
    return 2, len(set(fd(n) for n in range(3))), fix


nag = 0; nall = 0; badT3 = []
for l in prime_range(2, 300):
    for P in F.primes_above(l):
        N = int(P.norm())
        if N > 300:
            continue
        c4, c3, c8 = symbol(EXT[4], P), symbol(EXT[3], P), symbol(EXT[8], P)
        if l == 2:
            q, orb, fix = count_ramified()
        else:
            k = P.residue_field(); I2, Mi, Mj, Mk = splitting(k)
            mats = [red(k, u, I2, Mi, Mj, Mk) for u in OR]
            assert all(det(m) == 1 for m in mats)
            assert all(red(k, u * v, I2, Mi, Mj, Mk) == mul(mats[a], mats[b]) for a, u in enumerate(OR) for b, v in enumerate(OR))
            orb, fix = orbit_count(k, mats); q = k.order()
        assert q == N
        pred = Fraction((N + 1) + 9 * (1 + c4) + 8 * (1 + c3) + 6 * (1 + c8), 24)
        burn = Fraction(sum(fix), 24)
        ok = orb == burn == pred
        nall += 1; nag += ok
        if not ok:
            badT3.append((l, N))
        print(f"l {l:3d} N {N:3d} | chi4 {c4:+d} chi3 {c3:+d} chi8 {c8:+d} | orbits {orb:3d} | Burnside {burn} | "
              f"{profile_str(OORD, fix, cls8)} | predicted {pred} | {ok} | h - (N+1)/24 = {pred - Fraction(N + 1, 24)}")
print(f"T3: {nall} primes of Z[sqrt2] with norm <= 300; orbits = Burnside = formula at {nag}; failures {badT3}")

# ------------------------------------------------------------------ T4
print("\n== T4 Hecke powers over Q: tr B_p(2^k), k = 1..8, Sage against Eichler's trace formula")


def orders(Nn):
    out = []; f = 1
    while f * f <= Nn:
        if Nn % (f * f) == 0:
            d = -Nn // (f * f)
            if d % 4 in (0, 1):
                out.append(d)
        f += 1
    return out


def u_(d):
    return 3 if d == -3 else (2 if d == -4 else 1)


def hcl(d):
    return int(pari(d).qfbclassno())


def coin(d, p):
    d0 = fundamental_discriminant(d); cond = isqrt(d // d0)
    return 1 if cond % p == 0 else kronecker_symbol(d, p)


def Hp(Nn, p):
    if Nn == 0:
        return QQ(p - 1) / 24
    return sum(QQ(1) / 2 * (1 - coin(d, p)) * QQ(hcl(d)) / u_(d) for d in orders(Nn))


def trace_formula(p, m):
    tot = 0; s = 0
    while s * s <= 4 * m:
        tot += (1 if s == 0 else 2) * Hp(4 * m - s * s, p); s += 1
    return tot


LEVELS = [11, 23, 37, 59, 101]
nag = 0; nall = 0
for p in LEVELS:
    M = BrandtModule(p)
    row = []
    for kk in range(1, 9):
        m = 2 ** kk
        a = M.hecke_matrix(m).trace(); b = trace_formula(p, m)
        nall += 1; nag += (a == b)
        row.append(f"{a}" + ("" if a == b else f"(formula {b})"))
    print(f"p {p:3d} dim {M.dimension():2d} | tr B_p(2^k), k = 1..8: {' '.join(row)}")
print(f"T4: {nall} traces; Sage = trace formula at {nag}")

print("\norders O containing a root of x^2 - s x + 2^k (disc s^2 - 2^(k+2)), by field d0 and conductor c, with h(O) and the "
      "number of (s, O) with that (d0, c) [s counted with sign]:")
for kk in range(1, 9):
    m = 2 ** kk
    tab = {}
    s = -isqrt(4 * m)
    while s * s <= 4 * m:
        Nn = 4 * m - s * s
        if Nn > 0:
            for d in orders(Nn):
                d0 = fundamental_discriminant(d); c = isqrt(d // d0)
                tab.setdefault((d0, c), [hcl(d), 0]); tab[(d0, c)][1] += 1
        s += 1
    byfield = {}
    for (d0, c), (h, n) in sorted(tab.items(), key=lambda t: (-t[0][0], t[0][1])):
        byfield.setdefault(d0, []).append(f"c{c}:h{h}x{n}")
    print(f"k {kk} (m = {m}): " + "; ".join(f"Q(sqrt{d0}) " + " ".join(v) for d0, v in byfield.items()))

print("\nthe tower of orders of conductor 2^j in a fixed field: h(4^j d0), j = 0..8, and the ratio to h(d0)")
for d0 in [-3, -4, -7, -8, -15, -20, -23, -24, -31, -39]:
    hs = [hcl(d0 * 4 ** jj) for jj in range(9)]
    chi2 = int(kronecker_symbol(d0, 2))
    pred = [hs[0]] + [Fraction(hs[0] * 2 ** (jj - 1) * (2 - chi2), 1) / (u_(d0)) for jj in range(1, 9)]
    print(f"d0 {d0:4d} (2 {'splits' if chi2 == 1 else 'is inert' if chi2 == -1 else 'ramifies'}, u = {u_(d0)}): h = {hs};"
          f" h(d0) 2^(j-1) (2 - chi(2)) / u = {[str(x) for x in pred]}; agree {[int(a) == b for a, b in zip(hs, pred)].count(True)}/9")
print(f"elapsed {time.time() - T0:.0f} s")
