"""Quick test (not a receipt): classes of Eichler orders of the icosian ring at the primes of Z[phi], against Burnside.
Claim: h(P) = (1/60)[(N+1) + 15(1+chi4) + 20(1+chi3) + 24(1+chi5)], chi_k(P) = +1 / -1 / 0 as P splits / is inert / ramifies
in F(i), F(sqrt-3), Q(zeta5) over F = Q(sqrt5).
Three counts per level P:
  A  orbits of the 120 icosians on P^1(k), k = Z[phi]/P, through an explicit reduction I -> M_2(k) (odd P: i -> [[0,1],[-1,0]],
     j -> [[x,y],[y,-x]], x^2 + y^2 = -1); for P = (2) through I/2I itself (nonzero x with x^2 in 2I, up to (Z[phi]/2)^*,
     the lines of P^1(F_4)), no matrices;
  A' Burnside from the fixed points of each unit, grouped by its order modulo +-1 (the profile is read off, not assumed);
  B  the right ideal classes of O = I cap pi I pi^-1, nrd(pi) = a totally positive generator of P, by (2)-neighbours (by
     (3)-neighbours when P = (2)), with the mass check sum 1/e = (N+1)/60 (compute/sage/icosian_167/ic_core, imported unchanged).
The symbols chi_k are computed from the factorisation of P in the three relative quadratic extensions (Sage), not from the units.
Run (repository root): sage -python intake/raw/plans_2026-11-20/level_join/scratch/icosian_levels.py
"""
import os, sys, time
from multiprocessing import Pool
from fractions import Fraction

ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'icosian_167'))
from ic_core import (K, phi, A, qi, qj, qk, icosian_units, coords, hnf, is_order, Ideal, intersect, is_sub, elt, invariant,
                     equivalent, left_order_units, PrimeData, neighbours, qfmin_vecs, kvec, Rmat)
from sage.all import QQ, ZZ, RR, matrix, prime_range, PolynomialRing, GF

TINV = 6   # class invariant bound (buckets only; equivalence is the exact test); icosian_latch used 40 for h up to 1102
SEVEN = [47, 67, 97, 127, 167, 227, 257]
NMAX = 300
UNITS = icosian_units()


def fmt(c):
    a, b = K(c).vector()  # c = a + b sqrt5
    x, y = a - b, 2 * b   # c = x + y phi
    return f"{x}{'+' if y >= 0 else '-'}{abs(y)}phi"


def totally_positive_gen(P):
    g = P.gens_reduced()[0]
    for e in [1, -1, phi, -phi]:
        h = K(g * e)
        if all(s(h) > 0 for s in K.embeddings(RR)):
            # balance the two embeddings (times phi^(2k), a totally positive unit) so the short-vector search stays small
            return min((K(h * phi ** (2 * kk)) for kk in range(-12, 13)), key=lambda z: z.trace())
    raise RuntimeError


# ---------- the symbols, from the relative extensions ----------
R = PolynomialRing(K, 'x'); X = R.gen()
EXT = {4: K.extension(X ** 2 + 1, 'a4'), 3: K.extension(X ** 2 + X + 1, 'a3'), 5: K.extension(X ** 2 - phi * X + 1, 'a5')}


def symbol(L, P):
    fac = L.ideal(P.gens()).factor()
    if len(fac) == 2:
        return 1
    (Q, e), = fac
    return 0 if e == 2 else -1


# ---------- A: orbits through an explicit reduction ----------
def order_pm(u):
    v = u; n = 1
    while v != 1 and v != -1:
        v = v * u; n += 1
    return n


ORD = [order_pm(u) for u in UNITS]
REPS = []  # one unit per +-1 pair
for u in UNITS:
    if -u not in REPS:
        REPS.append(u)
assert len(REPS) == 60


def count_A_odd(P):
    k = P.residue_field()
    red = lambda c: k(c)
    q = int(k.order())
    x = y = None
    for x0 in k:
        t = -1 - x0 * x0
        if t.is_square():
            x, y = x0, t.sqrt(); break
    # 2x2 matrices as tuples (a, b, c, d) over k (Sage's matrix() over a degree-2 residue field multiplied wrongly here)
    mul = lambda m, n: (m[0] * n[0] + m[1] * n[2], m[0] * n[1] + m[1] * n[3], m[2] * n[0] + m[3] * n[2], m[2] * n[1] + m[3] * n[3])
    add = lambda m, n: tuple(a + b for a, b in zip(m, n))
    sc = lambda c, m: tuple(c * a for a in m)
    I2 = (k(1), k(0), k(0), k(1)); Mi = (k(0), k(1), k(-1), k(0)); Mj = (x, y, y, -x); Mk = mul(Mi, Mj)
    assert mul(Mi, Mi) == sc(k(-1), I2) and mul(Mj, Mj) == sc(k(-1), I2) and add(mul(Mi, Mj), mul(Mj, Mi)) == sc(k(0), I2)
    def M(u):
        a, b, c, d = u.coefficient_tuple()
        return add(add(sc(red(a), I2), sc(red(b), Mi)), add(sc(red(c), Mj), sc(red(d), Mk)))
    mats = {u: M(u) for u in REPS}
    # homomorphism and det checks on a sample
    for u in REPS[:12]:
        for v in REPS[:12]:
            assert M(u * v) == mul(mats[u], mats[v])
    for u in REPS:
        m = mats[u]; assert m[0] * m[3] - m[1] * m[2] == 1
    pts = [(e, k(1)) for e in k] + [(k(1), k(0))]
    idx = {p: n for n, p in enumerate(pts)}
    def act(m, p):
        v0 = m[0] * p[0] + m[1] * p[1]; v1 = m[2] * p[0] + m[3] * p[1]
        return idx[(v0 / v1, k(1))] if v1 != 0 else idx[(k(1), k(0))]
    # fixed points per unit: the roots of c z^2 + (d - a) z - b (and infinity iff c = 0); also directly when q is small
    fix = {}
    for u in REPS:
        a_, b_, c_, d_ = mats[u]
        if c_ != 0:
            D = (d_ - a_) ** 2 + 4 * b_ * c_
            nf = 1 if D == 0 else (2 if D.is_square() else 0)
        else:
            nf = 1 + (1 if d_ != a_ else (q if b_ == 0 else 0))
        if q <= NMAX:
            nd = sum(1 for n, p in enumerate(pts) if act(mats[u], p) == n)
            assert nd == nf, (u, nd, nf)
        fix[u] = int(nf)
    # orbits: union-find under all 60 when q is small, under a generating pair otherwise
    gens = [mats[u] for u in REPS] if q <= NMAX else gen_pair(mats, mul)
    parent = list(range(len(pts)))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for m in gens:
        for n, p in enumerate(pts):
            ra, rb = find(n), find(act(m, p))
            if ra != rb:
                parent[ra] = rb
    orbits = len(set(find(n) for n in range(len(pts))))
    return q, orbits, fix


def gen_pair(mats, mul):
    """an element of order 5 and one of order 3 (mod +-1) whose generated group has 120 elements (closure)."""
    keys = list(mats)
    g5 = next(u for u in keys if ORD[UNITS.index(u)] == 5)
    for u in keys:
        if ORD[UNITS.index(u)] == 3:
            gs = [mats[g5], mats[u]]
            seen = {gs[0], gs[1]}; frontier = list(seen)
            while frontier:
                nxt = []
                for m in frontier:
                    for g in gs:
                        w = mul(m, g)
                        if w not in seen:
                            seen.add(w); nxt.append(w)
                frontier = nxt
            if len(seen) == 120:
                return gs
    raise RuntimeError


def count_A_two():
    """P = (2): the lines of P^1(F_4) as the nonzero x in I/2I with x^2 in 2I, up to (Z[phi]/2)^* = {1, phi, phi^2}."""
    MI = hnf(matrix(QQ, [coords(u) for u in UNITS]))
    MIinv = MI.inverse()
    from itertools import product
    def cl(v):  # class mod 2I of an element given in I-coordinates
        return tuple(int(c) % 2 for c in v)
    def icoord(q):
        v = coords(q) * MIinv
        assert all(c in ZZ for c in v)
        return v
    nil = []
    for cf in product(range(2), repeat=8):
        if not any(cf):
            continue
        xq = elt((matrix(QQ, [cf]) * MI).row(0))
        sq = icoord(xq * xq)
        if all(c % 2 == 0 for c in sq):
            nil.append(cf)
    assert len(nil) == 15, len(nil)
    nilset = set(nil)
    def lift(cf):
        return elt((matrix(QQ, [cf]) * MI).row(0))
    lines = {}
    for cf in nil:
        x = lift(cf)
        L = frozenset(cl(icoord(s * x)) for s in [K(1), phi, phi ** 2])
        assert L <= nilset
        lines[cf] = L
    LS = sorted(set(lines.values()), key=lambda s: sorted(s))
    assert len(LS) == 5
    lid = {L: n for n, L in enumerate(LS)}
    def act(u, n):
        cf = sorted(LS[n])[0]
        y = u * lift(cf) * u ** -1
        return lid[lines[cl(icoord(y))]]
    fix = {u: sum(1 for n in range(5) if act(u, n) == n) for u in REPS}
    parent = list(range(5))
    def find(a):
        while parent[a] != a:
            a = parent[a]
        return a
    for u in REPS:
        for n in range(5):
            ra, rb = find(n), find(act(u, n))
            if ra != rb:
                parent[ra] = rb
    return 4, len(set(find(n) for n in range(5))), fix


# ---------- B: right ideal classes of the Eichler order ----------
def classes_B(args):
    l, nu_xy, Pnorm = args
    t0 = time.time()
    nu = K(nu_xy[0]) + K(nu_xy[1]) * phi
    MI = hnf(matrix(QQ, [coords(u) for u in UNITS]))
    I = Ideal(MI, 1)
    pi = None
    if l in SEVEN and Pnorm == l * l:
        # as icosian_latch.py: pi = a + b i + c j + d k, integers, b + c + d = 0, a^2 + b^2 + c^2 + d^2 = l
        rr = int(l ** 0.5) + 1
        cands = sorted([(a, b, c, -b - c) for a in range(0, rr) for b in range(-rr, rr + 1) for c in range(-rr, rr + 1)
                        if a * a + b * b + c * c + (b + c) ** 2 == l], key=lambda t: (-t[0], t))
        a, b, c, d = cands[0]
        pi = A(a) + b * qi + c * qj + d * qk
    else:
        Nnu = ZZ(K(nu).norm())
        G = Nnu * I.gram(1 / nu)          # Nnu * 2 Tr(nrd(x)/nu), integral; nrd(x) = nu  <=>  value 4 Nnu
        V = qfmin_vecs(G, 4 * Nnu)
        for r in V.rows():
            cand = elt((matrix(QQ, [list(r)]) * MI).row(0))
            if K(cand.reduced_norm()) == nu:
                pi = cand; break
    assert pi is not None
    Mconj = hnf(matrix(QQ, [coords(pi * elt(rr) * pi ** -1) for rr in MI.rows()]))
    MO = intersect(MI, Mconj)
    assert is_order(MO)
    index = abs(MO.det() / MI.det())
    assert index == Pnorm, (index, Pnorm)
    O = Ideal(MO, 1)
    Pd = PrimeData(O, 3, 3, True) if Pnorm == 4 else PrimeData(O, 2, 2, True)
    classes, bucket = [O], {}
    bucket.setdefault(invariant(O, TINV), []).append(0)
    i = 0
    while i < len(classes):
        for J in neighbours(classes[i], Pd):
            inv = invariant(J, TINV)
            hit = next((cc for cc in bucket.get(inv, []) if equivalent(classes[cc], J)), None)
            if hit is None:
                classes.append(J); bucket.setdefault(inv, []).append(len(classes) - 1)
        i += 1
    e = [left_order_units(J) // 2 for J in classes]
    mass = sum(QQ(1) / x for x in e)
    return dict(h=len(classes), mass_ok=bool(mass == QQ(Pnorm + 1) / 60), e=sorted(e), secs=time.time() - t0)


def levels():
    out = []
    for l in prime_range(2, NMAX + 1):
        for P in K.primes_above(l):
            if P.norm() <= NMAX:
                out.append((l, P))
    for l in SEVEN:
        out.append((l, K.primes_above(l)[0]))
    return out


if __name__ == '__main__':
    T0 = time.time()
    LV = levels()
    jobs = []
    for l, P in LV:
        nu = totally_positive_gen(P)
        x, y = [QQ(t) for t in (lambda a, b: (a - b, 2 * b))(*K(nu).vector())]
        jobs.append((l, (x, y), int(P.norm())))
    # B at every level of norm <= 300 and at the first two of the seven (the other five: icosian_latch.out)
    jobsB = [j for j in jobs if j[2] <= NMAX or j[0] in (47, 67)]
    resB = []
    for j in jobsB:
        resB.append(classes_B(j)); print(f"B at l {j[0]} N {j[2]}: h {resB[-1]['h']}, {resB[-1]['secs']:.1f} s", flush=True)
    resB = resB   # serial (a Pool's result pickling crashed in cypari2)
    B = {(j[0], j[1]): r for j, r in zip(jobsB, resB)}
    LATCH = {47: 38, 67: 76, 97: 158, 127: 270, 167: 466, 227: 860, 257: 1102}
    print("P (l; generator nu, totally positive) | N | chi4 chi3 chi5 | h_A orbits | h_A' Burnside | profile of fixed points"
          " (order mod +-1: count x fixed) | h_B classes (mass check) | h predicted | agree")
    nagree = 0; nall = 0; bad = []
    for (l, P), (_, nuxy, N) in zip(LV, jobs):
        c4, c3, c5 = symbol(EXT[4], P), symbol(EXT[3], P), symbol(EXT[5], P)
        if l == 2:
            q, orb, fix = count_A_two()
        else:
            q, orb, fix = count_A_odd(P)
        assert q == N
        prof = {}
        for u in REPS:
            o = ORD[UNITS.index(u)]
            prof.setdefault((o, fix[u]), 0); prof[(o, fix[u])] += 1
        burn = Fraction(sum(fix.values()), 60)
        pred = Fraction((N + 1) + 15 * (1 + c4) + 20 * (1 + c3) + 24 * (1 + c5), 60)
        rb = B.get((l, nuxy))
        hB = f"{rb['h']} ({'ok' if rb['mass_ok'] else 'MASS FAIL'})" if rb else f"{LATCH[l]} (icosian_latch.out)"
        hBv = rb['h'] if rb else LATCH[l]
        ok = (orb == burn == pred == hBv)
        nall += 1; nagree += ok
        if not ok:
            bad.append(l)
        profs = " ".join(f"{o}:{n}x{f}" for (o, f), n in sorted(prof.items()))
        print(f"l {l:3d} nu {fmt(K(nuxy[0]) + K(nuxy[1]) * phi):>9s} | N {N:6d} | {c4:+d} {c3:+d} {c5:+d} | {orb:5d} | "
              f"{str(burn):>5s} | {profs:34s} | {hB:>22s} | {str(pred):>5s} | {ok} | h - (N+1)/60 = {pred - Fraction(N + 1, 60)}",
              flush=True)
    print(f"levels: {nall}, all four counts agree at {nagree}; disagreements at l = {bad}")
    print(f"elapsed {time.time() - T0:.0f} s")
