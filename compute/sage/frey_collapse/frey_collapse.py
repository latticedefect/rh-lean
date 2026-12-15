# frey_collapse (2026-12-14). Tom: "so its like a inversion twist", "Yes, build it".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_frey_collapse/RUN.md):
#   QUESTION: For the abc triples 1+8=9, 5+27=32, 3+125=128, 1+2*3^7=5^4*7, 1+48=49, 1+63=64, 1+80=81,
#   1+242=243, 32+49=81, 2+3^10*109=23^5, at each odd prime p | ABC: is the Frey curve y^2 = x(x-A)(x+B) mod p a node
#   of the split/non-split type that RH.FreyCollapse predicts (split iff eps = (c/p) = 1, c = freyC), with
#   #E_ns(F_{p^k}) = p^k - eps^k for k = 1, 2, 3, with Sage's a_p = eps and conductor exponent 1? Does the Cayley map
#   u = (t - s)/(t + s) carry the chord-tangent law to multiplication, -P to u^{-1}, with x = 4c/(u + 1/u - 2)
#   (split, over F_p), and into mu_{p+1} of F_{p^2} (non-split)? At the first good odd primes: a_p = p + 1 - #E(F_p),
#   |a_p| <= 2 sqrt(p), and Delta != 0 mod p.
#   HYPOTHESIS: all of the above hold at every (triple, p) tested.
#   REFUTES (a Lean statement contradicted, stop): any bad p with Delta != 0 mod p, c4 = 0 mod p, a count
#   #E_ns(F_{p^k}) != p^k - eps^k, Sage split/non-split disagreeing with eps, Sage a_p != eps, conductor exponent != 1,
#   the casewise c != the uniform formula (B-A)(2A+B)(A+2B)/(2(A^2+AB+B^2)), a pair (P, Q) with u(P+Q) != u(P)u(Q),
#   u(-P) != u(P)^{-1} or x != 4c/(u+1/u-2), a non-split image outside mu_{p+1}; at a good p, |a_p| > 2 sqrt(p) or a
#   brute-force count disagreeing with Sage's a_p.
#   NODES: (none)
# Run: sage -python compute/sage/frey_collapse/frey_collapse.py > compute/receipts/2026-12-14_frey_collapse/log.txt
import time

from sage.all import GF, QQ, ZZ, EllipticCurve, Integer, kronecker_symbol, prime_divisors, sqrt

T0 = time.time()
TRIPLES = [
    (1, 8), (5, 27), (3, 125), (1, 2 * 3**7), (1, 48), (1, 63), (1, 80), (1, 242), (32, 49),
    (2, 3**10 * 109),
]
GOOD_PER_TRIPLE = 6
MAX_BRUTE = 2 * 10**6  # largest field size counted by brute force
fails = []


def fail(msg):
    fails.append(msg)
    print("  FAIL:", msg)


def frey_c(a, b):
    """freyC of the Lean file: b if a = 0, -a if b = 0, a otherwise (a + b = 0)."""
    if a == 0:
        return b
    if b == 0:
        return -a
    return a


def frey_r(a, b):
    """freyR: the double root."""
    return 0 if (a == 0 or b == 0) else a


def count_affine(F, A, B):
    """#{(x, y) in F^2 : y^2 = x(x - A)(x + B)}, by the square test on each x."""
    n = 0
    for x in F:
        f = x * (x - A) * (x + B)
        if f == 0:
            n += 1
        elif f.is_square():
            n += 2
    return n


def mathlib_add(P, Q, c):
    """Mathlib's chord-tangent addition on y^2 = x^3 + c x^2 (a1 = a3 = a4 = a6 = 0, a2 = c); None is 0."""
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == -y2:
        return None
    if x1 == x2:
        l = (3 * x1**2 + 2 * c * x1) / (y1 - (-y1))
    else:
        l = (y1 - y2) / (x1 - x2)
    x3 = l**2 - c - x1 - x2
    y3 = -(l * (x3 - x1) + y1)
    return (x3, y3)


def u_of(P, s):
    if P is None:
        return P_ONE[0]
    x, y = P
    t = y / x
    return (t - s) / (t + s)


P_ONE = [None]

print("frey_collapse: the Frey curve at the primes of abc")
print()
for (A, B) in TRIPLES:
    C = A + B
    assert Integer(A).gcd(Integer(B)) == 1
    E = EllipticCurve(QQ, [0, B - A, 0, -A * B, 0])
    ABC = A * B * C
    bad = [p for p in prime_divisors(ABC) if p != 2]
    print(f"triple {A} + {B} = {C}  (ABC = {ABC}, odd primes of abc: {bad}, conductor of E = {E.conductor()})")
    for p in bad:
        F = GF(p)
        a, b = F(A), F(B)
        roots_meet = [(0 == a), (0 == -b), (a == -b)]
        which = ["p | A", "p | B", "p | C"][roots_meet.index(True)]
        if sum(roots_meet) != 1:
            fail(f"{A}+{B} p={p}: {sum(roots_meet)} root coincidences")
        Delta = 16 * (a * b * (a + b)) ** 2
        c4 = 16 * (a**2 + a * b + b**2)
        if Delta != 0:
            fail(f"{A}+{B} p={p}: Delta != 0")
        if c4 == 0:
            fail(f"{A}+{B} p={p}: c4 = 0")
        c = frey_c(a, b)
        c_uniform = (b - a) * (2 * a + b) * (a + 2 * b) / (2 * (a**2 + a * b + b**2))
        if c != c_uniform:
            fail(f"{A}+{B} p={p}: c = {c} but uniform formula gives {c_uniform}")
        if c**2 != a**2 + a * b + b**2:
            fail(f"{A}+{B} p={p}: c^2 != a^2+ab+b^2")
        eps = kronecker_symbol(Integer(c), p)
        ld = E.local_data(p)
        sage_type = "split" if ld.has_split_multiplicative_reduction() else (
            "nonsplit" if ld.has_nonsplit_multiplicative_reduction() else "other")
        our_type = "split" if eps == 1 else "nonsplit"
        if sage_type != our_type:
            fail(f"{A}+{B} p={p}: Sage {sage_type}, eps = {eps}")
        ap = E.ap(p)
        if ap != eps:
            fail(f"{A}+{B} p={p}: Sage a_p = {ap}, eps = {eps}")
        fexp = ld.conductor_valuation()
        if fexp != 1:
            fail(f"{A}+{B} p={p}: conductor exponent {fexp}")
        counts = []
        for k in (1, 2, 3):
            q = p**k
            if q > MAX_BRUTE:
                counts.append((k, None, q - eps**k))
                continue
            Fk = GF(q, "w")
            n_aff = count_affine(Fk, Fk(A), Fk(B))
            n_ns = n_aff - 1 + 1  # remove the node, add the point at infinity
            pred = q - eps**k
            if n_ns != pred:
                fail(f"{A}+{B} p={p} k={k}: #E_ns = {n_ns}, predicted {pred}")
            # counting the node: p^k + 1 - #W = eps^k
            if q + 1 - (n_ns + 1) != eps**k:
                fail(f"{A}+{B} p={p} k={k}: with node a = {q + 1 - (n_ns + 1)}")
            counts.append((k, n_ns, pred))
        cnt = ", ".join(f"k={k}: {n if n is not None else '-'} (p^k - eps^k = {pr})" for k, n, pr in counts)
        print(f"  p = {p} ({which}): node at x = {frey_r(a, b)}, c = {c}, eps = {eps:+d}, Sage: {sage_type}, "
              f"a_p = {ap:+d}, f_p = {fexp}, Kodaira {ld.kodaira_symbol()}")
        print(f"    #E_ns(F_p^k): {cnt}")
        # the inversion twist on the standard node y^2 = x^2(x + c), over F_p if split, into F_{p^2} if not
        if p <= 400:
            pts = []
            for x in F:
                if x == 0:
                    continue
                f = x**2 * (x + c)
                if f == 0:
                    pts.append((x, F(0)))
                elif f.is_square():
                    y = f.sqrt()
                    pts.append((x, y))
                    pts.append((x, -y))
            allpts = [None] + pts
            if len(allpts) != p - eps:
                fail(f"{A}+{B} p={p}: standard node has {len(allpts)} smooth points")
            if eps == 1:
                s = c.sqrt()
                L = F
            else:
                L = GF(p**2, "z")
                s = L(c).sqrt()
            one = L(1)
            P_ONE[0] = one

            def uu(P):
                if P is None:
                    return one
                x, y = P
                t = L(y) / L(x)
                return (t - s) / (t + s)

            bad_hom = bad_neg = bad_x = bad_mu = 0
            us = {}
            for P in allpts:
                u = uu(P)
                us[P] = u
                if u**(p + 1) != 1 and eps == -1:
                    bad_mu += 1
                if eps == 1 and u**(p - 1) != 1:
                    bad_mu += 1
                if P is not None:
                    negP = (P[0], -P[1])
                    if uu(negP) != u**-1:
                        bad_neg += 1
                    if L(P[0]) != 4 * L(c) / (u + u**-1 - 2):
                        bad_x += 1
            for P in allpts:
                for Q in allpts:
                    R = mathlib_add(P, Q, c)
                    if us[R] != us[P] * us[Q]:
                        bad_hom += 1
            distinct = len(set(us.values()))
            if bad_hom or bad_neg or bad_x or bad_mu or distinct != len(allpts):
                fail(f"{A}+{B} p={p}: hom {bad_hom}, neg {bad_neg}, x {bad_x}, mu {bad_mu}, "
                     f"distinct {distinct}/{len(allpts)}")
            target = f"F_{p}^x" if eps == 1 else f"mu_{p + 1} in F_{p}^2"
            print(f"    Cayley map: {len(allpts)} smooth points -> {distinct} distinct u in {target}; "
                  f"u(P+Q) = u(P)u(Q) on all {len(allpts) ** 2} pairs: {bad_hom == 0}; u(-P) = 1/u(P): "
                  f"{bad_neg == 0}; x = 4c/(u + 1/u - 2): {bad_x == 0}")
    # good primes
    good = []
    p = 3
    while len(good) < GOOD_PER_TRIPLE:
        if ABC % p != 0:
            good.append(p)
        p = int(Integer(p).next_prime())
    rows = []
    for p in good:
        F = GF(p)
        a, b = F(A), F(B)
        Delta = 16 * (a * b * (a + b)) ** 2
        if Delta == 0:
            fail(f"{A}+{B} good p={p}: Delta = 0")
        n = count_affine(F, a, b) + 1
        ap = E.ap(p)
        if p + 1 - n != ap:
            fail(f"{A}+{B} good p={p}: brute a_p {p + 1 - n} vs Sage {ap}")
        if ap**2 > 4 * p:
            fail(f"{A}+{B} good p={p}: |a_p| > 2 sqrt p")
        if ap**2 == 4 * p:
            fail(f"{A}+{B} good p={p}: a_p^2 = 4p (freyAB_matter says <)")
        if E.local_data(p).conductor_valuation() != 0:
            fail(f"{A}+{B} good p={p}: conductor exponent != 0")
        rows.append(f"p={p}: a_p={ap:+d}, |a_p|/2sqrt(p)={float(abs(ap) / (2 * sqrt(p))):.3f}")
    print("  good odd primes: " + "; ".join(rows))
    print()

print(f"failures: {len(fails)}")
for f in fails:
    print("  ", f)
print(f"wall time: {time.time() - T0:.1f} s")
