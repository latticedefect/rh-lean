# cm_corners (2026-12-14). Tom: "Yes, build both".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_cm_corners/RUN.md):
#   QUESTION: (1) At p = 167, n = 1..12, is Tr B(n) (Sage BrandtModule(167).hecke_matrix(n)) equal to Eichler's sum
#   sum_{s in Z, s^2 <= 4n} H_p(4n - s^2), Gross's modified Hurwitz class number: H_p(0) = (p - 1)/24 and, for D > 0,
#   H_p(D) = sum_{f^2 | D, -D/f^2 = 0, 1 mod 4} h(-D/f^2)/u(-D/f^2) * (1 - {-D/f^2, p})/2, u = |O^x|/2, {d, p} the
#   Kronecker symbol when p does not divide f and 1 when it does? Same at the control primes 5, 7, 11, 13, 23, 37, 101,
#   173 for n = 1..30. (2) Are the tree's B167, B3_167 Sage's hecke_matrix(2), (3), and are hecke_matrix(4, 6, 8, 9, 12)
#   equal to B2^2 - 2, B2 B3, B2^3 - 4 B2, B3^2 - 3, B3 (B2^2 - 2)? (3) For every prime 5 <= p < 3000: is the number of
#   supersingular j (deg supersingular_j_polynomial + census) equal to (p - 1)/12 + (1 - (-4/p))/4 + (1 - (-3/p))/3 and to
#   dim S2(Gamma0(p)) + 1, with 1728 supersingular iff p = 3 mod 4 and 0 iff p = 2 mod 3; for p < 400 also against
#   BrandtModule(p).dimension()? (4) With tau = i K'(m)/K(m), x = (1 + m)^2/m: j(tau) = 256 (x - 3)^3/(x - 4) and
#   j(tau/2) = 16 (x + 12)^3/(x - 4)^2 at m = -1, e^{i pi/3}, 1/2, 2 and ten random m; j real on the three walls with the
#   stated ranges, non-real inside; the Legendre and sn Weierstrass models have the stated j over Q(m).
#   HYPOTHESIS: every equality holds exactly, or to 1e-25 numerically. Context: at x = 3 the two j are 0 and 54000.
#   REFUTES / Stop: any mismatch at 167; a tree matrix differing from Sage's; a Hecke recursion failing; a prime where the
#   class number formula or census fails; j(tau) off the thesis's formula beyond 1e-25; a wall with j non-real or out of
#   range.
# Run: sage -python compute/sage/cm_corners/cm_corners.py > compute/receipts/2026-12-14_cm_corners/log.txt
import os
import random
import re
import time

import mpmath as mp
from sage.all import (GF, QQ, ZZ, BinaryQF_reduced_representatives, BrandtModule, EllipticCurve, Gamma0, PolynomialRing,
                      identity_matrix, kronecker, matrix, prime_range)
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

T0 = time.time()
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
STOPS = []


def stop(msg):
    STOPS.append(msg)
    print("STOP:", msg)


# ---------------------------------------------------------------- the modified Hurwitz class number
_h_cache = {}


def class_number(d):
    """h(d): primitive reduced positive definite forms of discriminant d < 0 (the class number of the order)."""
    if d not in _h_cache:
        _h_cache[d] = len(BinaryQF_reduced_representatives(d, primitive_only=True))
    return _h_cache[d]


def unit_index(d):
    """u(d) = |O_d^x|/2."""
    return 3 if d == -3 else 2 if d == -4 else 1


def orders(D):
    """The pairs (f, d = -D/f^2) with d a discriminant (d = 0, 1 mod 4)."""
    out = []
    f = 1
    while f * f <= D:
        if D % (f * f) == 0 and (-(D // (f * f))) % 4 in (0, 1):
            out.append((f, -(D // (f * f))))
        f += 1
    return out


def eichler_symbol(d, f, p):
    # Post hoc (after run 1, see RUN.md): the rule "1 when p divides the conductor" is about the conductor of the order
    # O_d, not about the index f of Z[b] in O_d. Run 1 used `f % p == 0` and stopped at p = 5 (n = 19, 21, 25, 26, 29).
    # For odd p, p divides the conductor of O_d exactly when p^2 | d (then d/p^2 = d mod 4 is again a discriminant).
    return 1 if d % (p * p) == 0 else kronecker(d, p)


def H_p(D, p):
    if D == 0:
        return QQ(p - 1) / 24
    return sum((QQ(class_number(d)) / unit_index(d) * (1 - eichler_symbol(d, f, p)) / 2 for f, d in orders(D)),
               QQ(0))


def H(D):
    """The unmodified Hurwitz class number (D > 0)."""
    return sum((QQ(class_number(d)) / unit_index(d) for f, d in orders(D)), QQ(0))


def eichler_sum(n, p):
    s_max = 0
    while (s_max + 1) ** 2 <= 4 * n:
        s_max += 1
    return sum((H_p(4 * n - s * s, p) for s in range(-s_max, s_max + 1)), QQ(0))


# ---------------------------------------------------------------- (2) the tree's matrices
def lean_matrix(path, name):
    txt = open(os.path.join(REPO, path)).read()
    m = re.search(r"def " + name + r" : Matrix \(Fin 15\) \(Fin 15\) ℤ :=\s*!!\[(.*?)\]", txt, re.S)
    rows = [[int(x) for x in r.replace("\n", " ").split(",")] for r in m.group(1).split(";")]
    return matrix(ZZ, rows)


print("== (2) the tree's Brandt matrices against Sage, p = 167 ==")
BM = BrandtModule(167)
B = {n: BM.hecke_matrix(n) for n in range(1, 13)}
B2t = lean_matrix("Definitions/Def_RH_Thesis_Framework_Brandt.lean", "B167")
B3t = lean_matrix("Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean", "B3_167")
I15 = identity_matrix(ZZ, 15)
print("tree B167 == hecke_matrix(2):", B2t == B[2])
print("tree B3_167 == hecke_matrix(3):", B3t == B[3])
if B2t != B[2] or B3t != B[3]:
    stop("tree matrix differs from Sage")
recs = {4: B2t ** 2 - 2 * I15, 6: B2t * B3t, 8: B2t ** 3 - 4 * B2t, 9: B3t ** 2 - 3 * I15, 12: B3t * (B2t ** 2 - 2 * I15)}
names = {4: "B2^2 - 2", 6: "B2 B3", 8: "B2^3 - 4 B2", 9: "B3^2 - 3", 12: "B3 (B2^2 - 2)"}
for n, M in recs.items():
    ok = (M == B[n])
    print(f"hecke_matrix({n}) == {names[n]}: {ok}   trace {M.trace()}")
    if not ok:
        stop(f"Hecke recursion fails at n = {n}")
print("hecke_matrix(1) == I:", B[1] == I15)

print()
print("== (1) Eichler's trace formula at p = 167 ==")
print(" n | Tr B(n) | sum_s H_p(4n - s^2) | terms (s >= 0: D, H_p(D), H(D))")
for n in range(1, 13):
    tr = B[n].trace()
    es = eichler_sum(n, 167)
    s_max = 0
    while (s_max + 1) ** 2 <= 4 * n:
        s_max += 1
    terms = ", ".join(f"s={s}: D={4*n-s*s} Hp={H_p(4*n-s*s,167)}" + (f" H={H(4*n-s*s)}" if 4*n-s*s else "")
                      for s in range(0, s_max + 1))
    print(f"{n:2d} | {str(tr):>7} | {str(es):>19} | {terms}")
    if tr != es:
        stop(f"trace formula fails at p = 167, n = {n}")
print("class numbers used (d: h(d), u(d), kronecker(d, 167)):")
print("  " + ", ".join(f"{d}: {class_number(d)}/{unit_index(d)}/{kronecker(d, 167)}" for d in sorted(_h_cache, reverse=True)))

print()
print("== (1) control primes, n = 1..30 ==")
for p in [5, 7, 11, 13, 23, 37, 101, 173]:
    BMp = BrandtModule(p)
    bad = []
    bad_pn = []
    for n in range(1, 31):
        tr = BMp.hecke_matrix(n).trace()
        es = eichler_sum(n, p)
        if tr != es:
            (bad_pn if n % p == 0 else bad).append((n, tr, es))
    print(f"p = {p:3d}: h = {BMp.dimension():3d}; n with p not dividing n: {'all match' if not bad else bad};"
          f" n divisible by p: {'all match' if not bad_pn else bad_pn}")
    if bad:
        stop(f"trace formula fails at p = {p}: {bad}")

print()
print("== (3) the class-number formula and the census, primes 5 <= p < 3000 ==")
fails = []
count = 0
for p in prime_range(5, 3000):
    e2 = 1 if p % 4 == 3 else 0
    e3 = 1 if p % 3 == 2 else 0
    ss1728 = EllipticCurve(j=GF(p)(1728)).is_supersingular()
    ss0 = EllipticCurve(j=GF(p)(0)).is_supersingular()
    h_ss = supersingular_j_polynomial(p).degree() + int(ss1728) + int(ss0)
    mass = h_ss - QQ(int(ss1728)) / 2 - QQ(2 * int(ss0)) / 3  # sum of 1/w with w = 2 at 1728, 3 at 0, 1 elsewhere
    formula = QQ(p - 1) / 12 + QQ(1 - kronecker(-4, p)) / 4 + QQ(1 - kronecker(-3, p)) / 3
    genus = Gamma0(p).dimension_cusp_forms(2) + 1
    row_ok = (ss1728 == bool(e2) and ss0 == bool(e3) and h_ss == formula == genus and mass == QQ(p - 1) / 12)
    if p < 400:
        row_ok = row_ok and BrandtModule(p).dimension() == h_ss
    if not row_ok:
        fails.append(p)
    count += 1
print(f"{count} primes; failures: {fails if fails else 'none'}")
if fails:
    stop(f"class number formula / census fails at {fails}")
for r, label in [(1, "(p - 1)/12"), (5, "(p + 7)/12"), (7, "(p + 5)/12"), (11, "(p + 13)/12")]:
    ps = [p for p in prime_range(5, 3000) if p % 12 == r][:4]
    print(f"p = {r:2d} mod 12: h = {label}: " + ", ".join(
        f"{p} -> {QQ(p - 1) / 12 + QQ(1 - kronecker(-4, p)) / 4 + QQ(1 - kronecker(-3, p)) / 3}" for p in ps))

print()
print("== (4) Turok's family: j at the period ratio, walls ==")
mp.mp.dps = 50
TOL = mp.mpf("1e-25")


def jfun(tau):
    return 1728 * mp.kleinj(tau)


def lam_of(tau):
    q = mp.exp(1j * mp.pi * tau)
    return mp.jtheta(2, 0, q) ** 4 / mp.jtheta(3, 0, q) ** 4


def j_turok(x):
    return 256 * (x - 3) ** 3 / (x - 4)


def j_sn(x):
    return 16 * (x + 12) ** 3 / (x - 4) ** 2


random.seed(20261214)
tests = [("m = -1", mp.mpc(-1, 1e-40)), ("m = e^{i pi/3}", mp.exp(1j * mp.pi / 3)), ("m = 1/2", mp.mpf(1) / 2),
         ("m = 2", mp.mpc(2, 1e-40))]
tests += [(f"random m #{k}", mp.mpc(random.uniform(-3, 3), random.uniform(0.05, 3))) for k in range(10)]
worst_T, worst_S = mp.mpf(0), mp.mpf(0)
for label, m in tests:
    tau = 1j * mp.ellipk(1 - m) / mp.ellipk(m)
    if mp.im(tau) <= 0:
        tau = -1 / tau  # j is SL2(Z)-invariant; lambda is not, so only use the S-image for j(tau)
    x = (1 + m) ** 2 / m
    jt = jfun(tau)
    js = jfun(tau / 2)
    lam = lam_of(tau)
    dT = abs(jt - j_turok(x)) / max(1, abs(jt))
    dS = abs(js - j_sn(x)) / max(1, abs(js))
    worst_T = max(worst_T, dT)
    print(f"{label:16s} x = {mp.nstr(x, 12):>28s}  j(tau) = {mp.nstr(jt, 14):>32s}  256(x-3)^3/(x-4) rel.diff {mp.nstr(dT, 3)}"
          f"  | lambda(tau) - m = {mp.nstr(abs(lam - m), 3)}  j(tau/2) = {mp.nstr(js, 14)}  16(x+12)^3/(x-4)^2 rel.diff"
          f" {mp.nstr(dS, 3)}")
    if dT > TOL:
        stop(f"j(tau) off the thesis's formula at {label}")
    if abs(lam - m) < TOL:
        worst_S = max(worst_S, dS)
print(f"max rel. diff, j(tau) against 256(x-3)^3/(x-4): {mp.nstr(worst_T, 3)}")
print(f"max rel. diff, j(tau/2) against 16(x+12)^3/(x-4)^2 (where lambda(tau) = m): {mp.nstr(worst_S, 3)}")

wall_bad = []
for y in [1, 1.2, 2, 5]:
    v = jfun(mp.mpc(0, y))
    print(f"wall Re tau = 0,   tau = {y}i:  j = {mp.nstr(v, 15)}")
    if abs(mp.im(v)) > TOL * max(1, abs(v)) or mp.re(v) < 1728 - TOL:
        wall_bad.append(("Re0", y))
for th in [mp.pi / 2, 5 * mp.pi / 12, 7 * mp.pi / 18, mp.pi / 3 + mp.mpf("1e-3")]:
    v = jfun(mp.exp(1j * th))
    print(f"wall |tau| = 1,    arg = {mp.nstr(th, 8)}:  j = {mp.nstr(v, 15)}")
    if abs(mp.im(v)) > TOL * max(1, abs(v)) or not (-TOL < mp.re(v) < 1728 + TOL):
        wall_bad.append(("arc", th))
for y in [mp.sqrt(3) / 2 + mp.mpf("1e-3"), 1, 1.5, 3]:
    v = jfun(mp.mpc(0.5, y))
    print(f"wall Re tau = 1/2, Im tau = {mp.nstr(y, 8)}:  j = {mp.nstr(v, 15)}")
    if abs(mp.im(v)) > TOL * max(1, abs(v)) or mp.re(v) > TOL:
        wall_bad.append(("Re1/2", y))
v = jfun(mp.mpc(0.2, 1.3))
print(f"interior tau = 0.2 + 1.3i: j = {mp.nstr(v, 15)} (imaginary part {mp.nstr(mp.im(v), 5)})")
if abs(mp.im(v)) < 1:
    wall_bad.append(("interior real", 0))
print(f"j(i) = {mp.nstr(jfun(1j), 20)}, |j(rho)| = {mp.nstr(abs(jfun(mp.exp(2j * mp.pi / 3))), 5)}")
if wall_bad:
    stop(f"walls: {wall_bad}")

R = PolynomialRing(QQ, "m")
m = R.gen()
F = R.fraction_field()
mF = F(m)
EL = EllipticCurve(F, [0, -(1 + mF), 0, mF, 0])
ES = EllipticCurve(F, [0, 2 * (1 + mF), 0, (1 - mF) ** 2, 0])
okL = EL.j_invariant() == 256 * (mF ** 2 - mF + 1) ** 3 / (mF ** 2 * (mF - 1) ** 2)
okS = ES.j_invariant() == 16 * (mF ** 2 + 14 * mF + 1) ** 3 / (mF * (mF - 1) ** 4)
x = (1 + mF) ** 2 / mF
okX = (256 * (mF ** 2 - mF + 1) ** 3 / (mF ** 2 * (mF - 1) ** 2) == 256 * (x - 3) ** 3 / (x - 4)) and \
      (16 * (mF ** 2 + 14 * mF + 1) ** 3 / (mF * (mF - 1) ** 4) == 16 * (x + 12) ** 3 / (x - 4) ** 2)
print(f"Legendre y^2 = x(x-1)(x-m): j = {EL.j_invariant()}  == 256(m^2-m+1)^3/(m^2(m-1)^2): {okL}")
print(f"sn model Y^2 = X(X^2+2(1+m)X+(1-m)^2): j = {ES.j_invariant()}  == 16(m^2+14m+1)^3/(m(m-1)^4): {okS}")
print(f"both in x = (1+m)^2/m: {okX}")
print(f"corner values: 256(x-3)^3/(x-4) at x = 0, 3, 9/2: {[256*(QQ(t)-3)**3/(QQ(t)-4) for t in (0, 3, QQ(9)/2)]};"
      f" 16(x+12)^3/(x-4)^2 at x = 0, 3, 9/2, -12, 36: {[16*(QQ(t)+12)**3/(QQ(t)-4)**2 for t in (0, 3, QQ(9)/2, -12, 36)]}")
if not (okL and okS and okX):
    stop("Weierstrass j over Q(m)")

print()
print("== post hoc (not in the proposal): the Atkin-Lehner W_167 as Sage's B(167) ==")
# Added after run 2, for RH.CMCorners.W167: the permutation matrix of the tree's frob167 = swap(4,6) * swap(7,8).
frob = {4: 6, 6: 4, 7: 8, 8: 7}
P = matrix(ZZ, 15, 15, lambda i, j: 1 if frob.get(i, i) == j else 0)
W = BM.hecke_matrix(167)
print("hecke_matrix(167) == P(frob167):", W == P, "  W^2 == 1:", W * W == I15, "  W B2 == B2 W:", W * B2t == B2t * W,
      "  W B3 == B3 W:", W * B3t == B3t * W, "  Tr W:", W.trace())
print("W eigenvalue multiplicities (+1, -1):", (W - I15).right_kernel().dimension(), (W + I15).right_kernel().dimension())

print()
print("STOPS:", STOPS if STOPS else "none")
print(f"wall time {time.time() - T0:.1f} s")
