# intake/raw/plans_2026-11-11/qi_level_four/checker_proto.py — the exact rational lower bound of the certificate function
# F on a piece [a, b] (the algorithm the Lean checker transliterates), and an adaptive partition of [0, 20].
# Everything is exact Fraction arithmetic with outward rounding to dyadics; no floating point decides anything.
# Usage (repository root): sage -python intake/raw/plans_2026-11-11/qi_level_four/checker_proto.py
import json, os, sys, time
from fractions import Fraction as Q
from math import ceil, log2
from multiprocessing import Pool

HERE = "intake/raw/plans_2026-11-11/qi_level_four"
CR = json.load(open(os.path.join(HERE, "certificate_rational.json")))
C = Q(CR["c"]); S = [Q(x) for x in CR["s"]]; D = [Q(x) for x in CR["d"]]

PREC = 2 ** 120


def dn(q):  # round down to a dyadic
    return Q((q.numerator * PREC) // q.denominator, PREC)


def up(q):
    return -dn(-q)


# constants (bounds proved in Lean from Mathlib)
LOG2_L, LOG2_H = Q(6931471803, 10 ** 10), Q(6931471808, 10 ** 10)
LOG2_M = Q(69314718055, 10 ** 11)          # |log 2 - LOG2_M| <= 5e-10 * ... (inside the bounds)
PI_L, PI_H = Q(3141592, 10 ** 6), Q(3141593, 10 ** 6)
SQ2_L, SQ2_H = Q(141421356, 10 ** 8), Q(141421357, 10 ** 8)
K0_L = Q(-5381, 1000)                      # archKernel 0 > -5.381


def imul(a, b):  # interval product, outward rounded
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (dn(min(ps)), up(max(ps)))


def cos_sin_point(x):
    """Enclosures (cl, ch), (sl, sh) of cos x, sin x for rational x: halve to |y| <= 2^-17, Taylor (Real.cos_bound,
    Real.sin_bound), double back."""
    ax = abs(x)
    m = 0
    while ax / 2 ** m > Q(1, 2 ** 17):
        m += 1
    y = x / 2 ** m
    ay = abs(y)
    ce = ay ** 4 * Q(5, 96); se = ay ** 5 / 100
    c = (dn(1 - y * y / 2 - ce), up(1 - y * y / 2 + ce))
    s = (dn(y - y ** 3 / 6 - se), up(y - y ** 3 / 6 + se))
    for _ in range(m):
        cc = imul(c, c)
        c2 = (dn(2 * cc[0] - 1), up(2 * cc[1] - 1))
        sc = imul(s, c)
        s2 = (dn(2 * sc[0]), up(2 * sc[1]))
        c = (max(c2[0], Q(-1)), min(c2[1], Q(1))); s = (max(s2[0], Q(-1)), min(s2[1], Q(1)))
    return c, s


def termKq(n, t):
    m = n + Q(1, 4)
    return 1 / m - m / (m * m + (t / 2) ** 2)


def k_low(a, N=60):
    return K0_L + sum(dn(termKq(n, a)) for n in range(N))


def exp_up(x):  # upper bound of e^x for 0 <= x, via (e^{x/2^m})^{2^m}, Real.exp_bound with n = 3 at |y| <= 1/2
    m = 0
    while x / 2 ** m > Q(1, 2):
        m += 1
    y = x / 2 ** m
    e = up(1 + y + y * y / 2 + y ** 3 * Q(4, 18))   # |exp y - (1 + y + y^2/2)| <= |y|^3 * (4 / (3! * 3))
    for _ in range(m):
        e = up(e * e)
    return e


def piece_lower(a, b):
    """A rational lower bound of F on [a, b] (0 <= a < b <= 20) and its parts."""
    t = (a + b) / 2; r = (b - a) / 2
    Wa = (a * a + Q(1, 4)) ** 2; Wb = (b * b + Q(1, 4)) ** 2
    Qa = a * a + Q(1, 4); Qb = b * b + Q(1, 4)
    # (a) 2 k W
    kl = k_low(a)
    part_k = 2 * kl * (Wa if kl >= 0 else Wb)
    # (b) pi sech(pi tau) W  (dropped for b > 2)
    if b <= 2:
        ch = (exp_up(PI_H * b) + 1) / 2                  # cosh x <= (e^x + 1)/2 for x >= 0
        part_sech = Wa * dn(PI_L / ch)
    else:
        part_sech = Q(0)
    # (c) log 4 W
    part_l4 = 2 * LOG2_L * Wa
    # (d) - sqrt2 log2 cos(tau log 2) W
    (c1l, c1h), _ = cos_sin_point(t * LOG2_M)
    rad1 = r * LOG2_H + t * Q(5, 10 ** 10)           # |tau log2 - t LOG2_M| <= r log2 + t |log2 - LOG2_M|
    C1 = (max(c1l - rad1, Q(-1)), min(c1h + rad1, Q(1)))
    R2W = imul(imul((SQ2_L, SQ2_H), (LOG2_L, LOG2_H)), (Wa, Wb))
    part_c1 = -imul(R2W, C1)[1]
    # (e) photon: c Q (3/4 cos(tau L) + 5/2 tau sin(tau L)),  L = 2 log 2
    (c4l, c4h), (s4l, s4h) = cos_sin_point(t * 2 * LOG2_M)
    rad4 = r * 2 * LOG2_H + t * Q(1, 10 ** 9)
    C4 = (max(c4l - rad4, Q(-1)), min(c4h + rad4, Q(1)))
    S4 = (max(s4l - rad4, Q(-1)), min(s4h + rad4, Q(1)))
    tauI = (a, b)
    P = (dn(Q(3, 4) * C4[0] + Q(5, 2) * imul(tauI, S4)[0]), up(Q(3, 4) * C4[1] + Q(5, 2) * imul(tauI, S4)[1]))
    part_ph = imul(imul((C, C), (Qa, Qb)), P)[0]
    # (f) sum d_j cos(tau s_j), second-order centred form
    S0 = Q(0); S0h = Q(0); S1l = Q(0); S1h = Q(0); corr = Q(0)
    for dj, sj in zip(D, S):
        (cl, ch_), (sl, sh) = cos_sin_point(t * sj)
        if dj >= 0:
            S0 += dj * cl
        else:
            S0 += dj * ch_
        s1 = imul((dj * sj, dj * sj), (sl, sh))
        S1l += s1[0]; S1h += s1[1]
        rs = r * sj
        assert rs <= 1
        cmax = max(abs(cl), abs(ch_)); smax = max(abs(sl), abs(sh))
        corr += abs(dj) * cmax * rs * rs / 2 + abs(dj) * smax * (rs ** 3 / 6 + rs ** 5 / 100)
    part_cos = dn(S0) - r * max(abs(S1l), abs(S1h)) - up(corr)
    total = part_k + part_sech + part_l4 + part_c1 + part_ph + part_cos
    return total, {"k": float(part_k), "sech": float(part_sech), "l4": float(part_l4), "c1": float(part_c1),
                   "ph": float(part_ph), "cos": float(part_cos)}


def check(ab):
    a, b = ab
    tot, parts = piece_lower(a, b)
    return (a, b, tot > 0, float(tot))


def partition():
    # initial uniform pieces per region; split failures in half (at most 12 levels)
    sched = [(Q(0), Q(1), Q(1, 128)), (Q(1), Q(4), Q(1, 64)), (Q(4), Q(10), Q(1, 16)), (Q(10), Q(20), Q(1, 8))]
    todo = []
    for lo, hi, h in sched:
        x = lo
        while x < hi:
            todo.append((x, min(x + h, hi))); x += h
    good = []
    level = 0
    with Pool(14) as pool:
        while todo and level < 12:
            res = pool.map(check, todo, chunksize=max(1, len(todo) // 56))
            bad = [(a, b) for a, b, ok, v in res if not ok]
            good += [(a, b, v) for a, b, ok, v in res if ok]
            print(f"level {level}: {len(todo)} checked, {len(bad)} failed", flush=True)
            todo = []
            for a, b in bad:
                m = (a + b) / 2
                todo += [(a, m), (m, b)]
            level += 1
    good.sort()
    return good, todo


if __name__ == "__main__":
    t0 = time.time()
    good, left = partition()
    print("pieces:", len(good), "unresolved:", len(left), f"({time.time() - t0:.1f} s)")
    worst = sorted(good, key=lambda g: g[2])[:8]
    for a, b, v in worst:
        print("  tight:", float(a), float(b), v)
    json.dump({"pieces": [[str(a), str(b)] for a, b, v in good], "unresolved": [[str(a), str(b)] for a, b in left]},
              open(os.path.join(HERE, "pieces.json"), "w"))
