# intake/raw/plans_2026-11-12/qi_level_five/checker_proto.py — the exact rational lower bound of the level-5 certificate
# function F on a piece [a, b] (the algorithm CheckComp5.lean transliterates: level 4's checker plus the term
# -W log 2 cos(tau log 4), the photon at log 5 and the 14-term cosine sum), checked on a schedule of uniform regions of
# [0, 25]. Exact Fraction arithmetic with outward rounding to dyadics; no floating point decides anything.
# Usage (repository root): sage -python intake/raw/plans_2026-11-12/qi_level_five/checker_proto.py [schedule.json]
import json, os, sys, time
from fractions import Fraction as Q
from multiprocessing import Pool

HERE = "intake/raw/plans_2026-11-12/qi_level_five"
CR = json.load(open(os.path.join(HERE, "certificate_rational.json")))
CP = Q(CR["c_prime"]); S = [Q(x) for x in CR["s"]]; D = [Q(x) for x in CR["d"]]
SMAX = max(S)
PREC = 2 ** 120


def dn(q):
    return Q((q.numerator * PREC) // q.denominator, PREC)


def up(q):
    return -dn(-q)


LOG2_L, LOG2_H = Q(6931471803, 10 ** 10), Q(6931471808, 10 ** 10)
LOG2_M = Q(69314718055, 10 ** 11)
LOG5_L, LOG5_H, LOG5_M = Q(160943791, 10 ** 8), Q(1609437914, 10 ** 9), Q(1609437912, 10 ** 9)
PI_L, PI_H = Q(3141592, 10 ** 6), Q(3141593, 10 ** 6)
SQ2_L, SQ2_H = Q(141421356, 10 ** 8), Q(141421357, 10 ** 8)
K0_L = Q(-5381, 1000)


def imul(a, b):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (dn(min(ps)), up(max(ps)))


def clamp(I):
    return (max(I[0], Q(-1)), min(I[1], Q(1)))


def cos_sin_point(x):
    ax = abs(x); m = 0
    while ax / 2 ** m > Q(1, 2 ** 17):
        m += 1
    y = x / 2 ** m; ay = abs(y)
    ce = ay ** 4 * Q(5, 96); se = ay ** 5 / 100
    c = (dn(1 - y * y / 2 - ce), up(1 - y * y / 2 + ce))
    s = (dn(y - y ** 3 / 6 - se), up(y - y ** 3 / 6 + se))
    for _ in range(m):
        cc = imul(c, c); sc = imul(s, c)
        c = clamp((dn(2 * cc[0] - 1), up(2 * cc[1] - 1))); s = clamp((dn(2 * sc[0]), up(2 * sc[1])))
    return c, s


def termKq(n, t):
    m = n + Q(1, 4)
    return 1 / m - m / (m * m + (t / 2) ** 2)


def k_low(a, N=60):
    return K0_L + sum(dn(termKq(n, a)) for n in range(N))


def exp_up(x):
    m = 0
    while x / 2 ** m > Q(1, 2):
        m += 1
    y = x / 2 ** m
    e = up(1 + y + y * y / 2 + y ** 3 * Q(4, 18))
    for _ in range(m):
        e = up(e * e)
    return e


def enc(t, r, LM, LH, err):
    """Enclosures of cos(tau L), sin(tau L) for tau in [t - r, t + r]: |tau L - t LM| <= r LH + t err."""
    (cl, ch), (sl, sh) = cos_sin_point(t * LM)
    rad = r * LH + t * err
    return clamp((cl - rad, ch + rad)), clamp((sl - rad, sh + rad))


def piece_lower(a, b):
    t = (a + b) / 2; r = (b - a) / 2
    Wa = (a * a + Q(1, 4)) ** 2; Wb = (b * b + Q(1, 4)) ** 2
    Qa = a * a + Q(1, 4); Qb = b * b + Q(1, 4)
    kl = k_low(a)
    part_k = 2 * kl * (Wa if kl >= 0 else Wb)
    # cosh x <= (e^x + 1/(1 + x + x^2/2))/2 for x >= 0 (exp x >= 1 + x + x^2/2); level 4 used (e^x + 1)/2
    y = PI_H * b
    part_sech = Wa * dn(PI_L / ((exp_up(y) + 1 / (1 + y + y * y / 2)) / 2)) if b <= 2 else Q(0)
    part_l4 = 2 * LOG2_L * Wa
    C1, _ = enc(t, r, LOG2_M, LOG2_H, Q(5, 10 ** 10))
    part_c1 = -imul(imul(imul((SQ2_L, SQ2_H), (LOG2_L, LOG2_H)), (Wa, Wb)), C1)[1]
    C4, S4 = enc(t, r, 2 * LOG2_M, 2 * LOG2_H, Q(1, 10 ** 9))
    part_c4 = -imul(imul((LOG2_L, LOG2_H), (Wa, Wb)), C4)[1]
    C5, S5 = enc(t, r, LOG5_M, LOG5_H, Q(2, 10 ** 9))
    tS = imul((a, b), S5)
    P = (dn(C5[0] + 3 * tS[0]), up(C5[1] + 3 * tS[1]))
    part_ph = imul(imul((CP, CP), (Qa, Qb)), P)[0]
    S0 = Q(0); S1l = Q(0); S1h = Q(0); corr = Q(0)
    for dj, sj in zip(D, S):
        (cl, ch_), (sl, sh) = cos_sin_point(t * sj)
        S0 += dj * (cl if dj >= 0 else ch_)
        s1 = imul((dj * sj, dj * sj), (sl, sh)); S1l += s1[0]; S1h += s1[1]
        rs = r * sj
        assert rs <= 1
        cmax = max(abs(cl), abs(ch_)); smax = max(abs(sl), abs(sh))
        corr += abs(dj) * cmax * rs * rs / 2 + abs(dj) * smax * (rs ** 3 / 6 + rs ** 5 / 100)
    part_cos = dn(S0) - r * max(abs(S1l), abs(S1h)) - up(corr)
    return part_k + part_sech + part_l4 + part_c1 + part_c4 + part_ph + part_cos


def check(ab):
    a, b = ab
    v = piece_lower(a, b)
    return (str(a), str(b), v > 0, float(v))


DEFAULT = [["0", "1", "1/128"], ["1", "4", "1/64"], ["4", "10", "1/16"], ["10", "25", "1/8"]]

if __name__ == "__main__":
    sched = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else DEFAULT
    t0 = time.time()
    pieces = []
    for lo, hi, h in sched:
        lo, hi, h = Q(lo), Q(hi), Q(h)
        assert (h / 2) * SMAX <= 1, f"step {h} too wide for the radius condition"
        n = (hi - lo) / h
        assert n.denominator == 1
        pieces += [(lo + i * h, lo + (i + 1) * h) for i in range(int(n))]
    with Pool(14) as pool:
        res = pool.map(check, pieces, chunksize=4)
    bad = [x for x in res if not x[2]]
    print(f"{len(pieces)} pieces, {len(bad)} failed ({time.time() - t0:.1f} s)")
    for lo, hi, h in sched:
        part = [x for x in res if Q(lo) <= Q(x[0]) < Q(hi)]
        f = [x for x in part if not x[2]]
        m = min(part, key=lambda x: x[3])
        print(f"  [{lo}, {hi}] step {h}: {len(part)} pieces, {len(f)} failed, tightest {m[3]:.5f} at {float(Q(m[0])):.4f}")
    for x in bad[:20]:
        print("  FAIL", float(Q(x[0])), float(Q(x[1])), x[3])
    json.dump({"schedule": sched, "pieces": len(pieces), "failed": [[x[0], x[1], x[3]] for x in bad],
               "tightest": sorted(res, key=lambda x: x[3])[:10]}, open(os.path.join(HERE, "pieces.json"), "w"), indent=1)
