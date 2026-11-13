# intake/raw/plans_2026-11-12/odd_prime_two/check/checker_proto.py — the exact rational lower bound of the odd-sector
# certificate function G on a piece [a, b] (the algorithm OddCheckComp.lean transliterates), checked on a schedule of
# uniform regions of [0, 76]. Exact Fraction arithmetic with outward rounding to dyadics; no floating point decides
# anything. Usage (repository root):
#   sage -python intake/raw/plans_2026-11-12/odd_prime_two/check/checker_proto.py [schedule.json] [workers]
#
# On a piece [a, b] with centre t, radius r, u = tau - t:
#   k(tau) >= kL(a) + kap (tau^2 - a^2)        (kL: k(0) bound + N series terms + the sealed tail polynomial at a;
#                                               kap: N terms of c / (4 (c^2 + a^2/4)(c^2 + b^2/4)))
#   -sqrt2 log2 tau^2 cos(tau log2) >= -rho tau^2 cos(tau L2M) - epsP(b)   (rational rho, L2M)
#   cos((t+u) s) = C (1 - y^2/2 + y^4/24) - S (y - y^3/6) + rem,  y = s u,
#        |rem| <= |C| |y|^6/600 + |S| |y|^5/100     (C = cos(ts), S = sin(ts) enclosed by cosSin)
# so G(t+u) >= sum_k A_k u^k - Rem with interval coefficients A_k (k <= 6), and
#   LB = A0_lo + qmin(M1, A2_lo, r) - sum_{k=3..6} M_k r^k - Rem - epsP(b).
import json, os, sys, time
from fractions import Fraction as Q
from multiprocessing import Pool

HERE = "intake/raw/plans_2026-11-12/odd_prime_two/check"
CERT = "compute/receipts/2026-11-12_odd_prime_two_cert/data/certificate.json"
PREC = 2 ** 120
NSER = 40
TMAX = 76


def dec6(x):
    return Q(round(Q(str(x)) * 10 ** 6), 10 ** 6)


C = json.load(open(CERT))
S = [dec6(x) for x in C["s"]]
D = [dec6(x) for x in C["d"]]
E = [dec6(x) for x in C["e"]]
LAM = Q(7, 1000)


def dn(q):
    return Q((q.numerator * PREC) // q.denominator, PREC)


def up(q):
    return -dn(-q)


LOG2L, LOG2H = Q(6931471803, 10 ** 10), Q(6931471808, 10 ** 10)
LOG2M = Q(69314718055, 10 ** 11)
SQ2M = Q(14142135624, 10 ** 10)
RHO = SQ2M * LOG2M
ERHO = Q(1, 10 ** 9)       # |sqrt2 log2 - RHO|
EL2 = Q(5, 10 ** 10)       # |log2 - LOG2M|
PIH = Q(314159265358979323847, 10 ** 20)
H64 = sum(Q(1, i) for i in range(1, 65))
_y = (4 - PIH) / (4 + PIH)
LPI = 2 * sum(_y ** (2 * k + 1) / (2 * k + 1) for k in range(5))   # <= log(4/pi)
K0L_EXACT = -H64 + LOG2L + Q(2, 257) - PIH / 2 + LPI               # <= k(0)
K0L = Q(-53721934738, 10 ** 10)                                    # the Lean literal
assert K0L <= K0L_EXACT


def imul(a, b):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (dn(min(ps)), up(max(ps)))


def clamp(I):
    return (max(I[0], Q(-1)), min(I[1], Q(1)))


def cos_sin_point(x):
    ax = abs(x); m = 0
    while ax > Q(1, 2 ** 17) and m < 64:
        ax /= 2; m += 1
    y = x / 2 ** m; ay = abs(y)
    assert ay <= 1
    ce = ay ** 4 * Q(5, 96); se = ay ** 5 / 100
    c = (dn(1 - y * y / 2 - ce), up(1 - y * y / 2 + ce))
    s = (dn(y - y ** 3 / 6 - se), up(y - y ** 3 / 6 + se))
    for _ in range(m):
        cc = imul(c, c); sc = imul(s, c)
        c = clamp((dn(2 * cc[0] - 1), up(2 * cc[1] - 1))); s = clamp((dn(2 * sc[0]), up(2 * sc[1])))
    return c, s


def tq(n, t):
    m = n + Q(1, 4)
    return 1 / m - m / (m * m + (t / 2) ** 2)


def q1(s): return 1 / ((4 + s) * (5 + s))
def q2(s): return 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))
def q3(s): return 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))
def q4(s): return 1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))


def tail_lo(s0, u):
    """The sealed tailLo s0 u 0."""
    return u * (q1(s0) / 2 - q2(s0) / 4) - u ** 2 * (q2(s0) / 4) + u ** 3 * (q3(s0) / 6 - 14 * (q4(s0) / 8)) \
        - u ** 4 * (q4(s0) / 8)


def k_low(a):
    return K0L + sum(dn(tq(n, a)) for n in range(NSER)) + dn(tail_lo(NSER - Q(19, 4), (a / 2) ** 2))


def kap_term(n, a, b):
    c = n + Q(1, 4)
    return c / (4 * (c * c + a * a / 4) * (c * c + b * b / 4))


def kappa(a, b):
    return sum(dn(kap_term(n, a, b)) for n in range(NSER))


# certificate terms (d, e, m): frequency S1 + m/10
S1 = Q(888457, 10 ** 6)
CERT_TERMS = [(d, e, int((s - S1) * 10)) for d, e, s in zip(D, E, S)]
assert all(S1 + Q(m, 10) == s for (d, e, m), s in zip(CERT_TERMS, S))
SMAX = max(S)


def rot(A, B):
    cc = imul(A[0], B[0]); ss = imul(A[1], B[1]); sc = imul(A[1], B[0]); cs = imul(A[0], B[1])
    return (clamp((dn(cc[0] - ss[1]), up(cc[1] - ss[0]))), clamp((dn(sc[0] + cs[0]), up(sc[1] + cs[1]))))


def enc_all(t):
    A = cos_sin_point(t * S1); B = cos_sin_point(t / 10)
    out = [A]
    for _ in range(31):
        A = rot(A, B); out.append(A)
    return out


def p_terms(t):
    """(beta, gamma, sigma, (cos enclosure, sin enclosure)) at centre t: the prime term, then the certificate."""
    E_ = enc_all(t)
    return [(Q(0), -RHO, LOG2M, cos_sin_point(t * LOG2M))] + [(d, e, S1 + Q(m, 10), E_[m]) for d, e, m in CERT_TERMS]


def lo_of(x, I):
    return x * I[0] if x >= 0 else x * I[1]


def hi_of(x, I):
    return x * I[1] if x >= 0 else x * I[0]


def coeffs(t, beta, gamma, sigma):
    """x_k, y_k with (beta + gamma (t+u)^2) T(u) = sum_k (x_k C + y_k S) u^k."""
    p = beta + gamma * t * t; q = 2 * gamma * t; w = gamma
    s2 = sigma ** 2; s3 = sigma ** 3; s4 = sigma ** 4
    xs = [p, q, -p * s2 / 2 + w, -q * s2 / 2, p * s4 / 24 - w * s2 / 2, q * s4 / 24, w * s4 / 24]
    ys = [0, -p * sigma, -q * sigma, p * s3 / 6 - w * sigma, q * s3 / 6, w * s3 / 6, 0]
    return xs, ys


def qmin(M1, L2, r):
    if L2 > 0 and M1 <= 2 * L2 * r:
        return -(M1 * M1) / (4 * L2)
    return L2 * r * r - M1 * r


def piece_lower(a, b, detail=False):
    t = (a + b) / 2; r = (b - a) / 2
    kl = k_low(a); kp = kappa(a, b)
    alpha = dn(kl - kp * a * a - LAM)
    # polynomial part alpha (t+u)^2 + kp (t+u)^4
    lo = [alpha * t * t + kp * t ** 4, 2 * alpha * t + 4 * kp * t ** 3, alpha + 6 * kp * t * t, 4 * kp * t, kp, Q(0), Q(0)]
    hi = list(lo)
    rem = Q(0)
    for beta, gamma, sigma, (c, s) in p_terms(t):
        xs, ys = coeffs(t, beta, gamma, sigma)
        for k in range(7):
            lo[k] += dn(lo_of(xs[k], c) + lo_of(ys[k], s))
            hi[k] += up(hi_of(xs[k], c) + hi_of(ys[k], s))
        rs = r * sigma
        assert rs <= 1
        mc = max(abs(c[0]), abs(c[1])); ms = max(abs(s[0]), abs(s[1]))
        rem += up((abs(beta) + abs(gamma) * b * b) * (mc * rs ** 6 / 600 + ms * rs ** 5 / 100))
    M = [max(abs(lo[k]), abs(hi[k])) for k in range(7)]
    eps = b * b * ERHO + RHO * b ** 3 * EL2
    lb = lo[0] + qmin(M[1], lo[2], r) - sum(M[k] * r ** k for k in range(3, 7)) - rem - eps
    if detail:
        return dict(lb=float(lb), A0=float(lo[0]), q=float(qmin(M[1], lo[2], r)), M=[float(x) for x in M],
                    hi3=float(sum(M[k] * r ** k for k in range(3, 7))), rem=float(rem), eps=float(eps))
    return lb


def check(ab):
    a, b = ab
    v = piece_lower(a, b)
    return (str(a), str(b), v > 0, float(v))


DEFAULT = [["0", "76", "1/16"]]

if __name__ == "__main__":
    sched = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else DEFAULT
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    t0 = time.time()
    pieces = []
    for lo_, hi_, h in sched:
        lo_, hi_, h = Q(lo_), Q(hi_), Q(h)
        assert (h / 2) * SMAX <= 1, f"step {h} too wide for the radius condition"
        n = (hi_ - lo_) / h
        assert n.denominator == 1
        pieces += [(lo_ + i * h, lo_ + (i + 1) * h) for i in range(int(n))]
    with Pool(workers) as pool:
        res = pool.map(check, pieces, chunksize=4)
    bad = [x for x in res if not x[2]]
    print(f"{len(pieces)} pieces, {len(bad)} failed ({time.time() - t0:.1f} s)")
    for lo_, hi_, h in sched:
        part = [x for x in res if Q(lo_) <= Q(x[0]) < Q(hi_)]
        f = [x for x in part if not x[2]]
        m = min(part, key=lambda x: x[3])
        print(f"  [{lo_}, {hi_}] step {h}: {len(part)} pieces, {len(f)} failed, tightest {m[3]:.5f} at {float(Q(m[0])):.4f}")
    for x in bad[:40]:
        print("  FAIL", float(Q(x[0])), float(Q(x[1])), x[3])
    json.dump({"schedule": sched, "pieces": len(pieces), "failed": [[x[0], x[1], x[3]] for x in bad],
               "tightest": sorted(res, key=lambda x: x[3])[:10]}, open(os.path.join(HERE, "pieces.json"), "w"), indent=1)
