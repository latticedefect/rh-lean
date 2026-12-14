# paired_rows (2026-12-14). Tom: "compute the paired-rows separation system and then have what are we bringign form levents
# RH as the peice".
# Proposal (written before the run; the same text, with OpenAI's system by paper line, is in
# compute/receipts/2026-12-14_paired_rows/RUN.md):
#   QUESTION: (1) does the separation identity -(u - S^a x)(v - S^b y eta) + S^(a+b) x y eta = -uv + S^a x v + S^b y eta u
#   hold, and the exponential factorisation e(-(u - S^a x)(v - S^b y eta)) e(S^(a+b) x y eta) = e(-uv) e(S^a x v)
#   e(S^b y eta u) coefficientwise with pi an indeterminate? (2) for the paired rows (weight e(-uv), coefficient
#   (-pi)^r/r!, valuation s_p(r)/(p-1)), is the exact gap R_H - R_P >= 0 and does t (R_H - R_P)/log t tend to c/2
#   (p in {2,3,5,7,1009}, e0 in {0.5,1,2}, T = 1, c = 1, t = 1 ... 10^12)? (3) on Alpoge's side, the Hadamard gap
#   log prod ||row_i|| - log|det| of the record's code chain rows (codeMat m, the +-1 character table of (Z/2)^m) with their
#   depth v_2(det), and of Vandermonde rows?
#   HYPOTHESIS: (1) both hold; (2) gap >= 0, t gap/log t -> c/2 = 0.5 for every p, e0; (3) codeMat: gap exactly 0,
#   v_2(det) = m 2^(m-1); Vandermonde: gap ~ 0.44 N^2 log N.
#   REFUTES: (1) any failing coefficient; (2) a negative gap (a stop), t gap/log t not settling or settling away from c/2;
#   (3) a nonzero gap for codeMat.
#   NODES: (none)
#
# Paired rows per copy: R_H = -T log(1 - x), x = e^(-eps/T); R_P = T log sum_r x^r y^(s_p(r)), y = p^(-lam/((p-1)T));
# exactly sum_r x^r y^(s_p(r)) = prod_j sum_{d<p} (x^(p^j) y)^d (base-p digits), so
# R_H - R_P = -T sum_j log( sum_{d<p} (x_j y)^d / sum_{d<p} x_j^d ), x_j = x^(p^j). Rescaled: eps = e0/t, lam = c/t.
#
# Run: sage compute/sage/paired_rows/paired_rows.sage > compute/receipts/2026-12-14_paired_rows/log.txt 2>&1

import math, time, subprocess

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out(f"paired_rows  sage {version()}  commit {COMMIT}")
out()

# (1) the separation identity and the exponential factorisation
out("(1) The separation identity and the factorisation of the phases")
R.<u, v, x, y, eta, S, P> = QQ[]
okId = True
for (a, b) in [(1, 1), (1, 2), (2, 3), (3, 1)]:
    lhs = -(u - S ^ a * x) * (v - S ^ b * y * eta) + S ^ (a + b) * x * y * eta
    rhs = -u * v + S ^ a * x * v + S ^ b * y * eta * u
    okId = okId and (lhs == rhs)
out(f"  polynomial identity for (a, b) in (1,1), (1,2), (2,3), (3,1): {okId}")

def trunc(f, N):
    return sum((c * m for c, m in zip(f.coefficients(), f.monomials()) if m.total_degree() <= N), R(0))

def texp(f, N):
    """exp(f) truncated at total degree N, for f with no constant term."""
    s, term = R(1), R(1)
    for k in range(1, N + 1):
        term = trunc(term * f, N) / k
        if term == 0:
            break
        s += term
    return s

N = 9
okExp = True
for (a, b) in [(1, 1), (1, 2)]:
    L = trunc(texp(P * (-(u - S ^ a * x) * (v - S ^ b * y * eta)), N) * texp(P * S ^ (a + b) * x * y * eta, N), N)
    Rr = trunc(trunc(texp(-P * u * v, N) * texp(P * S ^ a * x * v, N), N) * texp(P * S ^ b * y * eta * u, N), N)
    okExp = okExp and (L == Rr)
    out(f"  (a, b) = ({a}, {b}): e(-(u - S^a x)(v - S^b y eta)) e(S^(a+b) x y eta) = e(-uv) e(S^a x v) e(S^b y eta u) "
        f"through total degree {N}: {L == Rr} ({len(L.monomials())} monomials)")
out(f"[{time.time() - T0:.1f}s]")
out()

# (2) the paired rows: exact gap by the digit product
RF = RealField(250)
def gap_paired(p, eps, lam, T=RF(1)):
    x = (-eps / T).exp()
    y = (-(lam * RF(p).log()) / ((p - 1) * T)).exp()
    tot = RF(0)
    j = 0
    xj = x
    while True:
        num = sum((xj * y) ^ d for d in range(p))
        den = sum(xj ^ d for d in range(p))
        tot += -T * (num / den).log()
        if xj < RF(10) ^ (-70):
            break
        xj = xj ^ p
        j += 1
    RH = -T * (1 - x).log()
    return tot, RH

def gap_direct(p, eps, lam, T=RF(1), D=4000):
    """Cross-check by summing r directly (small t only)."""
    sP = sum((-(eps * r + lam * RF(p).log() * RF(sum(Integer(r).digits(p))) / (p - 1)) / T).exp() for r in range(D))
    return -T * (1 - (-eps / T).exp()).log() - T * sP.log()

out("(2) Paired rows: gap R_H - R_P (exact, digit product), c = 1, T = 1")
okNeg = True
chk = []
for p in [2, 3, 7]:
    for e0 in [1]:
        for t in [1, 10]:
            g1, _ = gap_paired(p, RF(e0) / t, RF(1) / t)
            g2 = gap_direct(p, RF(e0) / t, RF(1) / t, D=int(80 * t / e0) + 100)
            chk.append(abs(g1 - g2))
out(f"  cross-check, digit product against the direct sum at t = 1, 10, p = 2, 3, 7: largest difference {float(max(chk)):.2e}")
TH = " ".join(("t=1e%d" % k).rjust(10) for k in [0, 2, 4, 6, 8, 10, 12])
out("p".rjust(6) + " " + "e0".rjust(4) + " | " + TH + "   <- t*gap/log(2+t)")
out(" " * 11 + " | " + TH + "   <- t*gap - (c/2) log t")
for p in [2, 3, 5, 7, 1009]:
    for e0 in [RF('0.5'), RF(1), RF(2)]:
        row1, row2 = [], []
        for k in [0, 2, 4, 6, 8, 10, 12]:
            t = RF(10) ^ k
            g, RH = gap_paired(p, e0 / t, RF(1) / t)
            if g < 0:
                okNeg = False
            row1.append(f"{float(t * g / (2 + t).log()):>10.5f}")
            row2.append(f"{float(t * g - t.log() / 2):>10.5f}")
        out(f"{p:>6} {float(e0):>4.1f} | " + " ".join(row1))
        out(f"{'':>6} {'':>4} | " + " ".join(row2))
out(f"check: gap >= 0 at every point: {okNeg}")
out(f"[{time.time() - T0:.1f}s]")
out()

# (3) Alpoge's side: near-orthogonality at the archimedean place
out("(3) Hadamard gap log prod ||row_i|| - log|det| (Alpoge's LinkS / Lift.abs_det_le_rowNorm), and the depth of det")
out("rows".rjust(22) + " " + "size".rjust(6) + " " + "log|det|".rjust(14) + " " + "sum log||row||".rjust(15) + " "
    + "gap".rjust(12) + " " + "gap/(N^2 log N)".rjust(16) + " " + "v_2(det)".rjust(9) + " " + "m 2^(m-1)".rjust(10))
for m in range(1, 7):
    n = 2 ^ m
    K = matrix(ZZ, n, n, lambda i, j: (-1) ^ (Integer(i & j).popcount()))
    d = K.det()
    ld = RF(abs(d)).log()
    hs = sum(RF(sum(c ^ 2 for c in K.row(i))).log() / 2 for i in range(n))
    lab = ("codeMat %d (+-1 Sylvester)" % m)
    out(f"{lab:>22} {n:>6} {float(ld):>14.6f} {float(hs):>15.6f} {float(hs - ld):>12.3e} "
        f"{'-':>16} {d.valuation(2):>9} {m * 2 ^ (m - 1):>10}")
for Nn in [5, 10, 20, 40, 80]:
    V = matrix(ZZ, Nn, Nn, lambda i, j: (i + 1) ^ j)
    d = prod(Integer(b - a) for a in range(1, Nn + 1) for b in range(a + 1, Nn + 1))
    ld = RF(d).log()
    hs = sum(RF(sum(Integer(i) ^ (2 * j) for j in range(Nn))).log() / 2 for i in range(1, Nn + 1))
    lab = "Vandermonde 1..N"
    out(f"{lab:>22} {Nn:>6} {float(ld):>14.4f} {float(hs):>15.4f} {float(hs - ld):>12.4f} "
        f"{float((hs - ld) / (Nn ^ 2 * RF(Nn).log())):>16.5f} {d.valuation(2):>9} {'-':>10}")
out(f"[{time.time() - T0:.1f}s]")
out()
out(f"total wall time {time.time() - T0:.1f}s")
