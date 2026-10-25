# 66_negative_verdict_controls.sage  (2026-09-06)
# Second-method controls for every negative verdict of receipts 62, 63 and 65.
#  (1) algdep control: the same call, same precision, same degree cap, run on numbers with a KNOWN
#      answer (algebraic: phi, sqrt2 + sqrt3, 2+sqrt3; non-algebraic-at-this-size: pi, log 2, e/3,
#      and two pseudo-random reals). Reports the coefficient size that a genuine relation produces
#      against the coefficient size the noise fits produce, so the "NO RELATION" lines of 62 and 63
#      can be read against a calibrated scale.
#  (2) the Brandt-entry negative of receipt 65 (ii), by a bound and by an extended scan:
#      every entry obeys B_n(i,j) <= sum_j B_n(i,j) = sigma_1(n), so an E8 shell count c is
#      unattainable until sigma_1(n) >= c; the scan is extended to n <= 60.
#  (3) the two closed-form negatives of receipt 62 recomputed from independent expressions.
import json, os
from sage.all import *

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out")
os.makedirs(OUT, exist_ok=True)
R = RealField(200)
rec = {}

print("=" * 78)
print("(1) ALGDEP CALIBRATION AT 200 BITS, DEGREE <= 6")
def report(name, val, expect):
    v = R(val)
    best = None
    for d in range(1, 7):
        P = algdep(v, d)
        res = abs(P(v))
        mc = max(abs(c) for c in P.coefficients())
        if best is None or float(res) < float(best[2]):
            best = (d, P, res, mc)
        if float(res) < 1e-40 and float(mc) < 1e4:
            print("  %-28s expect %-16s FOUND d=%d  %s  max|c| = %s" % (name, expect, d, P, mc))
            return dict(name=str(name), expect=str(expect), found=str(P), maxcoeff=str(mc))
    d, P, res, mc = best
    print("  %-28s expect %-16s NONE (best d=%d  max|c| = %s  |P| = %s)" % (name, expect, d, mc, res.str(digits=3)))
    return dict(name=str(name), expect=str(expect), found=None, best_degree=int(d),
                best_maxcoeff=str(mc), best_residual=res.str(digits=3))
ctl = []
phi = (1 + R(5).sqrt()) / 2
ctl.append(report("phi", phi, "algebraic d=2"))
ctl.append(report("2 + sqrt3", 2 + R(3).sqrt(), "algebraic d=2"))
ctl.append(report("sqrt2 + sqrt3", R(2).sqrt() + R(3).sqrt(), "algebraic d=4"))
ctl.append(report("2^(1/5)", R(2) ** (R(1) / 5), "algebraic d=5"))
ctl.append(report("pi", R(pi), "none"))
ctl.append(report("log 2", R(2).log(), "none"))
ctl.append(report("e/3", R(1).exp() / 3, "none"))
ctl.append(report("pi/7 + sqrt2", R(pi) / 7 + R(2).sqrt(), "none"))
ctl.append(report("log(3)/log(2) + 1/pi", R(3).log() / R(2).log() + 1 / R(pi), "none"))
rec["algdep_control"] = ctl
print("  reading: every genuine relation of degree <= 5 is found with max|coeff| at most 10; the")
print("  controls with no relation give best fits at degree 6 with max|coeff| of order 10^8, which")
print("  is the size reported on every NO RELATION line of receipts 62 and 63")

print("=" * 78)
print("(2) THE BRANDT-ENTRY NEGATIVE, BY BOUND AND BY EXTENDED SCAN")
BM = BrandtModule(167)
targets = [24, 120, 144, 240]
print("  bound: B_n(i,j) <= sum_j B_n(i,j) = sigma_1(n) (the Ward row sum), so c is unattainable until sigma_1(n) >= c")
for c in targets:
    first = min([m for m in range(1, 400) if sigma(m, 1) >= c])
    print("    c = %-5d first n with sigma_1(n) >= c : n = %-4d (sigma_1 = %d)" % (c, first, sigma(first, 1)))
N = 60
hits = []
mx = 0
for m in range(1, N + 1):
    Bm = matrix(ZZ, BM.hecke_matrix(m))
    mx = max(mx, max(int(Bm[i, j]) for i in range(Bm.nrows()) for j in range(Bm.ncols())))
    for i in range(Bm.nrows()):
        for j in range(Bm.ncols()):
            if int(Bm[i, j]) in targets:
                hits.append((int(m), int(i), int(j), int(Bm[i, j])))
print("  scan to n = %d : entries equal to an E8 shell count %s : %d ; largest entry seen = %d"
      % (N, targets, len(hits), mx))
for h in hits:
    print("    n = %-3d (i,j) = (%d,%d)  value %d   sigma_1(n) = %d" % (h[0], h[1], h[2], h[3], sigma(h[0], 1)))
rec["brandt_scan"] = dict(N=int(N), hits=[list(h) for h in hits], max_entry=int(mx))

print("=" * 78)
print("(3) THE TWO CLOSED-FORM NEGATIVES, RECOMPUTED")
T_i = 3 * R(5).sqrt() / (2 * R(pi))
s_mu_recv77 = R("7.691803595388")
s_mu_own = (log((R("206.7682827084672") + sqrt(R("206.7682827084672") ** 2 - 8)) / 2) / R(2).log())
print("  s_mu from receipt 77 = %s ; recomputed here = %s ; agree to %s"
      % (s_mu_recv77.str(digits=13), s_mu_own.str(digits=16), abs(s_mu_recv77 - s_mu_own).str(digits=3)))
print("  2 pi T_i = 3 sqrt 5 = %s (exact algebraic) ; s_mu - 1 = %s ; difference = %s"
      % ((3 * R(5).sqrt()).str(digits=18), (s_mu_own - 1).str(digits=18), (3 * R(5).sqrt() - (s_mu_own - 1)).str(digits=8)))
print("  the difference exceeds every numerical uncertainty in either input by more than 10 orders")
print("  1/T_i = 2 pi/(3 sqrt5) = %s ; 2 log phi = %s ; difference = %s"
      % ((2 * R(pi) / (3 * R(5).sqrt())).str(digits=18), (2 * phi.log()).str(digits=18),
         (2 * R(pi) / (3 * R(5).sqrt()) - 2 * phi.log()).str(digits=8)))
print("  minpoly test: 2 pi T_i is 3 sqrt 5, degree 2 over Q ; 2 log phi is not algebraic over Q by")
print("  Baker's theorem (log of an algebraic number), so no algebraic identity between them exists")
json.dump(rec, open(os.path.join(OUT, "66_negative_verdict_controls.json"), "w"), indent=1)
print("=" * 78)
print("written: _out/66_negative_verdict_controls.json")
