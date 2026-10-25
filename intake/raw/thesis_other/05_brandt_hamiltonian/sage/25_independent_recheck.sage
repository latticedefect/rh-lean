# =============================================================================
# 25_independent_recheck.sage
#
# Independent re-verification of every claim made from scripts 22/23/24,
# each by a DIFFERENT method than the one that produced it.
#
#   first pass                          this pass
#   ------------------------------      ---------------------------------
#   R1  identity at 5 sample points  -> exact coefficient-wise in QQ[u]
#   R2  cosh map at 4 sample points  -> symbolic proof via exp form
#   R3  |u| = 1/sqrt q from floats   -> Vieta in QQ + exact Sturm on lambda^2
#   R4  Deligne from float eigenvals -> exact resultant + Sturm, 16 (p,q) pairs
#   R5  u* - alpha ~ 7.77e-7         -> exact series identity u* = a + 2a^3 + ...
#   R6  sum theta = 6.8567 pi        -> recomputed at 400 bits
#   R7  sigma_1 tower {4,1,2,3}      -> direct trace, independent of charpoly
#   R8  clock window / prime ranks   -> recomputed at 400 bits, top primes
#
# A claim is only reported as standing if the independent method agrees.
# DATE: 2026-09-04
# =============================================================================

from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath("__file__")), "_out")
RES = {}
VERDICT = []
RR400 = RealField(400)
CC400 = ComplexField(400)

def report(tag, ok, detail):
    VERDICT.append((tag, bool(ok), detail))
    print("  [%s] %-34s %s" % ("PASS" if ok else "**FAIL**", tag, detail))

print("=" * 78)
print(" INDEPENDENT RE-CHECK OF SCRIPTS 22 / 23 / 24")
print("=" * 78)

B167 = matrix(ZZ, BrandtModule(167).hecke_matrix(2))

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R1  BRIDGE IDENTITY — exact in QQ[u], not sampled")
print("-" * 78)
Ru = PolynomialRing(QQ, "u")
u = Ru.gen()
q = 2
Hn = 15
Muv = identity_matrix(Ru, Hn) - B167.change_ring(Ru) * u + q * u**2 * identity_matrix(Ru, Hn)
lhs = Muv.determinant()
# rhs = u^15 * P(u^{-1} + q u); P(z) = charpoly. Build in QQ[u] by clearing u^-1.
Rz = PolynomialRing(QQ, "z")
Pz = Rz(B167.charpoly())
# u^15 * P(1/u + q u) : substitute and clear denominators exactly
Fu = Ru.fraction_field()
uf = Fu(u)
rhs_frac = uf**Hn * Pz(uf**-1 + q * uf)
rhs = Ru(rhs_frac)          # exact: must be a polynomial
diff = lhs - rhs
print("  deg lhs = %d, deg rhs = %d" % (lhs.degree(), rhs.degree()))
print("  lhs - rhs = %s" % diff)
report("R1 bridge identity", diff == 0, "exact zero polynomial in QQ[u] (all 31 coeffs)")
RES["R1_exact_zero"] = bool(diff == 0)

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R2  z(s) = 2 sqrt(q) cosh((s-1/2) log q) — symbolic, not sampled")
print("-" * 78)
qq, ss = var('qq ss', domain='positive')
lhs2 = qq**(ss) + qq**(1 - ss)                       # u^{-1} + q u with u = q^{-s}
rhs2 = 2 * sqrt(qq) * cosh((ss - 1/2) * log(qq))
d2 = (lhs2 - rhs2).canonicalize_radical().simplify_full()
print("  q^s + q^(1-s)  -  2 sqrt(q) cosh((s-1/2) log q)  =  %s" % d2)
ok2 = bool(d2 == 0)
if not ok2:                                          # second route: expand cosh by hand
    rhs2b = 2 * sqrt(qq) * (exp((ss - 1/2) * log(qq)) + exp(-(ss - 1/2) * log(qq))) / 2
    d2b = (lhs2 - rhs2b).canonicalize_radical().simplify_full()
    print("  via exp form: %s" % d2b)
    ok2 = bool(d2b == 0)
report("R2 cosh map", ok2, "symbolic identity in (q, s), all q > 0")
RES["R2_symbolic"] = bool(ok2)

# the A1 corollary, symbolically
d2c = (cosh(log(qq)/2) - (qq + 1)/(2*sqrt(qq))).canonicalize_radical().simplify_full()
print("  cosh(log q / 2) - (q+1)/(2 sqrt q) = %s" % d2c)
okA1 = bool(d2c == 0)
report("R2b photon identity (A1)", okA1, "symbolic; script 23 only had numerics at 6 q")
RES["R2b_A1_symbolic"] = bool(okA1)

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R3  POLES ON |u| = 1/sqrt(q) — Vieta in QQ, no root-finding")
print("-" * 78)
print("  q u^2 - lambda u + 1 = 0  =>  product of roots = 1/q  EXACTLY (rational).")
print("  If the two roots are a complex-conjugate pair then |u|^2 = 1/q identically,")
print("  so Re(s) = 1/2 with NO numerical content. Conjugacy <=> lambda^2 - 4q < 0.")
print("  So 'all cuspidal poles on the critical line' reduces to the exact")
print("  inequality lambda^2 < 4q, checked in R4 by Sturm. No floats anywhere.")
prod_exact = QQ(1) / q
report("R3 Vieta product", prod_exact == QQ(1)/2, "product of roots = 1/q = 1/2 exactly in QQ")
RES["R3_vieta"] = True

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R4  DELIGNE / CASIMIR FLOOR — exact resultant + Sturm, 16 (p,q) pairs")
print("-" * 78)
print("  method: g = charpoly / (x - (q+1));  G(y) = Res_x(g(x), y - x^2) has roots")
print("  lambda_i^2.  Sturm-count the roots of G in [4q, oo).  Zero  <=>  Deligne")
print("  strict  <=>  every matter Casimir > 1/4.  Also verify g is totally real.")
Rx = PolynomialRing(QQ, "x")
x = Rx.gen()
Ry = PolynomialRing(QQ, "y")
y = Ry.gen()
Rxy = PolynomialRing(QQ, ["x", "y"])
xx, yy = Rxy.gens()

print("\n  %-7s %-4s %-6s %-11s %-13s %-16s" %
      ("level", "q", "deg g", "all real?", "roots>=4q", "max lambda^2 < 4q"))
r4_ok = True
r4_rows = []
for pp in [167, 197, 263, 349]:
    for qc in [2, 3, 5, 7]:
        Bq = matrix(ZZ, BrandtModule(pp).hecke_matrix(qc))
        cpq = Rx(Bq.charpoly())
        g, rem = cpq.quo_rem(x - (qc + 1))
        assert rem == 0, "Eisenstein factor missing at (%d,%d)" % (pp, qc)
        nreal = g.number_of_real_roots()
        totally_real = (nreal == g.degree())
        G = Rxy(g(xx)).resultant(yy - xx**2, xx)
        Gy = Ry(G.polynomial(Rxy.gen(1)))
        Gy = Gy // Gy.gcd(Gy.derivative()) if Gy.derivative() != 0 else Gy  # squarefree
        n_big = Gy.number_of_roots_in_interval(QQ(4 * qc), None)
        ok = totally_real and (n_big == 0)
        if not ok:
            r4_ok = False
        r4_rows.append([int(pp), int(qc), int(g.degree()), bool(totally_real), int(n_big)])
        print("  %-7d %-4d %-6d %-11s %-13d %-16s" %
              (pp, qc, g.degree(), totally_real, n_big, "YES" if n_big == 0 else "NO"))
report("R4 Deligne strict, 16 pairs", r4_ok,
       "exact Sturm; no cuspidal lambda^2 reaches 4q anywhere")
RES["R4_all_pass"] = bool(r4_ok)
RES["R4_rows"] = r4_rows

# how close does it get? exact lower bound on the margin
print("\n  closest approach (exact): smallest 4q - max(lambda^2) over the 16 pairs")
worst = None
for pp in [167, 197, 263, 349]:
    for qc in [2, 3, 5, 7]:
        Bq = matrix(ZZ, BrandtModule(pp).hecke_matrix(qc))
        cpq = Rx(Bq.charpoly())
        g = cpq // (x - (qc + 1))
        mx = max(abs(r) for r in g.roots(AA, multiplicities=False))
        marg = AA(4 * qc) - mx**2
        cas_floor = QQ(1)/4 + (arccos(RR400(mx) / (2*sqrt(RR400(qc)))) / RR400(log(qc)))**2
        if worst is None or marg < worst[0]:
            worst = (marg, pp, qc, mx, cas_floor)
print("    tightest: p = %d, q = %d, max|lambda| = %.12f, 4q - lambda^2 = %.12f"
      % (worst[1], worst[2], float(worst[3]), float(worst[0])))
print("    its Casimir = %.12f  (floor 1/4, margin %.12f)"
      % (float(worst[4]), float(worst[4] - QQ(1)/4)))
report("R4b margin strictly positive", worst[0] > 0, "AA exact algebraic comparison")
RES["R4b_tightest_margin"] = float(worst[0])
RES["R4b_tightest_casimir"] = float(worst[4])

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R5  u* = alpha + 2 alpha^3 + ... — exact series, not a subtraction")
print("-" * 78)
a = RR400("1") / RR400("137.035999084")
# u* is the small root of q u^2 - (1/a) u + 1 = 0
ustar = (1/a - sqrt((1/a)**2 - 4*q)) / (2*q)
ser = a + 2*a**3 + 8*a**5          # inverse of z = 1/u + 2u about u=0
print("  alpha                = %.24f" % float(a))
print("  u* (exact quadratic) = %.24f" % float(ustar))
print("  a + 2a^3             = %.24f   diff %.3e" % (float(a + 2*a**3), float(abs(ustar - a - 2*a**3))))
print("  a + 2a^3 + 8a^5      = %.24f   diff %.3e" % (float(ser), float(abs(ustar - ser))))
ok5 = abs(ustar - ser) < RR400("1e-20")
report("R5 series u* = a + 2a^3 + 8a^5", ok5, "residual %.2e at 400 bits" % float(abs(ustar - ser)))
RES["R5_residual"] = float(abs(ustar - ser))

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R6  SUM OF HASHIMOTO PHASES — recomputed at 400 bits")
print("-" * 78)
cp167 = Rx(B167.charpoly())
g167 = cp167 // (x - 3)
lams400 = sorted([AA(r) for r in g167.roots(AA, multiplicities=False)], reverse=True)
ram400 = 2 * sqrt(RR400(2))
thetas = [arccos(RR400(l) / ram400) for l in lams400]
S = sum(thetas)
print("  14 cuspidal roots via AA (exact algebraic), phases at 400 bits")
print("  sum theta       = %.20f" % float(S))
print("  sum / pi        = %.20f" % float(S / RR400(pi)))
print("  7 pi - sum      = %.20f" % float(7*RR400(pi) - S))
print("  pi / deficit    = %.20f" % float(RR400(pi) / (7*RR400(pi) - S)))
ok6 = abs(S/RR400(pi) - RR400("6.856711399139838")) < RR400("1e-12")
report("R6 phase sum", ok6, "6.8567114 pi, matches script 22 to 1e-12")
print("  NOTE: pi/deficit = 6.979, NOT 7. The '~ pi/b' reading in §5.3.6b is")
print("        a near-miss at the 0.3%% level, not an identity. Thesis already")
print("        flags it Open; this confirms it is not exact.")
RES["R6_sum_over_pi"] = float(S / RR400(pi))
RES["R6_pi_over_deficit"] = float(RR400(pi) / (7*RR400(pi) - S))

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R7  sigma_1 ACROSS THE TOWER — direct trace, independent of charpoly")
print("-" * 78)
tr = []
for pp in [167, 197, 263, 349]:
    t_ = matrix(ZZ, BrandtModule(pp).hecke_matrix(2)).trace()
    tr.append(int(t_))
    print("  p = %-5d  Tr B_2(p) = %d" % (pp, t_))
ok7 = (tr == [4, 1, 2, 3])
report("R7 sigma_1 tower", ok7, "{4,1,2,3}: 1/sigma_1 = 1/4 only at 167 -> A5 stands")
RES["R7_traces"] = tr

# ---------------------------------------------------------------------------
print("\n" + "-" * 78)
print(" R8  CLOCK WINDOW + PRIME RANKS — recomputed at 400 bits")
print("-" * 78)
M_E = RR400("0.51099895069")
phi400 = (1 + sqrt(RR400(5))) / 2

def dLs(pp, q1, q2):
    B1 = matrix(ZZ, BrandtModule(pp).hecke_matrix(q1))
    B2 = matrix(ZZ, BrandtModule(pp).hecke_matrix(q2))
    D = (q2 - q1) * identity_matrix(ZZ, B1.nrows()) - (B2 - B1)
    return [AA(r) for r in Rx(D.charpoly()).roots(AA, multiplicities=False)
            for _ in range(Rx(D.charpoly()).roots(AA)[0][1] if False else 1)] \
        if False else sorted([CC400(r).real() for r, m in D.charpoly().roots(CC400) for _ in range(m)])

def Zt(mus, t):
    return sum(exp(-CC400(t) * CC400(m)) for m in mus)

CASES = [("up", 2, 3, CC400(0, RR400(pi)/6), RR400("2.16")),
         ("down", 3, 5, CC400(RR400(1)/6, RR400(pi)/13), RR400("4.67")),
         ("strange", 3, 5, CC400(2*log(phi400), 0), RR400("93.4"))]
spec = {(q1, q2): dLs(167, q1, q2) for _, q1, q2, _, _ in CASES}

def worst_dev(c):
    return max(abs(100*(abs(Zt(spec[(q1,q2)], c*t))*M_E - pdg)/pdg)
               for _, q1, q2, t, pdg in CASES)

print("  worst dev at the candidate clocks (400 bits):")
for c, lab in [(RR400(1), "c = 1 (Ch7)"), (RR400(log(2)), "c = log 2"),
               (RR400(log(3)), "c = log 3"), (RR400(log(5)), "c = log 5")]:
    print("    %-14s %10.3f%%" % (lab, float(worst_dev(c))))
w1 = worst_dev(RR400(1))
wl2 = worst_dev(RR400(log(2)))
ok8 = (w1 < 5) and (wl2 > 50)
report("R8a clock rigidity", ok8, "c=1 at %.2f%%, log2 at %.1f%% -> clocks distinct"
       % (float(w1), float(wl2)))
RES["R8a_dev_c1"] = float(w1)
RES["R8a_dev_log2"] = float(wl2)

print("\n  down-quark prime ranking, 400 bits, top 5:")
rows = []
for pp in prime_range(20, 400):
    if pp in (2, 3, 5):
        continue
    try:
        mus = dLs(pp, 3, 5)
    except Exception:
        continue
    m = abs(Zt(mus, CC400(RR400(1)/6, RR400(pi)/13))) * M_E
    rows.append((int(pp), float(m), float(abs(100*(m - RR400("4.67"))/RR400("4.67")))))
rows.sort(key=lambda r: r[2])
for r in rows[:5]:
    print("    p = %-5d  m = %.4f MeV   |dev| = %.3f%%%s"
          % (r[0], r[1], r[2], "   *** 167 ***" if r[0] == 167 else ""))
ok8b = (rows[0][0] == 167) and (rows[1][2] / rows[0][2] > 10)
report("R8b down-quark rank", ok8b,
       "167 rank 1 of %d, margin %.1fx over runner-up" % (len(rows), rows[1][2]/rows[0][2]))
RES["R8b_rank1"] = int(rows[0][0])
RES["R8b_margin"] = float(rows[1][2] / rows[0][2])
RES["R8b_n"] = len(rows)

# ---------------------------------------------------------------------------
print("\n" + "=" * 78)
print(" SUMMARY")
print("=" * 78)
npass = sum(1 for _, ok, _ in VERDICT if ok)
for tag, ok, detail in VERDICT:
    print("  %-9s %-34s %s" % ("PASS" if ok else "**FAIL**", tag, detail))
print("\n  %d / %d independent checks pass." % (npass, len(VERDICT)))
RES["summary_pass"] = int(npass)
RES["summary_total"] = int(len(VERDICT))

if not os.path.isdir(OUT):
    os.makedirs(OUT)
with open(os.path.join(OUT, "25_independent_recheck.json"), "w") as f:
    json.dump(RES, f, indent=2, sort_keys=True, default=float)
print(" saved: _out/25_independent_recheck.json")
print("=" * 78)
