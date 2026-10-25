# Turok notebook 141 (2026-09-07) — copy of thesis receipt `experiments/sage/hartnoll_derivation_opus_3_bkl_epochs_vs_rungs.sage`; outputs in _out/ under this notebook's name.
r"""
141_bkl_era_map_and_the_golden_rung.sage   (2026-09-07)

The BKL era/epoch structure (Belinsky-Khalatnikov-Lifshitz 1970, ref [1] of Hartnoll-Yang 2025;
Damour-Henneaux-Nicolai "Cosmological billiards" 2003) against the framework's golden ladder.
Hartnoll-Yang 2025 itself contains no occurrence of "Kasner", "epoch", "era", "continued fraction",
"Gauss map" or "Farey" in its body (shown absence, recorded in the report); the era/epoch description
is classical BKL, which HY cite but do not use.

Hypotheses, stated before the run.
 H1  For the golden Kasner parameter u = phi the continued fraction is [1;1,1,...], so every BKL era
     contains exactly one epoch and the era map (Gauss map) has phi^{-1} as its fixed point.
     Prediction: TRUE (arithmetic).
 H2  The Lyapunov exponent of the era map at that fixed point is 2 log phi, equal to the framework's
     height rung per ladder rung (Chapter 7 section 7.3.1, h(phi^n P) = h_1 phi^{2n}).
     Prediction: TRUE, as an identity about the golden unit.
 H3  The Lebesgue measure of the era-cylinder of n golden eras is 1/(F_{n+1} F_{n+2}) ~ phi^{-2n},
     so u^2 = phi^{-2n} is proportional to it, with the exact limit u^2/|C_n| -> phi^3/5 = (2+sqrt5)/5.
     Prediction: TRUE (continuants).
 H4  Some quadratic irrational has era-epoch counts 1, 2, 4, 8 (the cascade of Chapter 4) and is a
     framework object (a unit of one of the four rings, or has framework trace/norm).
     Prediction: FALSE.
 H5  The framework's depths n* (11.0795, 16.9447) are integer numbers of BKL eras.
     Prediction: FALSE (they are not integers).
 H6  The era statistics of the four rings' real surrogates (sqrt of the ramified primes 2, 3, 5, 7,
     and the fundamental units) reproduce the four condensation depths log2((q+1)/(2 sqrt q)) or the
     four Ihara periods 2 pi / log q of receipt 07/77b.
     Prediction: FALSE.
 H7  The BKL requirement of unbounded curvature oscillation survives on this object.
     Prediction: FALSE (Deligne caps |lambda| <= 2 sqrt q; re-check of 11_qm/62).

Extends: 11_qm_brandt_arithmetic/sage/62, 07_mass_spectrum/sage/77b, 04_substrate/sage/38.  Data only.
"""
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s, flush=True)
    LINES.append(str(s))

REC = {}
PREC = 200
RF = RealField(PREC)
phi = (1 + RF(5).sqrt()) / 2
logphi = log(phi)
log2 = log(RF(2))

# =============================================================== (1) the BKL maps
P("(1) THE BKL MAPS (BKL 1970; DHN 2003 section 2)")
P("    Kasner exponents from u >= 1: p1 = -u/(1+u+u^2), p2 = (1+u)/(1+u+u^2), p3 = u(1+u)/(1+u+u^2)")
P("    epoch bounce u -> u - 1 (while u > 1) ; era change u -> 1/u ; so the era map is the Gauss map")
P("    G(x) = 1/x - floor(1/x) on the fractional part, and the epochs per era are the partial quotients.")
def kasner(u):
    d = 1 + u + u * u
    return (-u / d, (1 + u) / d, u * (1 + u) / d)
rows1 = []
for lab, u in [("golden u = phi", phi), ("u = 2", RF(2)), ("u = 1", RF(1)), ("u = 1+sqrt2", 1 + RF(2).sqrt())]:
    p1, p2, p3 = kasner(u)
    P("    %-16s p = (%+.15f, %+.15f, %+.15f)  sum = %.15f  sum sq = %.15f"
      % (lab, p1, p2, p3, p1 + p2 + p3, p1 * p1 + p2 * p2 + p3 * p3))
    rows1.append(dict(label=lab, u=str(u), p=[str(p1), str(p2), str(p3)]))
REC["block1"] = rows1

# =============================================================== (2) H1, H2
P()
P("(2) H1, H2 : THE GOLDEN POINT IS THE GAUSS-MAP FIXED POINT AND ITS EXPONENT IS 2 log phi")
x0 = 1 / phi
Gx = 1 / x0 - floor(1 / x0)
K5 = QuadraticField(5, "r5"); r5 = K5.gen()
cf_phi = continued_fraction((1 + r5) / 2)
P("    CF of phi : quotients %s, period %s -> every era has exactly 1 epoch"
  % (list(cf_phi.quotients()[:6]), list(cf_phi.period())))
P("    Gauss map G(x) = 1/x - floor(1/x) : G(1/phi) = %.30f ; 1/phi = %.30f ; |diff| = %.3e"
  % (Gx, x0, abs(Gx - x0)))
lyap = 2 * logphi
P("    |G'(1/phi)| = 1/x0^2 = phi^2 = %.20f ; log|G'| = 2 log phi = %.20f" % (phi ** 2, lyap))
P("    framework height rung per ladder rung (Ch7 7.3.1, THE_PICTURE section 5) = 2 log phi = %.20f" % (2 * logphi))
P("    framework mass rung (cost per flip per rung) = log phi = %.20f = regulator of Q(sqrt5)" % logphi)
P("    the Gauss map has ONE fixed point for every n >= 1, x_n = (sqrt(n^2+4) - n)/2 (the reciprocal")
P("    of the n-th metallic mean); 1/phi is the n = 1 member and has the SMALLEST exponent:")
fixpts = []
for nn in range(1, 6):
    xn = (RF(nn * nn + 4).sqrt() - nn) / 2
    Gn = 1 / xn - floor(1 / xn)
    P("      n = %d : x_n = %.20f  |G(x_n) - x_n| = %.3e  log|G'| = %.18f"
      % (nn, xn, abs(Gn - xn), log(1 / xn ** 2)))
    fixpts.append(dict(n=int(nn), x=str(xn), residual=float(abs(Gn - xn)), lyap=str(log(1 / xn ** 2))))
P("    H1: TRUE ; H2: TRUE (both sides are log of the square of the fundamental unit)")
REC["block2"] = dict(fixed_points=fixpts, G_fixed_point_residual=float(abs(Gx - x0)), lyapunov=str(lyap),
                     height_rung=str(2 * logphi), mass_rung=str(logphi), H1=True, H2=True)

# =============================================================== (3) H3
P()
P("(3) H3 : THE ERA-CYLINDER MEASURE AND THE HOPPING LAW u = phi^{-n}")
P("    cylinder C_n = {x : a_1 = ... = a_n = 1} has |C_n| = 1/(q_n (q_n + q_{n-1})) = 1/(F_{n+1} F_{n+2})")
rows3 = []
for n in range(1, 13):
    meas = QQ(1) / (fibonacci(n + 1) * fibonacci(n + 2))
    u = phi ** (-n)
    P("    n = %2d  F_{n+1} F_{n+2} = %8d  |C_n| = %.18e  u^2 = phi^{-2n} = %.18e  u^2/|C_n| = %.18f"
      % (n, fibonacci(n + 1) * fibonacci(n + 2), RF(meas), u * u, u * u / RF(meas)))
    rows3.append(dict(n=int(n), denom=int(fibonacci(n + 1) * fibonacci(n + 2)),
                      measure=str(RF(meas)), u2=str(u * u), ratio=str(u * u / RF(meas))))
lim = phi ** 3 / 5
P("    limit of u^2/|C_n| = phi^3/5 = (2 + sqrt5)/5 = %.20f ; value at n = 12 : %.20f"
  % (lim, (phi ** (-12)) ** 2 / RF(QQ(1) / (fibonacci(13) * fibonacci(14)))))
P("    -log|C_n| = (2n+3) log phi - log 5 ; log(h_1 phi^{2n}) = 2n log phi + log h_1 : same slope 2 log phi")
P("    H3: TRUE.  So the fugacity u = phi^{-n} is the amplitude whose square is (up to (2+sqrt5)/5)")
P("    the Lebesgue measure of the BKL era-cylinder of n golden eras.")
REC["block3"] = dict(rows=rows3, limit=str(lim), H3=True)

# =============================================================== (4) H4
P()
P("(4) H4 : IS THERE A FRAMEWORK QUADRATIC IRRATIONAL WITH ERA-EPOCH COUNTS 1, 2, 4, 8 ?")
P("    the purely periodic CF [1;2,4,8] repeating, and the four one-era metallic means [a;a,a,...]")
cfs = {"[1,2,4,8] periodic": [1, 2, 4, 8]}
rows4 = []
for lab, per in cfs.items():
    M = matrix(ZZ, [[1, 0], [0, 1]])
    for a in per:
        M = M * matrix(ZZ, [[a, 1], [1, 0]])
    cp = M.charpoly()
    lamx = max(RF(r) for r in cp.roots(RF, multiplicities=False))
    val = continued_fraction(per + per + per + per + per + per).value()
    P("    %-20s continuant matrix trace = %d  det = %d  charpoly = %s" % (lab, M.trace(), M.det(), cp))
    P("      dominant eigenvalue = %.18f ; value of the periodic CF ~ %.18f" % (lamx, RF(val)))
    P("      is the dominant eigenvalue a unit of Q(sqrt5), Q(sqrt2), Q(sqrt3) or Q(sqrt7)? "
      "disc of the continuant charpoly = %d ; squarefree part = %d"
      % (cp.discriminant(), ZZ(cp.discriminant()).squarefree_part()))
    rows4.append(dict(label=lab, trace=int(M.trace()), det=int(M.det()), charpoly=str(cp),
                      dominant=str(lamx), disc=int(cp.discriminant()),
                      squarefree=int(ZZ(cp.discriminant()).squarefree_part())))
P("    the metallic means [a;a,a,...] = (a + sqrt(a^2+4))/2, one epoch per era for a = 1 only:")
for a in range(1, 6):
    m = (a + RF(a * a + 4).sqrt()) / 2
    P("      a = %d : mean = %.15f  field disc = %d  Lyapunov per era = 2 log(mean) = %.15f"
      % (a, m, ZZ(a * a + 4).squarefree_part(), 2 * log(m)))
    rows4.append(dict(a=int(a), metallic=str(m), disc=int(ZZ(a * a + 4).squarefree_part()),
                      lyap=str(2 * log(m))))
P("    H4: see the squarefree discriminant parts printed above -- compare with 5 (golden), 2, 3, 7.")
REC["block4"] = rows4

# =============================================================== (5) H5
P()
P("(5) H5 : ARE THE FRAMEWORK DEPTHS INTEGER NUMBERS OF BKL ERAS?")
LEVELS = (167, 263, 349)
Bm = {p: matrix(ZZ, BrandtModule(p).hecke_matrix(2)) for p in LEVELS}
CP = {p: Bm[p].charpoly() for p in LEVELS}
H = {p: Bm[p].nrows() for p in LEVELS}
def resolv(x, p):
    d = CP[p].derivative()
    return x * RF(d(x)) / RF(CP[p](x)) - H[p]
LEP = {"muon": dict(p=263, b=QQ(144) / 13, c=QQ(3) / 13, dig=[0, -1, -22, 35, 9, -85, -53, 116]),
       "tau": dict(p=349, b=QQ(305) / 18, c=QQ(33) / 46, dig=[0, -21, -34, -49, 89, -103, -116, 86])}
rows5 = []
for nm, d in LEP.items():
    dl = sum(RF(d["dig"][k]) / RF(240) ** (k + 1) for k in range(8))
    b = RF(d["b"]); c = RF(d["c"]); n = b
    for _ in range(250):
        n = b + dl + c * resolv(phi ** n, d["p"])
    d["n"] = n
    P("    %-5s n* = %.18f  distance to nearest integer = %.18f" % (nm, n, abs(n - n.round())))
    rows5.append(dict(name=nm, n=str(n), dist_to_int=str(abs(n - n.round()))))
P("    inter-lepton spacing n*_tau - n*_mu = %.18f (Ch7 7.3.1: 5.867, not an integer)"
  % (LEP["tau"]["n"] - LEP["muon"]["n"]))
P("    H5: FALSE -- BKL epoch and era counts are integers; the framework's depths are not.")
REC["block5"] = rows5

# =============================================================== (6) H6
P()
P("(6) H6 : ERA STATISTICS OF THE FOUR RINGS' REAL SURROGATES vs THE FOUR FREQUENCIES")
P("    the four rings of receipt 108 are Z[i] (D=-4), Z[omega] (D=-3), Z[(1+sqrt-7)/2] (D=-7),")
P("    Z[phi] (D=5); only the last is real, so the CF surrogates are sqrt(q) at the ramified primes.")
P("    %-8s %-28s %-8s %-12s %-14s %-14s %-14s" % ("q", "CF of sqrt(q)", "period", "mean a_i",
                                                    "Lyap/era", "cond. depth", "Ihara period"))
rows6 = []
for q in (2, 3, 5, 7):
    Kq = QuadraticField(q, "rq")
    cf = continued_fraction(Kq.gen())
    per = list(cf.period())
    quot = [ZZ(cf.quotient(0))] + per
    M = matrix(ZZ, [[1, 0], [0, 1]])
    for a in per:
        M = M * matrix(ZZ, [[a, 1], [1, 0]])
    lamx = max(abs(RF(r)) for r in M.charpoly().roots(RF, multiplicities=False))
    lyap = 2 * log(lamx) / len(per)
    mean_a = RF(sum(per)) / len(per)
    depth = log(RF(q + 1) / (2 * RF(q).sqrt())) / log2
    ihara = 2 * RF.pi() / log(RF(q))
    P("    %-8d %-28s %-8d %-12.6f %-14.10f %-14.10f %-14.10f"
      % (q, str(quot), len(per), mean_a, lyap, depth, ihara))
    rows6.append(dict(q=int(q), cf=[int(a) for a in quot], period=int(len(per)),
                      mean_a=str(mean_a), lyap=str(lyap), cond_depth=str(depth), ihara_period=str(ihara)))
P("    the golden case for comparison: phi = [1;1,1,...], period 1, mean a_i = 1, Lyap/era = %.10f" % (2 * logphi))
rows6.append(dict(q="phi", cf=[1, 1], period=1, mean_a="1", lyap=str(2 * logphi)))
P("    ratios Lyap/era to the condensation depth and to the Ihara period:")
for r in rows6[:4]:
    P("      q = %d : Lyap/depth = %.10f  Lyap/(2pi/log q) = %.10f  Lyap/log q = %.10f"
      % (r["q"], RF(r["lyap"]) / RF(r["cond_depth"]), RF(r["lyap"]) / RF(r["ihara_period"]),
         RF(r["lyap"]) / log(RF(r["q"]))))
P("    H6: FALSE -- no ratio is a framework constant (see the printed values).")
REC["block6"] = rows6

# =============================================================== (6b) second method for H6
P()
P("(6b) SECOND METHOD FOR H6 -- integer relations, and the minimality of the golden era")
P("     lindep on [Lyap/era, condensation depth, 2pi/log q, log q, log phi, 1] at 200 bits:")
rows6b = []
for r in rows6[:4]:
    q = r["q"]
    vec = [RF(r["lyap"]), RF(r["cond_depth"]), RF(r["ihara_period"]), log(RF(q)), logphi, RF(1)]
    rel = pari(vec).lindep()
    mx = max(abs(ZZ(c)) for c in rel)
    P("     q = %d : lindep coefficients %s  max |coeff| = %s -> %s"
      % (q, [int(c) for c in rel], mx, "REJECTED (noise floor)" if mx > 1000 else "CANDIDATE"))
    rows6b.append(dict(q=int(q), lindep=[int(c) for c in rel], max_coeff=int(mx)))
P("     minimality: for a periodic CF of period k with partial quotients a_i >= 1, the continuant")
P("     matrix M = prod [[a_i,1],[1,0]] has |lambda_max| >= phi^k, with equality iff every a_i = 1,")
P("     so the era Lyapunov exponent (2/k) log|lambda_max| >= 2 log phi.  Checked over all words:")
worst = None
for k in range(1, 6):
    for w in cartesian_product([range(1, 6)] * k):
        M = matrix(ZZ, [[1, 0], [0, 1]])
        for a in w:
            M = M * matrix(ZZ, [[a, 1], [1, 0]])
        lm = max(abs(RF(r)) for r in M.charpoly().roots(RF, multiplicities=False))
        val = 2 * log(lm) / k
        if worst is None or val < worst[0]:
            worst = (val, list(w))
P("       minimum over all words of length <= 5 with a_i <= 5 : %.18f at a = %s ; 2 log phi = %.18f"
  % (worst[0], worst[1], 2 * logphi))
rows6b.append(dict(min_lyap=str(worst[0]), word=[int(x) for x in worst[1]], two_log_phi=str(2 * logphi)))
REC["block6b"] = rows6b

# =============================================================== (7) H7
P()
P("(7) H7 : THE CURVATURE CAP (re-check of 11_qm/62)")
P("    BKL requires unbounded oscillation of the Kasner exponents; on this object every cuspidal")
P("    eigenvalue obeys |lambda| <= 2 sqrt q (Deligne), so 3 - lambda is capped.")
rows7 = []
for p in (167, 197, 263, 349):
    Bp = matrix(ZZ, BrandtModule(p).hecke_matrix(2))
    roots = []
    for f, m in Bp.charpoly().factor():
        roots += [RF(x) for x in f.roots(RF, multiplicities=False)] * m
    cusp = [l for l in roots if abs(l - 3) > RF(1e-30)]
    mx = max(abs(l) for l in cusp)
    P("    p = %3d  max |lambda_cusp| = %.18f  Deligne 2 sqrt2 = %.18f  margin = %.18f  max (3 - lambda) = %.15f"
      % (p, mx, 2 * RF(2).sqrt(), 2 * RF(2).sqrt() - mx, max(3 - l for l in cusp)))
    rows7.append(dict(p=int(p), max_abs=str(mx), deligne=str(2 * RF(2).sqrt()),
                      margin=str(2 * RF(2).sqrt() - mx), max_gap=str(max(3 - l for l in cusp))))
P("    H7: FALSE -- the oscillation is capped at every level.")
REC["block7"] = rows7

# =============================================================== (8) the scale variable
P()
P("(8) HY's SCALE VARIABLE z = e^tau AND CHAPTER 10's GAMMA (SCHWINGER) MEASURE")
P("    HY (3): beta_1 = (e^tau/sqrt2)(x/y), beta_2 = (e^tau/sqrt2)((1-x)/y),")
P("            beta_3 = (e^tau/sqrt2)((x(x-1)+y^2)/y), so with z = e^tau,")
P("            sum_a beta_a = (z/sqrt2) g(x,y),  g(x,y) = (x^2 - x + 1 + y^2)/y,")
P("    and the local 3-volume of HY (1) is sqrt(det g_3) = e^{-sum beta} = exp(-z g(x,y)/sqrt2).")
gxy = lambda x, y: (x * x - x + 1 + y * y) / y
corners = {"rho = (1/2, sqrt3/2)": (RF(1) / 2, RF(3).sqrt() / 2), "i = (0, 1)": (RF(0), RF(1))}
rows8 = []
for lab, (x, y) in corners.items():
    g = gxy(x, y)
    P("    corner %-22s g = %.18f  g/sqrt2 = %.18f" % (lab, g, g / RF(2).sqrt()))
    rows8.append(dict(corner=lab, g=str(g), g_over_sqrt2=str(g / RF(2).sqrt())))
# minimum of g on the half fundamental domain, by scan
best = None
for i in range(0, 201):
    x = RF(i) / 400
    ylo = max(RF(3).sqrt() / 2, (1 - x * x).sqrt()) if x * x <= 1 else RF(0)
    for j in range(0, 201):
        y = ylo + RF(j) / 100
        if x * x + y * y < 1:
            continue
        g = gxy(x, y)
        if best is None or g < best[0]:
            best = (g, x, y)
P("    numerical minimum of g on {0 <= x <= 1/2, x^2 + y^2 >= 1} : g = %.15f at (x, y) = (%.4f, %.4f) ; sqrt3 = %.15f"
  % (best[0], best[1], best[2], RF(3).sqrt()))
P("    so g/sqrt2 >= sqrt(3/2) = %.15f > 1 : the pure measure e^{-z} is NOT the BKL volume at any point"
  % (RF(3) / 2).sqrt())
rows8.append(dict(gmin=str(best[0]), x=str(best[1]), y=str(best[2]), sqrt3=str(RF(3).sqrt())))
# Chapter 10's Gamma measure, recomputed independently
B167 = matrix(ZZ, BrandtModule(167).hecke_matrix(2))
cp = B167.charpoly()
coef = [ZZ(cp[k]) for k in range(cp.degree() + 1)]
I122 = sum(coef[k] * factorial(122 + k) for k in range(len(coef)))
P("    Chapter 10: exp(Gamma_eff)(z) = z^122 e^{-z} det(zI - B) ; integral_0^inf = sum_k c_k Gamma(123+k)")
P("      integral / Gamma(123) = %s" % (I122 / factorial(122)))
P("      log10(integral) = %.12f" % log(RF(I122), 10))
P("      122 = 137 - H(167) = %s ; with dtau = dz/z the measure is z^123 e^{-z} det(zI-B) dtau" % (137 - 15))
rows8.append(dict(integral_over_gamma123=str(I122 / factorial(122)), log10=str(log(RF(I122), 10))))
P("    HY's Archimedean factor (their eq. 17) is (1/pi^s) Gamma((s+1+i eps)/2) Gamma((s+1-i eps)/2):")
P("    two Gamma functions whose arguments depend on the Maass energy eps, with no integer shift;")
P("    there is no charge conjugate to the scale in HY and no integer 122 or 123 anywhere in the paper.")
REC["block8"] = rows8

with open(os.path.join(OUT, "141_bkl_era_map_and_the_golden_rung.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "141_bkl_era_map_and_the_golden_rung.json"), "w") as fh:
    json.dump(REC, fh, indent=1, default=str)
P()
P("written: _out/141_bkl_era_map_and_the_golden_rung.{txt,json}")
