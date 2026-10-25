# Turok notebook 140 (2026-09-07) — copy of thesis receipt `experiments/sage/hartnoll_derivation_opus_1_witten_index_at_167.sage`; outputs in _out/ under this notebook's name.
r"""
140_hartnoll_yang_witten_index_is_the_pencil.sage   (2026-09-07)

Hartnoll-Yang 2025 (arXiv 2502.02661) sections 6.1, 6.2, 6.3 evaluated on the framework's
actual finite mode set at the single Hecke place q = 2, at levels 167, 197, 263, 349, and on
a large-level control (1009) extending 11_qm_brandt_arithmetic/sage/84_seam_numerics.sage (1).

Blocks.
 (1) HY (78)-(80) local factor from the framework's Satake angles: for each eigenvalue
     lambda_a of B_2(p), theta_a = arccos(lambda_a / (2 sqrt 2)), r = sqrt2 t, t = 2^-s;
     1 - 2 r cos theta_a + r^2 == 1 - lambda_a t + 2 t^2.
 (2) HY (99)-(100) charged-fermion Witten index at the place 2, W(t) = prod_a (1 - 2 r cos theta_a + r^2),
     against det(I - t B + 2 t^2 I), exactly in Q[t]; and det(I - u B) = W / (1 + 2 t^2)^H under
     u = t/(1+2t^2).
 (3) HY (90)-(91)-(93) averaged log at p = 2: (1/H_cusp) sum_a log(1 - lambda_a t + 2 t^2) against
     -((p-1)/2) log(1 - r^2/p) at p = 2, and against the Kesten-McKay integral (HY 88), evaluated at
     s = s*_muon, s*_tau, s_alpha and at three fixed s.
 (4) The orbit-side Witten index: det(I - uB) = prod_d (1 - u^d)^{pi_d} with pi_d the prime directed
     flip-orbit counts of receipt 170; and the elementary/complete symmetric duality
     (sum_k (-1)^k e_k u^k)(sum_k h_k u^k) = 1.
 (5) The lepton potential's determinant term as -(c/log phi) log W + (c/log phi) H log(1 + 2 t^2),
     at both roots, against 11_qm_brandt_arithmetic/sage/143 (iii).

Extends: 11_qm_brandt_arithmetic/sage/84 (1), 07_mass_spectrum/sage/77, 11_qm/143, 11_qm/163, 11_qm/170,
10_sm_lagrangian/sage/11.  Data only.
"""
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
LINES = []
def P(s=""):
    print(s, flush=True)
    LINES.append(str(s))

REC = {}
PREC = 320
RF = RealField(PREC)
CF = ComplexField(PREC)
phi = (1 + RF(5).sqrt()) / 2
logphi = log(phi)
log2 = log(RF(2))

LEV = {167: 15, 197: 17, 263: 23, 349: 29}
Bm = {p: matrix(ZZ, BrandtModule(p).hecke_matrix(2)) for p in LEV}
CP = {p: Bm[p].charpoly() for p in LEV}
H = {p: Bm[p].nrows() for p in LEV}

def resolv(x, p):
    """Tr[B (xI - B)^-1] = x P'(x)/P(x) - H, from the exact integer charpoly."""
    Pp = CP[p]; d = Pp.derivative()
    return x * RF(d(x)) / RF(Pp(x)) - H[p]

def s_of_x(x):
    """x = 2^s + 2^{1-s}, principal branch x >= 2 sqrt 2."""
    return log((x + (x * x - 8).sqrt()) / 2) / log2

# ---------------------------------------------------------------- the three roots
LEP = {
    "muon": dict(p=263, b=QQ(144) / 13, c=QQ(3) / 13,
                 dig=[0, -1, -22, 35, 9, -85, -53, 116]),
    "tau":  dict(p=349, b=QQ(305) / 18, c=QQ(33) / 46,
                 dig=[0, -21, -34, -49, 89, -103, -116, 86]),
}
for nm, d in LEP.items():
    dl = sum(RF(d["dig"][k]) / RF(240) ** (k + 1) for k in range(8))
    b = RF(d["b"]); c = RF(d["c"]); n = b
    for _ in range(300):
        n = b + dl + c * resolv(phi ** n, d["p"])
    d["delta"] = dl; d["n"] = n; d["x"] = phi ** n
    d["s"] = s_of_x(d["x"]); d["t"] = RF(2) ** (-d["s"]); d["u"] = 1 / d["x"]

C_ALPHA = [1, -2, 16, -8, -97, 113, 35, -26]
delta_a = sum(RF(C_ALPHA[k]) / RF(240) ** (k + 1) for k in range(8))
z = RF(137)
for _ in range(300):
    z = RF(137) + delta_a + resolv(z, 167)
ALPHA = dict(p=167, x=z, s=s_of_x(z), t=RF(2) ** (-s_of_x(z)), u=1 / z)

P("roots (exact charpoly, %d bits)" % PREC)
for nm in ("muon", "tau"):
    d = LEP[nm]
    P("  %-5s p=%3d  n* = %.20f  x = %.15f  s = %.15f  t = %.18f  u = %.18f"
      % (nm, d["p"], d["n"], d["x"], d["s"], d["t"], d["u"]))
P("  alpha  p=167  x = %.20f  s = %.15f  t = %.18f  u = %.18f"
  % (ALPHA["x"], ALPHA["s"], ALPHA["t"], ALPHA["u"]))
REC["roots"] = {nm: {k: str(LEP[nm][k]) for k in ("n", "x", "s", "t", "u", "delta")} for nm in LEP}
REC["roots"]["alpha"] = {k: str(ALPHA[k]) for k in ("x", "s", "t", "u")}

# =====================================================================  (1)
P()
P("(1) HY (78)-(80): THE SATAKE ANGLE AS THE IMAGINARY CHEMICAL POTENTIAL, PLACE q = 2")
P("    lambda_a = 2 sqrt2 cos theta_a ;  r = sqrt2 t ;  HY factor 1 - 2 r cos theta + r^2")
rows1 = []
for p in (167, 263, 349):
    cp = CP[p]
    roots = []
    for f, m in cp.factor():
        roots += [RF(x) for x in f.roots(RF, multiplicities=False)] * m
    roots = sorted(roots)
    t = LEP["muon"]["t"] if p == 263 else (LEP["tau"]["t"] if p == 349 else ALPHA["t"])
    r = RF(2).sqrt() * t
    inband = [l for l in roots if abs(l) <= 2 * RF(2).sqrt()]
    worst = RF(0)
    for l in inband:
        th = arccos(l / (2 * RF(2).sqrt()))
        lhs = 1 - 2 * r * cos(th) + r * r
        rhs = 1 - l * t + 2 * t * t
        worst = max(worst, abs(lhs - rhs))
    P("  p = %3d  H = %2d  roots found = %2d  in-band (|lam| <= 2sqrt2) = %2d  max |HY factor - Ihara factor| = %.3e"
      % (p, H[p], len(roots), len(inband), worst))
    rows1.append(dict(p=int(p), H=int(H[p]), n_roots=int(len(roots)),
                      n_inband=int(len(inband)), max_diff=float(worst)))
REC["block1"] = rows1

# =====================================================================  (2)
P()
P("(2) HY (99)-(100): THE CHARGED-FERMION WITTEN INDEX AT THE PLACE 2 IS THE BASS-HASHIMOTO PENCIL")
Rt = PolynomialRing(QQ, "t"); tt = Rt.gen()
Ru = PolynomialRing(QQ, "u"); uu = Ru.gen()
rows2 = []
for p in LEV:
    Bq = Bm[p]; n = H[p]
    W = (identity_matrix(Rt, n) - tt * Bq.change_ring(Rt) + 2 * tt ** 2 * identity_matrix(Rt, n)).det()
    # W as an explicit product over the eigen-factors of the charpoly (Frobenius pairs)
    prod_check = Rt(1)
    for f, m in CP[p].factor():
        g = Rt(0)
        # substitute lam -> the pencil: prod over roots of f of (1 - lam t + 2 t^2)
        # = t^{deg f} * f((1 + 2 t^2)/t)   up to leading coefficient (f monic)
        deg = f.degree()
        g = Rt(sum(f[k] * (1 + 2 * tt ** 2) ** k * tt ** (deg - k) for k in range(deg + 1)))
        prod_check *= g ** m
    ok_pencil = bool(W == prod_check)
    # linear determinant from the pencil under u = t/(1+2t^2)
    S = PolynomialRing(QQ, "T"); T = S.gen()
    lhs = (identity_matrix(S, n) - T * Bq.change_ring(S)).det()          # det(I - uB) in u=T
    # substitute T = t/(1+2t^2) and clear the denominator (1+2t^2)^H
    Ft = Rt.fraction_field()
    subbed = sum(lhs[k] * (tt / (1 + 2 * tt ** 2)) ** k for k in range(lhs.degree() + 1))
    ok_jac = bool(Ft(subbed) * Ft((1 + 2 * tt ** 2) ** n) == Ft(W))
    P("  p = %3d  H = %2d  deg W = %2d   W == prod_a (1 - lam_a t + 2t^2) : %s   det(I-uB) == W/(1+2t^2)^H : %s"
      % (p, n, W.degree(), ok_pencil, ok_jac))
    rows2.append(dict(p=int(p), H=int(n), degW=int(W.degree()),
                      pencil_is_product=bool(ok_pencil), jacobian_identity=bool(ok_jac)))
P("  => HY's charged fermions (their eq. 100, one 4-state Fock space per index) at the single place 2,")
P("     with the level's H modes in the role of HY's primes, have Witten index det(I - tB + 2t^2 I).")
P("     The lepton Grassmann determinant det(I - uB) is that index divided by the Jacobian (1+2t^2)^H.")
REC["block2"] = rows2

# =====================================================================  (3)
P()
P("(3) HY (88)/(90)/(91): THE AVERAGE OVER MODES AT ONE PLACE vs HY's AVERAGE OVER STATES")
P("    HY average over k at fixed p ; framework sum over modes a at fixed q = 2.")
P("    HY (91) at p = 2:  <log(1 - c r + r^2)> = -((p-1)/2) log(1 - r^2/p) = -(1/2) log(1 - t^2)")

def km_mu(x, p=2):
    x = RDF(x)
    if abs(x) >= 2:
        return RDF(0)
    sp = sqrt(RDF(p))
    return (1 + p) * sqrt(4 - x * x) / (2 * RDF.pi() * ((sp + 1 / sp) ** 2 - x * x))

def km_avg_log(t):
    """int mu_2(x) log(1 - x*(sqrt2 t) + 2t^2) dx  -- HY (90) integrand at p = 2."""
    r = RDF(sqrt(RDF(2)) * RDF(t))
    v, _ = numerical_integral(lambda x: km_mu(x) * log(1 - x * r + r * r), -2, 2)
    return RDF(v)

def cusp_pencil(p, t):
    """prod over cuspidal eigenvalues of (1 - lam t + 2t^2), from the exact charpoly / (X - 3)."""
    S = CP[p].parent(); X = S.gen()
    q, rem = CP[p].quo_rem(X - 3)
    assert rem == 0
    d = q.degree()
    return RF(sum(RF(q[k]) * (1 + 2 * t * t) ** k * t ** (d - k) for k in range(d + 1))), d

def cusp_avg_log(p, t):
    v, d = cusp_pencil(p, t)
    return log(v) / RF(d)

P("  %-8s %-10s %-22s %-22s %-22s %-12s %-12s" % ("level", "s", "mode avg (cusp)", "HY (91) at p=2",
                                                  "Kesten-McKay int", "|mode-HY|", "-(trB-3)t/H_c"))
rows3 = []
s_list = [("s*_muon", LEP["muon"]["s"]), ("s*_tau", LEP["tau"]["s"]),
          ("s_alpha", ALPHA["s"]), ("s=1.5", RF(1.5)), ("s=3", RF(3)), ("s=6", RF(6))]
for p in (167, 263, 349):
    trB = ZZ(Bm[p].trace()); Hc = H[p] - 1
    for lab, s in s_list:
        t = RF(2) ** (-s)
        ma = cusp_avg_log(p, t)
        hy = -(RF(1) / 2) * log(1 - t * t)
        km = RF(km_avg_log(t))
        lead = -RF(trB - 3) * t / RF(Hc)
        P("  %-8d %-10s %-22.15f %-22.15f %-22.15f %-12.3e %-12.3e"
          % (p, lab, ma, hy, km, abs(ma - hy), lead))
        rows3.append(dict(p=int(p), trB=int(trB), s_label=lab, s=str(s), mode_avg=str(ma),
                          hy91=str(hy), km_integral=str(km), diff=float(ma - hy), leading=float(lead)))
P("  the signed deviation (mode avg - HY(91)) against its leading term -(tr B - 3) t / H_cusp:")
for p in (167, 263, 349):
    trB = ZZ(Bm[p].trace()); Hc = H[p] - 1
    for lab, s in [("s*_muon", LEP["muon"]["s"]), ("s*_tau", LEP["tau"]["s"]), ("s_alpha", ALPHA["s"])]:
        t = RF(2) ** (-s)
        dev = cusp_avg_log(p, t) + (RF(1) / 2) * log(1 - t * t)
        lead = -RF(trB - 3) * t / RF(Hc)
        P("    p = %3d  tr B = %d  H_cusp = %2d  %-8s dev = %+.18e  lead = %+.18e  ratio = %.12f"
          % (p, trB, Hc, lab, dev, lead, dev / lead))
        rows3.append(dict(p=int(p), s_label=lab + "_dev", dev=str(dev), lead=str(lead),
                          ratio=float(dev / lead)))
# large-level control (extends receipt 84's KS test to the log-average itself)
P("  large-level control (extends 11_qm/84 (1)):")
for Nc in (1009, 2003):
    Bc = matrix(ZZ, BrandtModule(Nc).hecke_matrix(2)); nc = Bc.nrows()
    trc = ZZ(Bc.trace())
    cpc = Bc.charpoly(); Xc = cpc.parent().gen()
    qc, remc = cpc.quo_rem(Xc - 3)
    assert remc == 0
    dq = qc.degree()
    for lab, s in [("s=1.5", RF(1.5)), ("s=3", RF(3)), ("s=6", RF(6))]:
        t = RF(2) ** (-s)
        v = RF(sum(RF(qc[k]) * (1 + 2 * t * t) ** k * t ** (dq - k) for k in range(dq + 1)))
        ma = log(v) / RF(dq)
        hy = -(RF(1) / 2) * log(1 - t * t)
        lead = -RF(trc - 3) * t / RF(dq)
        P("    N = %5d  H_cusp = %4d  tr B = %4d  %-6s mode avg = %.15f  HY(91) = %.15f  dev = %+.3e  lead = %+.3e"
          % (Nc, dq, trc, lab, ma, hy, ma - hy, lead))
        rows3.append(dict(p=int(Nc), trB=int(trc), s_label=lab, mode_avg=str(ma),
                          hy91=str(hy), dev=float(ma - hy), leading=float(lead)))
P("  the two-term expansion of the deviation:")
P("    dev(t) = -(tr B - 3) t / H_c  +  t^2 [ 3/2 - (tr B^2 - 9)/(2 H_c) ]  + O(t^3)")
for p in (167, 263, 349):
    trB = ZZ(Bm[p].trace()); tr2 = ZZ((Bm[p] ** 2).trace()); Hc = H[p] - 1
    c2 = RF(3) / 2 - RF(tr2 - 9) / (2 * RF(Hc))
    for lab, s in [("s*_muon", LEP["muon"]["s"]), ("s*_tau", LEP["tau"]["s"]), ("s_alpha", ALPHA["s"])]:
        t = RF(2) ** (-s)
        dev = cusp_avg_log(p, t) + (RF(1) / 2) * log(1 - t * t)
        two = -RF(trB - 3) * t / RF(Hc) + c2 * t * t
        P("    p = %3d  tr B = %d  tr B^2 = %4d  H_c = %2d  c2 = %+.15f  %-8s dev = %+.16e  two-term = %+.16e  ratio = %.12f"
          % (p, trB, tr2, Hc, c2, lab, dev, two, dev / two))
        rows3.append(dict(p=int(p), s_label=lab + "_two_term", trB2=int(tr2), c2=str(c2),
                          dev=str(dev), two_term=str(two), ratio=float(dev / two)))
REC["block3"] = rows3

# =====================================================================  (4)
P()
P("(4) THE ORBIT-SIDE WITTEN INDEX: det(I - uB) AS A MOBIUS-SIGNED PRODUCT OVER PRIME FLIP-ORBITS")
rows4 = []
NORD = 14
for p in (167, 197, 263, 349):
    n = H[p]
    Su = PowerSeriesRing(QQ, "u", default_prec=NORD + 2)
    ue = Su.gen()
    Sp = PolynomialRing(QQ, "u"); up = Sp.gen()
    dl = (identity_matrix(Sp, n) - up * Bm[p].change_ring(Sp)).det()
    ser = Su(dl)
    tr = [ZZ((Bm[p] ** k).trace()) for k in range(1, NORD + 1)]
    pid = []
    for d in range(1, NORD + 1):
        val = sum(moebius(ZZ(d // e)) * tr[e - 1] for e in divisors(d)) / d
        pid.append(val)
    allint = all(x in ZZ for x in pid)
    allnn = all(x >= 0 for x in pid)
    # log-series identity: -log det(I - uB) = sum_k tr(B^k) u^k / k = sum_d pi_d sum_m u^{dm}/m
    lhs = [QQ(tr[k - 1]) / k for k in range(1, NORD + 1)]
    rhs = [QQ(0)] * NORD
    for d in range(1, NORD + 1):
        for m in range(1, NORD // d + 1):
            rhs[d * m - 1] += QQ(pid[d - 1]) / m
    ok_log = bool(lhs == rhs)
    # direct product check up to d <= 8 (small exponents only)
    prod8 = Su(1)
    for d in range(1, 9):
        prod8 *= (1 - ue ** d) ** ZZ(pid[d - 1])
    ok8 = bool((prod8 - ser).valuation() >= 9)
    P("  p = %3d  pi_d (d=1..10) = %s" % (p, [int(x) for x in pid[:10]]))
    P("           all integers: %s   all >= 0: %s   log-series identity to O(u^%d): %s   prod_{d<=8} matches to O(u^9): %s"
      % (allint, allnn, NORD, ok_log, ok8))
    rows4.append(dict(p=int(p), pi=[int(x) for x in pid], all_int=bool(allint),
                      all_nonneg=bool(allnn), log_series=bool(ok_log), product_d8=bool(ok8)))
P("  finite-spectrum boson/fermion duality (sum_k (-1)^k e_k u^k)(sum_k h_k u^k) = 1:")
for p in (167, 263, 349):
    n = H[p]
    Su = PowerSeriesRing(QQ, "u", default_prec=n + 2); ue = Su.gen()
    Sp = PolynomialRing(QQ, "u"); up = Sp.gen()
    dl = (identity_matrix(Sp, n) - up * Bm[p].change_ring(Sp)).det()
    e = [dl[k] for k in range(n + 1)]
    inv = Su(dl) ** (-1)
    h = [inv[k] for k in range(n + 1)]
    ok = bool((Su(dl) * inv - 1).valuation() > n)
    P("    p = %3d  signed e_k (k<=7) = %s" % (p, [int(x) for x in e[:8]]))
    P("            h_k       (k<=7) = %s   product == 1 to O(u^%d): %s" % ([int(x) for x in h[:8]], n + 1, ok))
    rows4.append(dict(p=int(p), signed_e=[int(x) for x in e], h=[int(x) for x in h], duality=bool(ok)))
REC["block4"] = rows4

# =====================================================================  (5)
P()
P("(5) THE LEPTON POTENTIAL'S DETERMINANT TERM AS HY's WITTEN INDEX")
P("    V_det(n) = -(c/log phi) log det(I - uB) = -(c/log phi) log W + (c/log phi) H log(1 + 2t^2)")
rows5 = []
for nm in ("muon", "tau"):
    d = LEP[nm]; p = d["p"]; n = H[p]; t = d["t"]; u = d["u"]; c = RF(d["c"])
    detK = (identity_matrix(RF, n) - u * Bm[p].change_ring(RF)).det()
    W = (identity_matrix(RF, n) - t * Bm[p].change_ring(RF) + 2 * t * t * identity_matrix(RF, n)).det()
    lhs = -(c / logphi) * log(detK)
    rhs = -(c / logphi) * log(W) + (c / logphi) * RF(n) * log(1 + 2 * t * t)
    P("  %-5s p=%3d  det(I-uB) = %.20f   W = det(I-tB+2t^2I) = %.20f" % (nm, p, detK, W))
    P("        -(c/logphi) log det K = %.22f ; -(c/logphi) log W + (c/logphi) H log(1+2t^2) = %.22f ; |diff| = %.3e"
      % (lhs, rhs, abs(lhs - rhs)))
    P("        Z_2^{(p)}(s*) = 1/W = %.19f" % (1 / W))
    rows5.append(dict(name=nm, p=int(p), detK=str(detK), W=str(W), lhs=str(lhs), rhs=str(rhs),
                      diff=float(abs(lhs - rhs)), Z2=str(1 / W)))
# the alpha member at c = log phi (coefficient 1)
p = 167; n = H[p]; t = ALPHA["t"]; u = ALPHA["u"]
detK = (identity_matrix(RF, n) - u * Bm[p].change_ring(RF)).det()
W = (identity_matrix(RF, n) - t * Bm[p].change_ring(RF) + 2 * t * t * identity_matrix(RF, n)).det()
P("  alpha p=167  det(I-uB) = %.20f   W = %.20f   -log det K = %.20f   Z_2^{(167)}(s_alpha) = 1/W = %.19f"
  % (detK, W, -log(detK), 1 / W))
rows5.append(dict(name="alpha", p=167, detK=str(detK), W=str(W),
                  minus_log_detK=str(-log(detK)), Z2=str(1 / W)))
REC["block5"] = rows5

with open(os.path.join(OUT, "140_hartnoll_yang_witten_index_is_the_pencil.txt"), "w") as fh:
    fh.write("\n".join(LINES) + "\n")
with open(os.path.join(OUT, "140_hartnoll_yang_witten_index_is_the_pencil.json"), "w") as fh:
    json.dump(REC, fh, indent=1, default=str)
P()
P("written: _out/140_hartnoll_yang_witten_index_is_the_pencil.{txt,json}")
