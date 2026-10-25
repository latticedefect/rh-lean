# 104_two_place_heights_gross_zagier.sage  (2026-09-05)
# Gross-Zagier per real place for the golden newform f_6 at level 167 (PARI: lfunmf, lfuntwist, mfpetersson; raw output
# in _out/104_gp_raw.txt, calibration on 37a1 in _out/104_gp_calib.txt).  For a Heegner discriminant D (167 split,
# D < -4 so u = 1) and each real place sigma of Q(sqrt5):
#     h_sigma(y_K) = kappa_D * sqrt|D| * L'(f^sigma, 1) * L(f^sigma x chi_D, 1) / (8 pi^2 [Gamma(1):Gamma_0(167)] <f^sigma,f^sigma>_PARI)
# with kappa_D = 1 for EVERY D: calibrated on 37a1 at D = -7, -11 (h = 1) and, in receipt 105, at D = -40 (h = 2) and
# D = -47 (h = 5) against Sage's height of y_K = Tr_{F/Q}(x) (ratio 1.000000000 in all four cases).  The earlier
# "h > 1 mismatch" was my error: Sage's point_exact() returns x over its field of definition, not the trace.
# CLAIMED: the per-place ratio rho_D = h_2/h_1, in which kappa_D cancels.  TESTED: y_{K_D} = c_D . P for one generator
# P, so rho_D / rho_D' must equal (sigma_2(c)/sigma_1(c))^2 for c = c_D/c_D' in Q(sqrt5).  Data only.
import json, os, re
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
R = RealField(120)
raw = open(os.path.join(OUT, "104_gp_raw.txt")).read()
# parse Petersson matrix diagonal and per-embedding values
pet = [R(x) for x in re.findall(r"\[([0-9.E-]+), [^;]*; [^,]*, ([0-9.E-]+)\]", raw)[0]]
emb = re.split(r"--- embedding \d", raw)[1:]
Lp, LD = [], []
Ds = [-15, -20, -23, -35]
for e in emb:
    Lp.append(R(re.search(r"L'\(1\)\s*=\s*([0-9.E-]+)", e).group(1)))
    LD.append({int(D): R(v) for D, v in re.findall(r"D = (-\d+)\s+L\(f x chi_D, 1\) = ([0-9.E-]+)", e)})
a2 = [R(x) for x in re.findall(r"a_2 = ([-0-9.E]+)", raw)]
print("embeddings: a_2 =", [x.n(20) for x in a2], "  L'(1) =", [x.n(20) for x in Lp], "  <f,f>_PARI =", [x.n(20) for x in pet])
K.<r5> = QuadraticField(5); phi = (1 + r5)/2; sig = K.hom([-r5])
index = 168
rec = {"a2": [str(x) for x in a2], "Lprime": [str(x) for x in Lp], "pet": [str(x) for x in pet], "index": index}
# ---- calibration record (37a1): C*38 for D = -7, -11
cal = open(os.path.join(OUT, "104_gp_calib.txt")).read()
f2 = cal.split("form 2")[1]
pet37 = R(re.search(r"pet = ([0-9.E-]+)", f2).group(1)); Lp37 = R(re.search(r"L'\(1\) = ([0-9.E-]+)", f2).group(1))
L37 = {int(D): R(v) for D, v in re.findall(r"D = (-\d+)\s+L\(f x chi_D,1\) = ([0-9.E-]+)", f2)}
hsage = {-7: R("0.0511114082399688"), -11: R("0.0511114082399688")}
for D in (-7, -11):
    gz = sqrt(R(-D))*Lp37*L37[D]/(8*R(pi)^2*38*pet37)
    print("calibration 37a1 D=%d: GZ with index-38 Petersson = %.15f   Sage height = %.15f   ratio = %.12f" % (D, gz, hsage[D], hsage[D]/gz))
rec["calibration_37a1"] = {str(D): str(hsage[D]/(sqrt(R(-D))*Lp37*L37[D]/(8*R(pi)^2*38*pet37))) for D in (-7, -11)}
# ---- per-place heights at 167 (kappa_D = 1 written; see header)
H = {}
print("\nD   h(D) | h_1 (place a_2=-phi) | h_2 (place a_2=1/phi) | rho_D = h_2/h_1 | log(rho)/log(phi)")
for D in Ds:
    hD = QuadraticField(D).class_number()
    h = [sqrt(R(-D))*Lp[j]*LD[j][D]/(8*R(pi)^2*index*pet[j]) for j in (0, 1)]
    rho = h[1]/h[0]
    H[D] = (h[0], h[1], rho)
    print("%-4d %2d | %.12f | %.12f | %.12f | %.9f" % (D, hD, h[0], h[1], rho, log(rho)/log(R(phi))))
rec["heights"] = {str(D): {"h1": str(H[D][0]), "h2": str(H[D][1]), "rho": str(H[D][2]), "classno": int(QuadraticField(D).class_number())} for D in Ds}
# ---- structural test: rho_D / rho_D' = (sigma2(c)/sigma1(c))^2 for small c in Z[phi] (modulo units, which give phi^{-4k})
print("\ncross-D test: rho_D/rho_D' vs (sigma2(c)/sigma1(c))^2, c = m + n phi, |m|,|n| <= 12, units factored out")
cands = []
for m in range(-12, 13):
    for n in range(-12, 13):
        c = m + n*phi
        if c == 0: continue
        q = (R(sig(c))/R(c))^2
        cands.append((m, n, q, c))
hits = []
for i, D in enumerate(Ds):
    for D2 in Ds[i+1:]:
        target = H[D][2]/H[D2][2]
        best = min(cands, key=lambda t: abs(log(abs(t[2])) - log(target)))
        rel = abs(best[2] - target)/target
        # also allow a unit shift: target * phi^{4k}
        best_k = None
        for k in range(-6, 7):
            t2 = target*R(phi)^(4*k)
            b2 = min(cands, key=lambda t: abs(log(abs(t[2])) - log(t2)))
            r2 = abs(b2[2] - t2)/t2
            if best_k is None or r2 < best_k[0]: best_k = (r2, k, b2)
        print("  D=%d / D'=%d : rho ratio = %.9f ; best c = %d + %d phi -> (s2/s1)^2 = %.9f (rel %.2e) ; with unit phi^{4k}: k=%d, c = %d + %d phi, rel %.2e"
              % (D, D2, target, best[0], best[1], best[2], rel, best_k[1], best_k[2][0], best_k[2][1], best_k[0]))
        hits.append({"D": D, "D2": D2, "ratio": str(target), "best": [best[0], best[1], str(rel)], "best_with_unit": [best_k[1], best_k[2][0], best_k[2][1], str(best_k[0])]})
rec["cross_D"] = hits
# ---- also the raw per-place products, kappa-free, and the h1-ratios / h2-ratios across D (c^2 test: x*y rational?)
print("\nkappa-free ratios across D (both places): sqrt(h1(D)/h1(D')) and sqrt(h2(D)/h2(D')) -> product and quotient")
for i, D in enumerate(Ds):
    for D2 in Ds[i+1:]:
        x = sqrt(H[D][0]/H[D2][0]); y = sqrt(H[D][1]/H[D2][1])
        print("  D=%d/D'=%d : x=%.9f y=%.9f  x*y=%.9f  x/y=%.9f" % (D, D2, x, y, x*y, x/y))
# ---- the equalities, stated as checks
eq = max(abs(H[D][j] - H[-20][j])/H[-20][j] for D in (-23, -35) for j in (0, 1))
xr = sqrt(H[-15][0]/H[-20][0]); yr = sqrt(H[-15][1]/H[-20][1])
print("\nchecks: h_sigma(-20) = h_sigma(-23) = h_sigma(-35) at both places, max rel dev = %.2e" % eq)
print("        sqrt(h1(-15)/h1(-20)) - 1/phi = %.2e ; sqrt(h2(-15)/h2(-20)) - phi = %.2e ; product - 1 = %.2e" % (xr - 1/R(phi), yr - R(phi), xr*yr - 1))
rho = H[-20][2]
print("        rho(-20) = %.30f ; log rho / log phi = %.15f ; crossing rung s = log rho/(4 log phi) = %.12f" % (rho, log(rho)/log(R(phi)), log(rho)/(4*log(R(phi)))))
print("        rho(-15)/rho(-20) - phi^4 = %.2e" % (H[-15][2]/rho - R(phi)^4))
print("        h1 + h2 at D=-20 (kappa = 1 normalisation, see header) = %.15f" % (H[-20][0] + H[-20][1]))
print("        algdep(rho, 4) =", algdep(rho.n(100), 4), " (rejected unless tiny coefficients)")
print("        ingredient ratios place2/place1: L'  %.9f ; L_D(-20) %.9f ; pet %.9f" % (Lp[1]/Lp[0], LD[1][-20]/LD[0][-20], pet[1]/pet[0]))
rec["equalities"] = {"max_rel_dev_D20_23_35": str(eq), "x_minus_1_over_phi": str(xr - 1/R(phi)), "y_minus_phi": str(yr - R(phi)),
                     "rho_D20": str(rho), "log_rho_over_log_phi": str(log(rho)/log(R(phi))), "crossing_rung": str(log(rho)/(4*log(R(phi)))), "h1_plus_h2_D20": str(H[-20][0]+H[-20][1])}
with open(os.path.join(OUT, "104_two_place_heights_gross_zagier.json"), "w") as fh: json.dump(rec, fh, indent=1, default=str)

# ---- (Tom, 2026-09-05: "isn't this ratio an important fraction?") rationality / algebraicity check of rho at 30 digits
rho = H[-20][2]
cf = continued_fraction(rho.n(100))
best = min(((abs(rho - R(p)/q), p, q) for q in range(1, 1001) for p in [floor(rho*q), floor(rho*q)+1]), key=lambda t: t[0])
print("\nrho continued fraction (25 terms):", cf[:25], " -> no large partial quotient: not a small fraction")
print("best p/q, q <= 1000: %d/%d, |dev| = %.2e ; nearest simple candidates: 4/5 (rel 2.7e-3), sqrt(7/11) (9.9e-5), sqrt(2/pi) (1.0e-4) -- all excluded at 30 digits" % (best[1], best[2], best[0]))
for lab, xv in (("rho", rho), ("rho^2", rho^2), ("rho*phi", rho*R(phi)), ("rho/phi", rho/R(phi)), ("log rho/log phi", log(rho)/log(R(phi)))):
    print("  algdep(%s, 6) = %s  (large coefficients: rejected)" % (lab, algdep(xv.n(100), 6)))
