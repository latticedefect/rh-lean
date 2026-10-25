# 143_tie_together_local_global.sage (2026-09-06)
# Tests of the local/global join proposed in Chapter 7 section 7.3.1c.  Every hypothesis is stated
# in the header before its run; negatives are reported as data.
# (i)  integer-relation searches on the lepton temperatures s* = 7.6918..., 11.7637..., on
#      beta = s - 1/2, 2^s, n log phi / log 2, against level-167 data (h_1, h_2, L'(f^sigma,1),
#      the PARI Petersson norms, hhat(y_K)) and against the level's own a_2 data.
#      H-i-1: n*_mu, n*_tau algebraic of degree <= 8, height <= 10^6.           prediction NO
#      H-i-2: s*_l a small-integer Q-combination of {1, log phi/log2, log h_1/log2,
#             log h_2/log2, log hhat/log2, log L'_1/log2, log L'_2/log2}.        prediction NO
#      H-i-3: s*_tau - s*_mu algebraic of degree <= 6, height <= 10^6.           prediction NO
#      H-i-4: 1 - 3u at the roots algebraic of small degree.                     prediction NO
# (ii) BSD decomposition of the ratio 7.3327: Sage's ModularAbelianVariety invariants of A_f
#      (rational torsion, cuspidal subgroup, Tamagawa number at 167, modular degree) and an
#      explicit statement of what Sage can and cannot give for the real period Omega_{A_f}.
# (iii) the exact local/global bridge:  with t = 2^-s and u = t/(1+2t^2) = 1/x,
#         1 - 3u = (1 - t)(1 - 2t)/(1 + 2t^2)                                     [Ward = Eisenstein]
#         det(I - uB_2(p)) = (1+2t^2)^-H (1-t)(1-2t) prod_cusp (1 - a_f t + 2t^2)
#                          = (1+2t^2)^-H / Z_2^{(p)}(s),
#       Z_2^{(p)}(s) the level-p conformal primon gas's LOCAL partition function at the place 2.
#       Hence  V(n) = (1/2)(n-b-delta)^2 + (c/log phi)[H log(1+2t^2) + log Z_2^{(p)}(s)].
#       Checked exactly (symbolically in t) and numerically at both lepton roots.
# (iv) the golden-sector trace heights L_{2n} = tr(B_2(167)^{2n}|odd) = Tr(w x^2) at w = 1,
#      x = phi^n; the generating function (2 - 3u^2)/(1 - 3u^2 + u^4) and its factorisation.
# output: _out/143_tie_together_local_global.{txt,json}
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s, flush=True); lines.append(str(s))
rec = {}
RF = RealField(600); phi = (1 + RF(5).sqrt())/2; lnphi = phi.log(); L2 = RF(2).log()

# ---- the two roots, recomputed here by bisection (same as receipt 78) ------------------------
PARAMS = [("muon", 263, QQ(144)/13, QQ(3)/13, [0, -1, -22, 35, 9, -85, -53, 116]),
          ("tau",  349, QQ(305)/18, QQ(33)/46, [0, -21, -34, -49, 89, -103, -116, 86])]
roots = {}
for name, p, b, c, digits in PARAMS:
    Bm = matrix(QQ, BrandtModule(p).hecke_matrix(2)); H = Bm.nrows()
    ev = [RF(r) for r, m in Bm.charpoly().roots(AA) for _ in range(m)]
    delta = sum(QQ(digits[k])/240**(k+1) for k in range(8))
    g = lambda nn: nn - (RF(b + delta) + RF(c)*(sum(phi**nn/(phi**nn - l) for l in ev) - H))
    lo, hi = RF(b) - RF(1)/100, RF(b) + RF(1)/100
    for _ in range(900):
        mid = (lo + hi)/2
        if g(mid) < 0: lo = mid
        else: hi = mid
    n = (lo + hi)/2; x = phi**n
    s = ((x + (x*x - 8).sqrt())/2).log()/L2
    roots[name] = {"p": p, "H": H, "b": b, "c": c, "delta": delta, "ev": ev, "n": n, "x": x, "s": s,
                   "t": RF(2)**(-s), "u": 1/x, "B": Bm}
    P("%s: level %d  n* = %s  x = %s  s = %s  1-3u = %s"
      % (name, p, n.str(digits=20), x.str(digits=18), s.str(digits=18), (1 - 3/x).str(digits=18)))
P()

# ---------------- (i) integer relations -------------------------------------------------------
P("(i) INTEGER-RELATION SEARCHES (hypotheses and predictions in the header)")
J140 = json.load(open(os.path.join(OUT, "140_independent_height_form_regulator_bsd.json")))
h1 = RF(J140["h167"]["-20"][0]); h2 = RF(J140["h167"]["-20"][1])   # 24 digits (receipt 140)
Lp1 = RF("0.81964228357730492843930677876522"); Lp2 = RF("1.11670077306332327801912292339801")
hhat = h1 + h2
pet = [RF("0.0038565430402824921356951709140522936053"), RF("0.0024968919969315109956397231632897457940")]
petfull = [8*RF(pi)**2*168*v for v in pet]
P("  inputs: h_1 = %.15f  h_2 = %.15f  hhat = %.15f  L'_1 = %.15f  L'_2 = %.15f" % (h1, h2, hhat, Lp1, Lp2))
P("          <f^s1,f^s1>_PARI = %.15f  (the chapter's 0.6474 is <f,f> in another normalisation:" % pet[0])
P("          168*<f,f>_PARI = %.10f , %.10f)" % (168*pet[0], 168*pet[1]))
alg = {}
for lab, v, deg in [("n*_mu", roots["muon"]["n"], 8), ("n*_tau", roots["tau"]["n"], 8),
                    ("s*_mu", roots["muon"]["s"], 8), ("s*_tau", roots["tau"]["s"], 8),
                    ("s_tau - s_mu", roots["tau"]["s"] - roots["muon"]["s"], 6),
                    ("2^{s_mu}", RF(2)**roots["muon"]["s"], 6),
                    ("1-3u (mu)", 1 - 3/roots["muon"]["x"], 6),
                    ("1-3u (tau)", 1 - 3/roots["tau"]["x"], 6),
                    ("h2/h1", h2/h1, 4), ("hhat", hhat, 4), ("ratio 7.3327", RF(J140["ratio"]), 4)]:
    # criterion: run algdep at two precisions.  A genuine relation gives the SAME polynomial with a
    # small height at both; a spurious one has height ~ 10^(digits/(deg+1)), growing with precision.
    b2 = 560 if lab not in ("h2/h1", "hhat", "ratio 7.3327") else 78     # 24-digit inputs there
    p1 = algdep(v.n(min(140, b2)), deg); p2 = algdep(v.n(b2), deg)
    h1_ = max(abs(cc) for cc in p1.coefficients()); h2_ = max(abs(cc) for cc in p2.coefficients())
    stable = bool(p1 == p2) and h2_ <= 10**4
    alg[lab] = (str(p2), int(h2_), bool(stable))
    P("  algdep(%-14s, deg %d): height at %d bits = %-14s at %d bits = %-24s  same poly: %-5s -> %s"
      % (lab, deg, min(140, b2), h1_, b2, h2_, bool(p1 == p2), "CANDIDATE" if stable else "REJECTED (noise floor)"))
P()
basis_labels = ["1", "log(phi)/log2", "log(h1)/log2", "log(h2)/log2", "log(hhat)/log2", "log(L'_1)/log2", "log(L'_2)/log2"]
basis = [RF(1), lnphi/L2, h1.log()/L2, h2.log()/L2, hhat.log()/L2, Lp1.log()/L2, Lp2.log()/L2]
for name in ("muon", "tau"):
    v = [roots[name]["s"]] + basis
    for bits in (140, 560):
        rel = gp.lindep([xx.n(bits) for xx in v])
        coeffs = [ZZ(z) for z in rel]
        resid = sum(ZZ(coeffs[k])*v[k] for k in range(len(v)))
        P("  lindep at %d bits ([s*_%s] + the 7 log-basis) : max |coeff| = %s ; residual = %.3e -> %s"
          % (bits, name, max(abs(cc) for cc in coeffs), abs(resid),
             "CANDIDATE" if max(abs(cc) for cc in coeffs) <= 10**4 else "REJECTED (coefficients at the noise floor)"))
    P("     basis = %s" % basis_labels)
P("  the one EXACT relation in this coordinate (receipt 77, re-derived): n log phi / log 2 = s + log_2(1 + 2^{1-2s})")
for name in ("muon", "tau"):
    r = roots[name]
    P("    %-5s : %s  vs  %s   |diff| = %.3e"
      % (name, (r["n"]*lnphi/L2).str(digits=20), (r["s"] + (1 + RF(2)**(1 - 2*r["s"])).log()/L2).str(digits=20),
         abs(r["n"]*lnphi/L2 - (r["s"] + (1 + RF(2)**(1 - 2*r["s"])).log()/L2))))
rec["algdep"] = alg
P()

# ---------------- (ii) BSD invariants of A_f ---------------------------------------------------
P("(ii) THE BSD RATIO 7.3326719902867 : WHAT SAGE GIVES FOR A_f")
J = J0(167); A = [X for X in J.decomposition() if X.dimension() == 2][0]
P("  A_f = %s" % A)
tor = A.rational_torsion_subgroup()
P("  dimension %d ; conductor %s = 167^2 ; modular degree %s" % (A.dimension(), A.conductor(), A.modular_degree()))
P("  rational torsion subgroup order = %s (multiple_of_order %s, divisor_of_order %s)"
  % (tor.order(), tor.multiple_of_order(), tor.divisor_of_order()))
P("  cuspidal subgroup order = %s" % A.cuspidal_subgroup().order())
P("  Tamagawa number at 167 = %s ; bounds (lower, upper, unknown-primes) = %s"
  % (A.tamagawa_number(167), A.tamagawa_number_bounds(167)))
P("  endomorphism ring = %s" % A.endomorphism_ring())
P("  => in BSD  L'(f^s1,1)L'(f^s2,1) = Omega_{A_f} Reg |Sha| prod_p c_p / (|A(Q)_tors||A^dual(Q)_tors|)")
P("     with prod_p c_p = c_167 = 1 and |A(Q)_tors| = 1, the ratio")
P("     L'L' / Reg(Z[phi] y_K) = 7.3326719902867  =  Omega_{A_f} |Sha| / [Z[phi]P : Z[phi]y_K]^2")
P("     (assuming |A^dual(Q)_tors| = 1 as well; Sage's torsion routine is for the abelian SUBvariety")
P("      A_f of J_0(167), not for the optimal quotient, and the two can differ.)")
P("  WHAT SAGE CANNOT DO HERE: Newform.period(M) raises")
try:
    f6 = [g for g in Newforms(Gamma0(167), 2, names='a') if g.hecke_eigenvalue_field().degree() == 2][0]
    f6.period(Gamma0(167).gens()[0], prec=60)
    P("    (no error -- period computed)")
except Exception as ex:
    P("    TypeError: %s" % str(ex)[:120])
P("  ModularAbelianVariety exposes lattice(), homology(), lseries() but no period map, so")
P("  Omega_{A_f} is NOT computed here; it would need a numerical integration of the two newform")
P("  conjugates over a basis of the integral homology of A_f (the Manin-symbol period map).")
P("  Reported as an open item, with the ratio now reduced to Omega |Sha| / index^2.")
rec["Af"] = {"torsion": int(tor.order()), "cuspidal": int(A.cuspidal_subgroup().order()),
             "tamagawa_167": int(A.tamagawa_number(167)), "modular_degree": int(A.modular_degree())}
P()

# ---------------- (iii) the exact local/global bridge -----------------------------------------
P("(iii) THE EXACT WARD/EISENSTEIN AND PARTITION-FUNCTION IDENTITIES")
St = PolynomialRing(QQ, ['t']); tt = St.gen(); Kt = St.fraction_field(); tt = Kt(tt)
ul = tt/(1 + 2*tt*tt)
P("  1 - 3u  ==  (1 - t)(1 - 2t)/(1 + 2t^2)  identically in t : %s"
  % bool(1 - 3*ul == (1 - tt)*(1 - 2*tt)/(1 + 2*tt*tt)))
P("    i.e. the Ward/Eisenstein factor of the lepton kernel IS the Eisenstein Euler factor of the")
P("    Ihara zeta at q = 2, (1 - 2^-s)(1 - 2^{1-s}), divided by the Jacobian 1 + 2^{1-2s}.")
P("    Its zeros are exactly t = 1 and t = 1/2, i.e. s = 0 and s = 1: the photon's two Ihara poles.")
sv = var('sv')
P("    at s = 1: (1-t)(1-2t) = (1-1/2)(1-1) = 0 ; at s = 0: (1-1)(1-2) = 0")
for name in ("muon", "tau"):
    r = roots[name]; t0 = r["t"]
    P("    %-5s : 1 - 3u = %s ; (1-t)(1-2t)/(1+2t^2) = %s ; |diff| = %.3e"
      % (name, (1 - 3/r["x"]).str(digits=18), ((1 - t0)*(1 - 2*t0)/(1 + 2*t0*t0)).str(digits=18),
         abs((1 - 3/r["x"]) - (1 - t0)*(1 - 2*t0)/(1 + 2*t0*t0))))
P("  lepton domain u < 1/3  <=>  x > 3  <=>  s > 1 (principal branch): the lepton temperatures")
P("    sit strictly BELOW the photon's Hagedorn point in temperature (s > 1 is colder):")
P("    s_mu = %.12f , s_tau = %.12f , photon s = 1." % (roots["muon"]["s"], roots["tau"]["s"]))
P()
P("  det(I - u B_2(p)) = (1+2t^2)^-H (1-t)(1-2t) prod_cusp (1 - a_f t + 2t^2)")
Ru.<uu> = PolynomialRing(QQ)
for name in ("muon", "tau"):
    r = roots[name]; Bm = r["B"]; H = r["H"]; t0 = r["t"]
    Ihara = (identity_matrix(Ru, H) - Bm.change_ring(Ru)*uu + 2*uu**2*identity_matrix(Ru, H)).det()
    P("    level %d: det(I - tB + 2t^2 I) divisible by (1-t)(1-2t) : %s ; degree %d = 2H"
      % (r["p"], bool(Ihara % ((1 - uu)*(1 - 2*uu)) == 0), Ihara.degree()))
    lhs = prod(1 - l/r["x"] for l in r["ev"])
    rhs = RF(Ihara(t0))/(1 + 2*t0*t0)**H
    P("      det(I - uB) = %s ; det(I - tB + 2t^2I)/(1+2t^2)^H = %s ; |diff| = %.3e"
      % (lhs.str(digits=20), rhs.str(digits=20), abs(lhs - rhs)))
    Z2 = 1/RF(Ihara(t0))
    V_det = -RF(r["c"])/lnphi*lhs.log()
    V_gas = RF(r["c"])/lnphi*(H*(1 + 2*t0*t0).log() + Z2.log())
    P("      -(c/log phi) log det(I - uB) = %s ; (c/log phi)[H log(1+2t^2) + log Z_2(s)] = %s ; |diff| = %.3e"
      % (V_det.str(digits=20), V_gas.str(digits=20), abs(V_det - V_gas)))
    P("      Z_2^{(p)}(s*) = 1/det(I - tB + 2t^2 I) = %s  (the level's local primon-gas partition"
      % Z2.str(digits=20))
    P("        function at the place 2, all %d modes, at the temperature the mass sets)" % H)
P()

# ---------------- (iv) the golden-sector trace heights ---------------------------------------
P("(iv) GOLDEN-SECTOR TRACE HEIGHTS L_{2n} = tr(B_2(167)^{2n}|odd) AND THE TRACE FORM AT w = 1")
K.<r5> = QuadraticField(5); phiK = (1 + r5)/2; sig = K.hom([-r5])
B167 = matrix(QQ, BrandtModule(167).hecke_matrix(2))
U = matrix(QQ, BrandtModule(167).hecke_matrix(167))
Pm = (identity_matrix(QQ, 15) - U)/2
P("  Atkin-Lehner U = T_167 : U^2 = I : %s ; [U, B] = 0 : %s ; rank of the odd projector = %s"
  % (bool(U*U == identity_matrix(QQ, 15)), bool(U*B167 == B167*U), Pm.rank()))
tr_odd = [ZZ((Pm*B167**(2*n)).trace()) for n in range(1, 8)]
lucas = [ZZ(phiK**(2*n) + sig(phiK)**(2*n)) for n in range(1, 8)]
traceform = [ZZ(K(1)*phiK**(2*n) + sig(K(1))*sig(phiK)**(2*n)) for n in range(1, 8)]
P("  tr(B^{2n}|odd), n = 1..7 : %s" % tr_odd)
P("  L_{2n} = Tr(phi^{2n})     : %s" % lucas)
P("  trace form Tr(w x^2) at w = 1, x = phi^n : %s" % traceform)
P("  all three agree: %s" % (tr_odd == lucas == traceform))
Rz.<z> = PowerSeriesRing(QQ, default_prec=18)
gf = sum(ZZ(phiK**(2*n) + sig(phiK)**(2*n))*z**(2*n) for n in range(0, 9))
closed = (2 - 3*z**2)/(1 - 3*z**2 + z**4)
P("  sum_{n>=0} L_{2n} u^{2n} = %s" % gf)
P("  (2 - 3u^2)/(1 - 3u^2 + u^4) agrees to O(u^18) : %s" % bool((closed - gf).is_zero() or (closed - gf).valuation() >= 18))
Rp.<v> = PolynomialRing(K)
P("  1 - 3v^2 + v^4 = (1 - phi^2 v^2)(1 - phi^-2 v^2) : %s"
  % bool(Rp(1 - 3*v**2 + v**4) == (1 - phiK**2*v**2)*(1 - phiK**(-2)*v**2)))
P("  L_4 = %s = b ; L_8 = %s (the 47 of eta_B, section 12.1.2, = the height of the fourth rung at w = 1)"
  % (lucas[1], lucas[3]))
P("  NOTE the two quadratics are different objects: 1 - 3u^2 + u^4 is the characteristic polynomial")
P("  of phi^2 (a real quadratic unit), while the golden IHARA factor at q = 2 is 4u^4+2u^3+3u^2+u+1")
P("  (receipt 142); they share no root: resultant = %s"
  % (Ru(1 - 3*uu**2 + uu**4).resultant(Ru(4*uu**4 + 2*uu**3 + 3*uu**2 + uu + 1))))
rec["trace_heights"] = [int(v) for v in tr_odd]

json.dump(rec, open(os.path.join(OUT, "143_tie_together_local_global.json"), "w"), indent=1, default=str)
open(os.path.join(OUT, "143_tie_together_local_global.txt"), "w").write("\n".join(lines) + "\n")
print("wrote _out/143_*")
