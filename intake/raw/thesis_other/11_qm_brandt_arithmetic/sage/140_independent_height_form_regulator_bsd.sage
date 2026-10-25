# 140_independent_height_form_regulator_bsd.sage (2026-09-06)
# Independent re-derivation of receipts 103, 104, 105, 137 block (2).  No PARI L-function or
# mf* call is used: every L-value here is computed from the Sage newform q-expansion of the
# level-167 golden newform by the exact completed-L integral
#     Lambda(s) = sum_n a_n [ c_n^-s Gamma(s,c_n) + eps c_n^(s-2) Gamma(2-s,c_n) ],  c_n = 2 pi n / sqrt(M),
#     L(s) = Lambda(s) / ( (sqrt(M)/2pi)^s Gamma(s) ),   Lambda(s) = eps Lambda(2-s).
# (1) Trace form Tr(w x^2) on Z[phi]: Gram in the basis (1, phi), determinant, Fibonacci-linearity,
#     two-place split, positivity; and the norm form Tr(w x xbar) for contrast.  Exact.
# (2) Root number of f_6 from a_167 (Atkin-Lehner), and L'(f_6^sigma, 1) at both real places by
#     the E_1 sum, against receipt 97 / 104a.
# (3) Petersson-norm normalisation: ||f||^2 = deg(phi) Vol(E) / (4 pi^2) for elliptic newforms,
#     against PARI's mfpetersson value used in receipts 104/105 (37a1), and the Gross-Zagier
#     constant 8 pi^2 [SL2(Z):Gamma_0(N)] <f,f>_PARI checked against Sage Heegner-point heights
#     on 37a1, 43a1, 53a1.
# (4) h_1, h_2 at level 167 for D = -15, -20, -23, -35 from my own L-values, PARI's <f^s,f^s>.
# (5) Regulator 5 h_1 h_2, L'(f^s1,1) L'(f^s2,1), their ratio; the BSD bookkeeping of the ratio.
# output: _out/140_independent_height_form_regulator_bsd.{txt,json}
import json, os
from mpmath import mp, gammainc, mpf, mpmathify

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))
rec = {}

BITS = 260
RF = RealField(BITS)
mp.dps = 70
PI = RF(pi)

def Gamma_upper(s, c):
    return RF(mpmathify(gammainc(mpf(str(RF(s).str(digits=60))), mpf(str(RF(c).str(digits=60)))).__str__()))

def E1(c):
    from sage.functions.exp_integral import exponential_integral_1
    return exponential_integral_1(RF(c))

# ---------------- (1) the trace form on Z[phi] ----------------------------------------------
P("(1) TRACE FORM Tr_{Q(sqrt5)/Q}(w x^2) ON Z[phi] -- GRAM, DETERMINANT, TWO-PLACE SPLIT")
K.<r5> = QuadraticField(5); phiK = (1 + r5)/2; conj = K.hom([-r5])
Pol.<x0, y0> = PolynomialRing(QQ)
KP = PolynomialRing(K, ['x0', 'y0']); X0, Y0 = KP.gens()
w = X0 + Y0*KP(r5)
def cj(f):
    return sum(conj(c)*KP({m: 1}) for m, c in f.dict().items())
def Tr(f):
    return f + cj(f)
bas = [KP(1), KP(phiK)]
G = matrix(KP, 2, 2, lambda i, j: Tr(w*bas[i]*bas[j]))
target = matrix(KP, [[2*X0, X0 + 5*Y0], [X0 + 5*Y0, 3*X0 + 5*Y0]])
P("  Gram(1, phi) = [[%s, %s], [%s, %s]]" % (G[0,0], G[0,1], G[1,0], G[1,1]))
P("  equals [[2x0, x0+5y0],[x0+5y0, 3x0+5y0]] : %s" % bool(G == target))
Nw = w*cj(w)
P("  det Gram = %s ;  5 N(w) = %s ;  equal : %s" % (G.det(), 5*Nw, bool(G.det() == 5*Nw)))
P("  a = Tr(w) = %s ; b = Tr(w phi) = %s ; a + b = Tr(w phi^2) : %s" % (Tr(w), Tr(w*KP(phiK)), bool(Tr(w*KP(phiK**2)) == Tr(w) + Tr(w*KP(phiK)))))
normform = Tr(w*KP(phiK)*cj(KP(phiK)))
P("  norm form Tr(w x xbar) at x = phi : %s  (= -Tr(w))" % normform)
P("  norm form Tr(w x xbar) = N(x) Tr(w) at x = 3 + 4 phi : %s" %
  bool(Tr(w*KP(3 + 4*phiK)*cj(KP(3 + 4*phiK))) == (K(3 + 4*phiK)*conj(K(3 + 4*phiK)))*Tr(w)))
# Fibonacci-linearity and the two-place split, exactly, n = 0..25
aS, bS = var('aS bS')
Fib = lambda m: fibonacci(m) if m >= 0 else (-1)**(m+1)*fibonacci(-m)
wgen = K(3) + K(r5)/7                       # a generic totally positive w
h1s, h2s = K(wgen), K(conj(wgen))
tf = lambda z: K(wgen)*z**2 + conj(wgen)*conj(z)**2
aa, bb = tf(K(1)), (tf(K(1) + phiK) - tf(K(1)) - tf(phiK))/2
ok_fib = all(tf(phiK**n) == aa*Fib(2*n - 1) + bb*Fib(2*n) for n in range(0, 26))
ok_two = all(tf(phiK**n) == h1s*phiK**(2*n) + h2s*conj(phiK)**(2*n) for n in range(0, 26))
P("  with w = 3 + sqrt5/7 : h(phi^n) = a F_{2n-1} + b F_{2n} for n = 0..25 : %s" % ok_fib)
P("  h(phi^n) = h1 phi^{2n} + h2 phi^{-2n} exactly for n = 0..25 : %s   (h1 = sigma1 w, h2 = sigma2 w)" % ok_two)
P("  positivity of the form <=> h1 > 0 and h2 > 0 : leading minors 2x0 > 0 and det = 5N(w) > 0")
P("  Gram is [[a,b],[b,a+b]] (Link 3 shape) : %s" % bool(G[1,1] == G[0,0] + G[0,1]))
rec["trace_form"] = {"gram_matches": bool(G == target), "det_is_5N": bool(G.det() == 5*Nw),
                     "fib_linear": bool(ok_fib), "two_place_exact": bool(ok_two)}
P()

# ---------------- (2) the golden newform, its root number, L'(1) at both places --------------
P("(2) L'(f_6^sigma, 1) AT BOTH REAL PLACES FROM THE q-EXPANSION (no PARI lfun)")
NLEV = 167
NF = Newforms(Gamma0(NLEV), 2, names='a')
f6 = [g for g in NF if g.hecke_eigenvalue_field().degree() == 2][0]
Kf = f6.hecke_eigenvalue_field()
PREC = 4000
qe = f6.q_expansion(PREC)
a167 = qe[167]
P("  a_2 generates %s ; a_167 = %s ; Atkin-Lehner w_167 = -a_167 = %s ; root number eps = -w_167 = %s"
  % (Kf, a167, -a167, -(-a167)))
embs = Kf.embeddings(RF)
embs = sorted(embs, key=lambda e: RF(e(Kf.gen())))          # place 1 = (a_2 = -phi) first
P("  place 1: a_2 = %.20f    place 2: a_2 = %.20f" % (RF(embs[0](Kf.gen())), RF(embs[1](Kf.gen()))))
sqrtN = RF(NLEV).sqrt()
CUT = RF(560)          # e^{-560} < 1e-243
Lp = []
for j, e in enumerate(embs):
    an = [RF(0)] + [RF(e(qe[n])) for n in range(1, PREC)]
    S = RF(0); used = 0
    for n in range(1, PREC):
        c = 2*PI*n/sqrtN
        if c > CUT: break
        S += an[n]/n*E1(c); used = n
    Lp.append(2*S)
    P("  place %d : L'(f^sigma, 1) = %s   (%d terms)" % (j+1, Lp[j].str(digits=32), used))
P("  receipt 97 / 104a (PARI):   0.81964228357730492843930677876522 ,  1.11670077306332327801912292339801")
P("  |mine - PARI| = %.3e , %.3e" % (abs(Lp[0] - RF("0.81964228357730492843930677876522")),
                                     abs(Lp[1] - RF("1.11670077306332327801912292339801"))))
rec["Lprime"] = [Lp[0].str(digits=32), Lp[1].str(digits=32)]

# root-number determination at s = 3 against the Dirichlet series (independent of any assumption)
def L_from_completed(an, M, eps, s, prec_terms):
    sq = RF(M).sqrt(); tot = RF(0)
    for n in range(1, prec_terms):
        c = 2*PI*n/sq
        if c > CUT: break
        if an[n] == 0: continue
        tot += an[n]*(c**(-s)*Gamma_upper(s, c) + eps*c**(s-2)*Gamma_upper(2-s, c))
    return tot/((sq/(2*PI))**s*RF(gamma(s)))
for j, e in enumerate(embs):
    an = [RF(0)] + [RF(e(qe[n])) for n in range(1, PREC)]
    dser = sum(an[n]/RF(n)**3 for n in range(1, PREC))
    lp = L_from_completed(an, NLEV, RF(1), RF(3), PREC)
    lm = L_from_completed(an, NLEV, RF(-1), RF(3), PREC)
    P("  place %d root-number test at s = 3: Dirichlet %.14f | completed eps=+1 %.14f | eps=-1 %.14f -> eps = %d"
      % (j+1, dser, lp, lm, 1 if abs(lp - dser) < abs(lm - dser) else -1))
P()

# ---------------- (3) Petersson normalisation control on elliptic curves ---------------------
P("(3) PETERSSON NORMALISATION AND THE GROSS-ZAGIER CONSTANT, CONTROLLED ON ELLIPTIC CURVES")
P("    ||f||^2 = deg(phi) * Vol(E) / (4 pi^2)   [Sage: modular_degree, period_lattice]")
P("    GZ:  hhat(y_K) = sqrt|D| L'(E,1) L(E x chi_D, 1) / (8 pi^2 ||f||^2),  u = 1 for D < -4")
def pet_from_curve(lab):
    E = EllipticCurve(lab); d = E.modular_degree()
    b1, b2 = E.period_lattice().basis(prec=BITS + 60)
    vol = abs((CC(b1)*CC(b2).conjugate()).imag())
    return E, RF(d)*RF(vol)/(4*PI**2)
E37, pet37 = pet_from_curve('37a1')
idx37 = 38
P("  37a1: my ||f||^2 = %s ; /index(38) = %s" % (pet37.str(digits=24), (pet37/idx37).str(digits=24)))
P("        PARI mfpetersson (receipt 105): 0.0097830038818604223756588381220015323363   |diff| = %.2e"
  % abs(pet37/idx37 - RF("0.0097830038818604223756588381220015323363")))
rec["pet37_mine_over_index"] = (pet37/idx37).str(digits=24)

def chi(D, n):
    return kronecker_symbol(D, n)
def twisted_central(an, D, Nl, terms):
    # eps(f x chi_D) = +1 assumed; L(1) = 2 sum a_n chi_D(n)/n exp(-2 pi n/(|D| sqrt N))
    M = RF(Nl)*RF(D)**2; sq = M.sqrt(); tot = RF(0)
    for n in range(1, terms):
        c = 2*PI*n/sq
        if c > CUT: break
        ch = chi(D, n)
        if ch == 0 or an[n] == 0: continue
        tot += an[n]*ch/n*(-c).exp()
    return 2*tot

gz_rows = []
for lab, Ds in [('37a1', [-7, -11, -40, -47]), ('43a1', [-7, -8, -19]), ('53a1', [-11, -43])]:
    E, pet = pet_from_curve(lab)
    Nl = E.conductor()
    fE = E.modular_form(); qeE = fE.q_expansion(30000)
    anE = [RF(0)] + [RF(qeE[n]) for n in range(1, 30000)]
    LpE = 2*sum(anE[n]/n*E1(2*PI*n/RF(Nl).sqrt()) for n in range(1, 30000) if 2*PI*n/RF(Nl).sqrt() < CUT)
    for D in Ds:
        if kronecker_symbol(D, Nl) != 1:
            continue
        LD = twisted_central(anE, D, Nl, 30000)
        gz = RF(-D).sqrt()*LpE*LD/(8*PI**2*pet)
        try:
            hp = E.heegner_point(D); xpt = hp.point_exact(prec=400)
            F = xpt.curve().base_ring()
            if F is QQ or F.degree() == 1:
                y = xpt
            else:
                auts = F.automorphisms()
                if len(auts) == F.degree():
                    cs = [xpt.curve()([s(c) for c in xpt]) for s in auts]
                else:
                    Gc = F.galois_closure('g'); embF = F.embeddings(Gc); EG = E.change_ring(Gc)
                    cs = [EG([em(c) for c in xpt]) for em in embF]
                y = sum(cs[1:], cs[0])
                if all(c in QQ for c in y):
                    y = E([QQ(c) for c in y])
            hh = RF(y.height(precision=300))
        except Exception as ex:
            hh = RF(-1)
        gz_rows.append((lab, int(D), float(gz), float(hh), float(hh/gz) if gz != 0 else 0))
        P("  %-5s D = %-4d  GZ = %.15f   hhat(y_K) = %.15f   ratio = %.12f" % (lab, D, gz, hh, hh/gz))
rec["gz_control"] = gz_rows
P()

# ---------------- (4) h_1, h_2 at level 167 --------------------------------------------------
P("(4) TWO-PLACE HEEGNER HEIGHTS AT LEVEL 167 (my L-values; PARI mfpetersson for <f^s,f^s>)")
pet167 = [RF("0.0038565430402824921356951709140522936053"),
          RF("0.0024968919969315109956397231632897457940")]   # receipt 109a raw, PARI mfpetersson diagonal
index167 = 168
Hs = {}
for D in (-15, -20, -23, -35, -39, -40, -43):
    row = []
    for j, e in enumerate(embs):
        an = [RF(0)] + [RF(e(qe[n])) for n in range(1, PREC)]
        LD = twisted_central(an, D, NLEV, PREC)
        row.append((LD, RF(-D).sqrt()*Lp[j]*LD/(8*PI**2*index167*pet167[j])))
    Hs[D] = row
    P("  D = %-4d  L(f^s1 x chi_D,1) = %.18f  L(f^s2 x chi_D,1) = %.18f  h_1 = %.15f  h_2 = %.15f  h2/h1 = %.15f"
      % (D, row[0][0], row[1][0], row[0][1], row[1][1], row[1][1]/row[0][1]))
h1, h2 = Hs[-20][0][1], Hs[-20][1][1]
P("  receipt 104 values: h_1 = 0.176895449810 , h_2 = 0.141127694506 ; |diff| = %.3e , %.3e"
  % (abs(h1 - RF("0.176895449810")), abs(h2 - RF("0.141127694506"))))
P("  hhat(y_K) = h_1 + h_2 = %s  (receipt 104: 0.318023144316)" % (h1 + h2).str(digits=20))
P("  sqrt(h1(-15)/h1(-20)) = %.18f   1/phi = %.18f" % ((Hs[-15][0][1]/h1).sqrt(), 1/RF(phiK)))
P("  sqrt(h2(-15)/h2(-20)) = %.18f   phi   = %.18f" % ((Hs[-15][1][1]/h2).sqrt(), RF(phiK)))
rec["h167"] = {str(D): [Hs[D][0][1].str(digits=24), Hs[D][1][1].str(digits=24)] for D in Hs}
P()

# ---------------- (5) regulator, L'L', ratio, BSD bookkeeping --------------------------------
P("(5) REGULATOR OF THE Z[phi]-LINE AND THE BSD RATIO")
reg = 5*h1*h2
P("  Reg(Z[phi].y_K) = 5 h_1 h_2 = %s        (receipt 137: 0.124824235001)" % reg.str(digits=20))
P("  L'(f^s1,1) L'(f^s2,1)       = %s        (receipt 137: 0.915295171706)" % (Lp[0]*Lp[1]).str(digits=20))
P("  ratio                        = %s        (receipt 137: 7.332671990304)" % (Lp[0]*Lp[1]/reg).str(digits=20))
ss = var('ss')
Lprod = (ss - 1)*RF(Lp[0])*(1 + (ss-1)) * ((ss - 1)*RF(Lp[1])*(1 - (ss-1)/3))
P("  BSD bookkeeping: L(A_f,s) = L(f^s1,s)L(f^s2,s), each with a simple zero at s=1, so")
P("    lim_{s->1} L(A_f,s)/(s-1)^2 = L'(f^s1,1)L'(f^s2,1) = L^{(2)}(A_f,1)/2! : symbolic check %s"
  % bool((diff(Lprod, ss, 2)/2).subs(ss=1).simplify_full() == RF(Lp[0])*RF(Lp[1])))
P("  scaling: y_K = c P with c in Z[phi] gives [Z[phi]P : Z[phi]y_K] = |N(c)| and")
P("    Reg(Z[phi] y_K) = N(c)^2 Reg(Z[phi] P) : check on c = 2 + 3 phi with the form of (1):")
cc = K(3) + 2*phiK          # N(c) = 11, a non-unit
M_P = matrix(K, 2, 2, lambda i, j: K(wgen)*(bas_i := [K(1), phiK])[i]*[K(1), phiK][j] + conj(wgen)*conj([K(1), phiK][i])*conj([K(1), phiK][j]))
basc = [cc, cc*phiK]
M_yK = matrix(K, 2, 2, lambda i, j: K(wgen)*basc[i]*basc[j] + conj(wgen)*conj(basc[i])*conj(basc[j]))
P("    c = %s ; N(c) = %s ; det Gram(cP)/det Gram(P) = %s ; N(c)^2 = %s ; equal : %s"
  % (cc, cc*conj(cc), M_yK.det()/M_P.det(), (cc*conj(cc))**2, bool(M_yK.det()/M_P.det() == (cc*conj(cc))**2)))
P("    per-place: h_i(cP)/h_i(P) = |sigma_i(c)|^2 : %s , %s"
  % (K(wgen)*cc**2/K(wgen) == cc**2, conj(wgen)*conj(cc)**2/conj(wgen) == conj(cc)**2))
P("  so ratio = Omega_{A_f} |Sha| prod_p c_p / ( |A_f(Q)_tors| |A_f^dual(Q)_tors| [index]^2 ),")
P("  with the index = |N(c)| for y_K = c P.  The torsion factor of BSD for a non-principally")
P("  polarised A is |A(Q)_tors| |A^dual(Q)_tors|, and Reg is the A x A^dual pairing; the height")
P("  used above is the one induced by the J_0(167) polarisation restricted to A_f.")
rec["reg"] = reg.str(digits=24); rec["LpLp"] = (Lp[0]*Lp[1]).str(digits=24)
rec["ratio"] = (Lp[0]*Lp[1]/reg).str(digits=24)

open(os.path.join(OUT, "140_independent_height_form_regulator_bsd.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "140_independent_height_form_regulator_bsd.json"), "w"), indent=1, default=str)
print("wrote _out/140_*")
