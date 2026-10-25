# 142_independent_satake_dictionary_and_ihara_poles.sage (2026-09-06)
# Independent check of Chapter 4 section 4.5.2d (receipt 137 blocks (1) and (3)) and of the
# Ihara/Hagedorn statements of Chapter 7 Link 13.
# (1) Satake parameters at p and the grand-canonical bookkeeping mu = log(alpha_p)/s: the algebraic
#     identity alpha_p p^-s = exp[-s(log p - log(alpha_p)/s)]; the cuspidal pair (1/2)log p +- i theta_p
#     and the Eisenstein pair (log p, 0) at s = 1; Deligne <=> Re mu = (1/2) log p at both parameters.
#     theta_2 at the two real places of the golden form; and the same at q = 3, 5, 7, 11, 13.
# (2) The [111] Bloch odds: p_0/p_1 = 2 + sqrt3 = cot(pi/12), tan^2(theta/2) = 2 - sqrt3 = tan(pi/12),
#     exactly in QQbar; the regulators of Q(sqrt3) and Q(sqrt5); the dephased entropy.
# (3) The level-167 determinant det(I - uB + 2u^2 I): its factorisation, the Eisenstein factor
#     (1-u)(1-2u), the golden factor, and the zero locations in u and in s = -log_2 u.
#     Julia's zeta(s) pole and the golden L-function's central zero, both at s = 1.
# output: _out/142_independent_satake_dictionary_and_ihara_poles.{txt,json}
import json, os
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
lines = []
def P(s=""):
    print(s); lines.append(str(s))
rec = {}
RF = RealField(200); PI = RF(pi)

# ---------------- (1) Satake dictionary ------------------------------------------------------
P("(1) SATAKE PARAMETERS AND CHEMICAL POTENTIALS  mu = log(alpha_p)/s")
sv, ap, pv = var('sv ap pv'); assume(pv > 0); assume(sv > 0); assume(ap > 0)
lhs = ap*pv**(-sv); rhs = exp(-sv*(log(pv) - log(ap)/sv))
P("  alpha p^-s == exp[-s(log p - log(alpha)/s)] : %s" % bool((lhs/rhs).simplify_full() == 1))
P("  grand canonical Tr e^{-s(H - mu Q)} with H = omega(a+a + b+b), Q = a+a - b+b, omega = log p:")
P("    weight of one quantum in the alpha mode = e^{-s omega + s mu} = alpha p^-s  <=>  mu = log(alpha)/s")
NF = Newforms(Gamma0(167), 2, names='a')
f6 = [g for g in NF if g.hecke_eigenvalue_field().degree() == 2][0]
Kf = f6.hecke_eigenvalue_field(); qe = f6.q_expansion(60)
embs = sorted(Kf.embeddings(RF), key=lambda e: RF(e(Kf.gen())))
P()
P("  golden newform f_6, level 167: Satake angles theta_q with a_q = 2 sqrt q cos theta_q")
P("  %4s %20s %20s %16s %16s %14s" % ("q", "a_q place1", "a_q place2", "theta/pi p1", "theta/pi p2", "Deligne 2sqrt q"))
th = {}
for q in (2, 3, 5, 7, 11, 13):
    aq = [RF(e(qe[q])) for e in embs]
    t = [(a/(2*RF(q).sqrt())).arccos() for a in aq]
    th[q] = t
    P("  %4d %20.15f %20.15f %16.12f %16.12f %14.10f" % (q, aq[0], aq[1], t[0]/PI, t[1]/PI, 2*RF(q).sqrt()))
P()
P("  at p = 2 (arithmetic normalisation, s = 1):")
P("    cuspidal place 1: alpha = sqrt2 e^{i theta}, mu = (1/2)log2 +- i theta = %.12f +- %.12f i"
  % (RF(2).log()/2, th[2][0]))
P("    cuspidal place 2: mu = %.12f +- %.12f i" % (RF(2).log()/2, th[2][1]))
P("    theta_2/pi = %.12f and %.12f  (receipt 137: 0.693856106095 , 0.429881019551)" % (th[2][0]/PI, th[2][1]/PI))
P("    Eisenstein a_2 = 3 = p + 1: Satake (2, 1), mu = (log 2, 0) = (%.12f, 0)" % RF(2).log())
P("    |diff| to receipt 137: %.3e , %.3e"
  % (abs(th[2][0]/PI - RF("0.693856106095")), abs(th[2][1]/PI - RF("0.429881019551"))))
P("  Deligne: |a_p| <= 2 sqrt p  <=>  the two Satake roots of X^2 - a_p X + p are complex conjugate")
P("    of modulus sqrt p  <=>  Re mu_p = (1/2) log p at BOTH parameters (the remainder is imaginary).")
P("    max |a_q|/(2 sqrt q) over q <= 13, both places = %.12f  (< 1)" %
  max(abs(RF(e(qe[q])))/(2*RF(q).sqrt()) for q in (2,3,5,7,11,13) for e in embs))
P("  Eisenstein Satake pair (p, 1) has |alpha| = p != sqrt p: NOT tempered; its mu is real.")
P("  numerical note: theta_2/pi (place 1) = %.12f vs log 2 = %.12f ; difference %.3e" %
  (th[2][0]/PI, RF(2).log(), abs(th[2][0]/PI - RF(2).log())))
rec["theta"] = {str(q): [str(th[q][0]), str(th[q][1])] for q in th}
P()

# ---------------- (2) the [111] Bloch odds ---------------------------------------------------
P("(2) THE [111] BLOCH ODDS AND THE TWO REGULATORS")
c111 = QQbar(1)/QQbar(3).sqrt()
odds = (1 + c111)/(1 - c111)
P("  cos theta_111 = 1/sqrt3 ; p_0 = (1 + cos)/2 = %s ; p_1 = %s" % (RF((1+c111)/2), RF((1-c111)/2)))
P("  p_0/p_1 = %s ; == 2 + sqrt3 : %s ; == cot(pi/12) : %s"
  % (RF(odds).str(digits=24), bool(odds == 2 + QQbar(3).sqrt()), bool(RF(odds) - 1/(PI/12).tan() == 0 or abs(RF(odds) - 1/(PI/12).tan()) < RF(2)**(-190))))
P("  tan^2(theta/2) = (1-cos)/(1+cos) = %s ; == 2 - sqrt3 : %s ; == tan(pi/12) : %s"
  % (RF((1-c111)/(1+c111)).str(digits=24), bool((1-c111)/(1+c111) == 2 - QQbar(3).sqrt()),
     abs(RF((1-c111)/(1+c111)) - (PI/12).tan()) < RF(2)**(-190)))
K3 = QuadraticField(3); K5 = QuadraticField(5)
P("  fundamental unit of Q(sqrt3) = %s ; regulator = %s" % (K3.units()[0], RF(K3.regulator()).str(digits=20)))
P("  log(2 + sqrt3) = %s   (chapter: 1.316957896924817)" % RF(odds).log().str(digits=20))
P("  fundamental unit of Q(sqrt5) = %s ; regulator = log phi = %s   (chapter: 0.481211825060)"
  % (K5.units()[0], RF(K5.regulator()).str(digits=20)))
P("  2 log phi (height per rung) = %s" % (2*RF(K5.regulator())).str(digits=20))
p0 = RF((1+c111)/2); p1 = RF((1-c111)/2)
S111 = -p0*p0.log() - p1*p1.log()
P("  dephased entropy -p0 log p0 - p1 log p1 = %s nats   (chapter: 0.515706736464)" % S111.str(digits=20))
P("  Gibbs bias needed: beta[(E1-E0) - mu(N1-N0)] = log(p0/p1) = %s (equal degeneracies)" % RF(odds).log().str(digits=20))
P("  cot(pi/12) = 2 + sqrt3 exactly (pi/12 = 15 deg): %s" % bool(QQbar(cot(pi/12)) == 2 + QQbar(3).sqrt()))
rec["odds"] = {"odds": str(RF(odds)), "log_odds": str(RF(odds).log()), "reg3": str(RF(K3.regulator())),
               "reg5": str(RF(K5.regulator())), "entropy": str(S111)}
P()

# ---------------- (3) the Ihara determinant, its factors and their zeros ----------------------
P("(3) det(I - uB + 2u^2 I) AT LEVEL 167: FACTORS AND ZEROS IN u AND IN s = -log_2 u")
Ru.<u> = PolynomialRing(QQ)
B = matrix(QQ, BrandtModule(167).hecke_matrix(2)); H = B.nrows()
Dm = (identity_matrix(Ru, H) - B.change_ring(Ru)*u + 2*u**2*identity_matrix(Ru, H)).det()
fac = Dm.factor()
P("  det(I - uB + 2u^2 I) has degree %d ; factorisation:" % Dm.degree())
for g, m in fac:
    P("    (%s)^%d" % (g, m))
eis = (1 - u)*(1 - 2*u)
P("  Eisenstein factor (1-u)(1-2u) divides: %s" % bool(Dm % eis == 0))
cp = B.charpoly(); T = cp.parent().gen()
# golden quartic: product over the two places of (1 - a_2 u + 2u^2) with a_2 = -phi, 1/phi
goldQ = Ru(u**2*(T**2 + T - 1)(1/u + 2*u)) if False else Ru((1 + 2*u**2)**2 + (1 + 2*u**2)*u - u**2)
P("  golden quartic (both places) = %s ; divides: %s" % (goldQ, bool(Dm % goldQ == 0)))
P("  Ihara bridge (receipt 59): det(I - uB + 2u^2 I) == u^H charpoly(B)(1/u + 2u) : %s"
  % bool(Dm == Ru(u**H*cp(1/u + 2*u))))
P()
P("  zeros in u, and s with u = 2^-s (so s = -log_2 u; complex u gives Re s = -log_2|u|):")
CFF = ComplexField(120)
def su(z):
    z = CFF(z); return -z.log()/CFF(2).log()
for lab, poly in [("Eisenstein (1-u)", Ru(1-u)), ("Eisenstein (1-2u)", Ru(1-2*u)), ("golden quartic", goldQ)]:
    rts = poly.roots(CFF, multiplicities=False)
    P("    %-20s roots u = %s" % (lab, ", ".join("%.10f%+.10fi" % (r.real(), r.imag()) for r in rts)))
    P("    %-20s        s = %s" % ("", ", ".join("%.10f%+.10fi" % (su(r).real(), su(r).imag()) for r in rts)))
P("  |u| = 1/sqrt2 for every golden root (Ramanujan circle) -> Re s = 1/2 exactly: %s"
  % all(abs(abs(r) - 1/RF(2).sqrt()) < RF(1e-30) for r in goldQ.roots(CFF, multiplicities=False)))
P("  x = 1/u_lepton = 2^s + 2^{1-s} (receipt 77): the Eisenstein/Ward factor 1 - 3u_lepton vanishes")
P("    at x = 3, i.e. 2^s + 2^{1-s} = 3, i.e. s = 1 or s = 0: %s , %s"
  % (RF(2)**1 + RF(2)**0 == 3, RF(2)**0 + RF(2)**1 == 3))
P("  Julia's primon gas Z = zeta(s) has its pole at s = 1; the golden global L(f_6, s) in the")
P("    arithmetic normalisation Lambda(s) = eps Lambda(2-s) has its centre and its simple zero at s = 1.")
P("    (The LOCAL golden factor's zeros sit on Re s = 1/2, the Ramanujan circle -- a different statement.)")
rec["ihara"] = {"eis_divides": bool(Dm % eis == 0), "gold_divides": bool(Dm % goldQ == 0),
                "bridge": bool(Dm == Ru(u**H*cp(1/u + 2*u)))}

open(os.path.join(OUT, "142_independent_satake_dictionary_and_ihara_poles.txt"), "w").write("\n".join(lines) + "\n")
json.dump(rec, open(os.path.join(OUT, "142_independent_satake_dictionary_and_ihara_poles.json"), "w"), indent=1, default=str)
print("wrote _out/142_*")
