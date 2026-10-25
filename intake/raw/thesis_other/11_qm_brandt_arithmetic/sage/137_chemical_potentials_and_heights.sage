# 137_chemical_potentials_and_heights.sage (2026-09-06)
# (1) Satake parameters -> primon-gas chemical potentials at p = 2 for the Eisenstein and golden sectors
#     (arithmetic normalisation, centre s = 1): mu_p = log(alpha_p)/s.
# (2) Regulator of the Z[phi]-line under h(c) = Tr(w c^2) = h_1 s1(c)^2 + h_2 s2(c)^2: det Gram(1, phi) = 5 N(w) = 5 h_1 h_2 (exact),
#     with h_1, h_2 from receipt 104 and L'(f_6^sigma, 1) from receipt 97.
# (3) The [111] Bloch odds ratio p_0/p_1 = (1 + 1/sqrt3)/(1 - 1/sqrt3) against cot(pi/12), 2 + sqrt3,
#     and the regulators of Q(sqrt3), Q(sqrt5).
# (4) Golden-sector trace heights L_{2n} = tr(B_2(167)^{2n}|odd) and their generating function.
# (5) sqrt|D| * L(f_6^sigma x chi_D, 1) at the Heegner D of receipt 137a, per place.
# output: _out/137_chemical_potentials_and_heights.txt

import json, os
out_lines = []
def P(s=""):
    print(s); out_lines.append(str(s))

RF = RealField(120)
K.<s5> = QuadraticField(5)
phi = (1 + s5)/2
sig = K.hom([-s5])          # the Galois conjugation sqrt5 -> -sqrt5

# ---- (1) Satake parameters at p = 2 ---------------------------------------
P("(1) SATAKE PARAMETERS AT p = 2 AND CHEMICAL POTENTIALS mu = log(alpha)/s AT s = 1")
p = 2
P("  Eisenstein sector: a_2 = p + 1 = 3, (alpha, beta) = (2, 1): mu = (log 2, 0) = (%.12f, 0)  [real; alpha/sqrt p = sqrt2 > 1, non-tempered]" % RF(2).log())
for lab, a2 in [("place sigma_1 (a_2 = -phi)", -phi), ("place sigma_2 (a_2 = 1/phi)", 1/phi)]:
    a = RF(a2)
    theta = (a / (2*RF(p).sqrt())).arccos()
    P("  golden %-28s a_2 = %.12f  theta_2 = %.12f  theta_2/pi = %.12f  mu = (1/2)log2 +/- i theta = %.12f +/- %.12f i" %
      (lab, a, theta, theta/RF.pi(), RF(p).log()/2, theta))
P("  Deligne |a_p| <= 2 sqrt p  <=>  theta_p real  <=>  Re mu_p = (1/2) log p at both Satake parameters")
P()

# ---- (2) Regulator of the Z[phi]-line -------------------------------------
P("(2) REGULATOR OF Z[phi].P UNDER h(c) = Tr_{Q(sqrt5)/Q}(w c^2) = sigma_1(w) sigma_1(c)^2 + sigma_2(w) sigma_2(c)^2")
PR.<x, y> = PolynomialRing(K)
w = x + y*s5
def conj_poly(f):
    return sum(sig(c) * PR({m: 1}) for m, c in f.dict().items())
def Tr(f):
    return f + conj_poly(f)
basis = [PR(1), PR(phi)]
G = matrix(PR, 2, 2, lambda i, j: Tr(w * basis[i] * basis[j]))
norm_form_phi = Tr(w * PR(phi) * conj_poly(PR(phi)))
P("  (norm form Tr(w c cbar) at c = phi would give %s = -Tr(w) < 0: not a height)" % norm_form_phi)
detG = G.det()
Nw = w * conj_poly(w)
P("  Gram(1, phi) = %s" % [[str(G[i, j]) for j in range(2)] for i in range(2)])
P("  det Gram      = %s" % detG)
P("  5 * N(w)      = %s" % (5*Nw))
P("  det Gram == 5 N(w) == 5 sigma_1(w) sigma_2(w): %s" % (detG == 5*Nw))
h1 = RF("0.176895449810"); h2 = RF("0.141127694506")            # receipt 104, D = -20, -23, -35 rung
Lp1 = RF("0.81964228357730492843930677876522")                    # receipt 97
Lp2 = RF("1.11670077306332327801912292339801")
reg = 5*h1*h2
P("  h_1 = %.12f  h_2 = %.12f  h_1 + h_2 = %.12f  (receipt 104, common Heegner rung)" % (h1, h2, h1 + h2))
P("  Reg(Z[phi].y_K) = 5 h_1 h_2 = %.12f" % reg)
P("  L'(f^s1, 1) L'(f^s2, 1) = %.12f  (= L^(2)(A_f, 1)/2!, receipt 97)" % (Lp1*Lp2))
P("  L'L' / Reg = %.12f  (= Omega_A |Sha| prod c_p / (|tors|^2 [index]^2) by BSD; period not computed)" % (Lp1*Lp2/reg))
P()

# ---- (3) The [111] Bloch odds ratio -----------------------------------------
P("(3) [111] BLOCH ODDS RATIO")
c = 1/sqrt(3)
odds = (1 + c)/(1 - c)
P("  p_0/p_1 = (1 + 1/sqrt3)/(1 - 1/sqrt3) = %s" % odds.simplify_full())
P("  == 2 + sqrt3: %s" % bool(odds == 2 + sqrt(3)))
P("  cot(pi/12) = %.20f   2 + sqrt3 = %.20f   odds = %.20f" % (RF(1)/RF.pi().__truediv__(12).tan(), RF(2) + RF(3).sqrt(), RF(odds)))
P("  tan^2(theta_111/2) = (1 - c)/(1 + c) = %s == tan(pi/12) = 2 - sqrt3: %s" % (((1 - c)/(1 + c)).simplify_full(), bool((1 - c)/(1 + c) == 2 - sqrt(3))))
K3 = QuadraticField(3); K5 = QuadraticField(5)
P("  fundamental unit of Q(sqrt3): %s   regulator log(2+sqrt3) = %.15f   log(odds) = %.15f" % (K3.units()[0], RF(K3.regulator()), RF(odds).log()))
P("  fundamental unit of Q(sqrt5): %s   regulator log(phi)     = %.15f   ladder rung (mass) = log phi, (height) = 2 log phi = %.15f" % (K5.units()[0], RF(K5.regulator()), 2*RF(K5.regulator())))
P("  dephased entropy S(p_0, p_1) = %.12f nats" % (-(RF(odds)/(1+RF(odds)))*(RF(odds)/(1+RF(odds))).log() - (1/(1+RF(odds)))*(1/(1+RF(odds))).log()))
P()

# ---- (4) Golden-sector trace heights ----------------------------------------
P("(4) GOLDEN-SECTOR TRACE HEIGHTS L_{2n} = Tr(phi^{2n}) AND GENERATING FUNCTION")
B = BrandtModule(167).hecke_matrix(2)
cp = B.charpoly()
T = cp.parent().gen()
assert cp % (T^2 + T - 1) == 0
lam = [-phi, 1/phi]
L2n = [K(sum(l^(2*n) for l in lam)) for n in range(1, 8)]
P("  tr(B^{2n}|odd) = L_{2n}, n = 1..7: %s" % [ZZ(v) for v in L2n])
u = PowerSeriesRing(QQ, 'u', default_prec=16).gen()
gen = sum(ZZ(sum(l^(2*n) for l in lam)) * u^(2*n) for n in range(0, 8))
P("  sum_{n>=0} L_{2n} u^{2n} = %s + O(u^16)" % gen)
Rr = PolynomialRing(QQ, 'v'); v = Rr.gen()
closed = (2 - 3*v^2)/(1 - 3*v^2 + v^4)
P("  closed form (2 - 3u^2)/(1 - 3u^2 + u^4): series agrees to O(u^16): %s" % (closed(u) - gen).is_zero())
P("  1 - 3u^2 + u^4 = (1 - phi^2 u^2)(1 - phi^-2 u^2): %s" % bool(expand((1 - phi^2*x^2)*(1 - x^2/phi^2)) == 1 - 3*x^2 + x^4))

# ---- (5) sqrt|D| * L(f x chi_D, 1) at the Heegner D of receipt 137a ---------
P("(5) sqrt|D| * L(f_6^sigma x chi_D, 1) FROM RECEIPT 137a (Heegner D only)")
import re
emb = 0; sqrtDL = {}
for line in open("_out/137a_twisted_root_numbers.txt"):
    if line.startswith("--- embedding"):
        emb = int(line.split()[2])
    m = re.match(r"\s*D = (-\d+)\s+\(D/167\) = (-?1)\s+h = (\d+)\s+rootno = (-?1)\s+L\(f x chi_D, 1\) = ([0-9.Ee+-]+)", line)
    if m and m.group(2) == "1":
        D = int(m.group(1)); val = RF(m.group(5)) * RF(-D).sqrt()
        sqrtDL.setdefault(D, {})[emb] = val
for D in sorted(sqrtDL, reverse=True):
    P("  D = %4d  sqrt|D| L(place 1) = %.12f  sqrt|D| L(place 2) = %.12f" % (D, sqrtDL[D][1], sqrtDL[D][2]))
ref = sqrtDL[-20]
P("  ratios to D = -20:  " + "  ".join("D=%d: (%.10f, %.10f)" % (D, sqrtDL[D][1]/ref[1], sqrtDL[D][2]/ref[2]) for D in sorted(sqrtDL, reverse=True)))
P("  1/phi^2 = %.10f   phi^2 = %.10f" % (1/phi**2, phi**2))

os.makedirs("_out", exist_ok=True)
with open("_out/137_chemical_potentials_and_heights.txt", "w") as f:
    f.write("\n".join(out_lines) + "\n")
with open("_out/137_chemical_potentials_and_heights.json", "w") as f:
    json.dump({"h1": float(h1), "h2": float(h2), "reg_5h1h2": float(reg), "LpLp": float(Lp1*Lp2),
               "LpLp_over_reg": float(Lp1*Lp2/reg), "odds_111": float(RF(odds)), "log_odds_111": float(RF(odds).log()),
               "reg_Q_sqrt3": float(RF(K3.regulator())), "reg_Q_sqrt5": float(RF(K5.regulator())),
               "L_2n": [int(ZZ(vv)) for vv in L2n]}, f, indent=1)
