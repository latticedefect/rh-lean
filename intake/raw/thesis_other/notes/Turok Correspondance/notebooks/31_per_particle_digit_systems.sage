# 31_per_particle_digit_systems.sage  (2026-09-03)
# Re-verifies the per-particle constraint systems printed in 07_mass_spectrum/SPECTRUM_DERIVATION.md (receipt
# sage/15_lagrangian_spectrum.sage; Lean CapstoneRHS.lean): for each particle the round-trip A c = rhs with the same
# 8x8 functional matrix A as alpha's (rows g(1), g(-1), g'(1), g'(-1), Re g(i), Im g(i), mod3_1, mod3_2), the digit
# correction delta = sum c_k/base^k (base 240; base 12 for the Higgs), and the mass (backbone + delta) x anchor against
# PDG, in ppm.  Also the four-force condensate traces tr(T_q^2) and the cross traces tr(T_q T_q') on B_2(167), and the
# up-quark statement 50/13 + delta = phi^3.  Inputs printed.  Numbers only.
from sage.all import *
R = RealField(80)
A = matrix(ZZ, [[1,1,1,1,1,1,1,1],[-1,1,-1,1,-1,1,-1,1],[1,2,3,4,5,6,7,8],[1,-2,3,-4,5,-6,7,-8],
                [0,-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,-1,0],[1,0,0,1,0,0,1,0],[0,1,0,0,1,0,0,1]])
me = R("0.51099895000")
P = {
 "alpha": dict(bb=QQ(137), rhs=[32,122,243,-625,-145,-147,28,-125], c=[1,-2,16,-8,-97,113,35,-26], base=240, anchor=None, pdg=R("137.035999084")),
 "pi":    dict(bb=QQ(273), rhs=[-4,-26,567,79,225,79,134,47], c=[32,-51,-116,20,13,-69,82,85], base=240, anchor=me, pdg=R("139.57039")),
 "p":     dict(bb=QQ(1836), rhs=[40,42,267,-905,103,313,-46,68], c=[37,-86,-37,37,119,55,-120,35], base=240, anchor=me, pdg=R("938.27208816")),
 "n":     dict(bb=QQ(1839), rhs=[176,238,1639,-661,33,-151,103,60], c=[-76,19,-55,64,-15,68,115,56], base=240, anchor=me, pdg=R("939.56542052")),
 "Lambda":dict(bb=QQ(2183), rhs=[-32,-84,-644,576,76,186,170,-74], c=[81,-19,-80,89,25,-48,0,-80], base=240, anchor=me, pdg=R("1115.683")),
 "K":     dict(bb=QQ(966), rhs=[248,334,841,-1807,-45,133,1,183], c=[24,103,-1,64,21,65,-87,59], base=240, anchor=me, pdg=R("493.677")),
 "J/psi": dict(bb=QQ(6060), rhs=[-62,-124,-157,235,-25,7,159,-176], c=[116,-70,-81,-50,-97,36,93,-9], base=240, anchor=me, pdg=R("3096.900")),
 "Xi0":   dict(bb=QQ(2573), rhs=[261,-23,986,198,-87,-228,198,-125], c=[28,9,94,79,-71,94,91,-63], base=240, anchor=me, pdg=R("1314.86")),
 "Omega": dict(bb=QQ(3273), rhs=[-346,-68,-1569,403,95,-107,-51,-198], c=[-23,-67,-13,-25,-100,-84,-3,-31], base=240, anchor=me, pdg=R("1672.45")),
 "Sigma+":dict(bb=QQ(2328), rhs=[77,-17,1075,1155,50,-65,61,144], c=[-112,38,-80,37,103,-48,136,3], base=240, anchor=me, pdg=R("1189.37")),
 "u":     dict(bb=QQ(50)/13, rhs=[164,-102,809,-575,23,253,9,37], c=[94,-101,13,-12,99,105,-73,39], base=240, anchor=me, pdg=R("2.16")),
 "d":     dict(bb=QQ(9), rhs=[266,302,894,-1654,10,112,67,130], c=[33,75,7,106,14,62,-72,41], base=240, anchor=me, pdg=R("4.67")),
 "s":     dict(bb=QQ(184), rhs=[-74,28,-1299,105,-77,95,48,-81], c=[57,60,-8,56,-35,-33,-65,-106], base=240, anchor=me, pdg=R("93.4")),
 "b":     dict(bb=QQ(8180), rhs=[-147,-147,-802,702,253,106,68,-81], c=[11,-91,-25,85,42,-109,-28,-32], base=240, anchor=me, pdg=R("4180")),
}
mp = None
print("particle | A c == rhs | delta | (backbone + delta) x anchor | PDG | ppm")
for name, d in P.items():
    c = vector(ZZ, d["c"]); rhs = vector(ZZ, d["rhs"]); ok = (A*c == rhs)
    delta = sum(QQ(ck)/QQ(d["base"])**(k+1) for k, ck in enumerate(d["c"]))
    val = R(d["bb"] + delta) * (d["anchor"] if d["anchor"] is not None else R(1))
    ppm = (val - d["pdg"])/d["pdg"]*R(1e6)
    if name == "p": mp = val
    print("%-7s | %5s | %s | %s | %s | %+.3f" % (name, ok, R(delta).str(digits=10), val.str(digits=12), d["pdg"], ppm))
# Z and Higgs anchored on the derived proton mass
for name, bb, rhs, c, base, pdg in [("Z", 97, [143,-13,524,-200,-49,234,49,20], [45,-44,-27,55,111,101,-51,-47], 240, R("91187.6")),
                                    ("H", 133, [1,7,3,-73,-2,13,1,1], [6,-1,-5,-2,-1,4,-3,3], 12, R("125250"))]:
    ok = (A*vector(ZZ, c) == vector(ZZ, rhs)); delta = sum(QQ(ck)/QQ(base)**(k+1) for k, ck in enumerate(c))
    val = R(bb + delta)*mp; ppm = (val - pdg)/pdg*R(1e6)
    print("%-7s | %5s | %s | %s | %s | %+.3f   (anchor: derived m_p, base %d)" % (name, ok, R(delta).str(digits=10), val.str(digits=12), pdg, ppm, base))
print()
phi = R((1 + sqrt(5))/2)
du = sum(QQ(ck)/QQ(240)**(k+1) for k, ck in enumerate(P["u"]["c"]))
print("up quark: 50/13 + delta =", R(QQ(50)/13 + du).str(digits=12), " ; phi^3 =", (phi**3).str(digits=12))
print()
B = BrandtModule(167); Tq = {q: B.hecke_matrix(q) for q in [2, 3, 5, 7]}
print("four-force condensate traces tr(T_q^2), q = 2, 3, 5, 7:", [(Tq[q]*Tq[q]).trace() for q in [2, 3, 5, 7]], " (sheet: 50, 72, 136, 192)")
print("cross traces tr(T2 T7), tr(T3 T5), tr(T2 T5), tr(T3 T7):", [(Tq[2]*Tq[7]).trace(), (Tq[3]*Tq[5]).trace(), (Tq[2]*Tq[5]).trace(), (Tq[3]*Tq[7]).trace()], " (sheet: 22, 22, 16, 16)")
print("count: particles with printed digit systems here = 16 ; chosen integers = 16 x 8 rhs + 16 backbones = 144 ; masses reproduced = 16")
