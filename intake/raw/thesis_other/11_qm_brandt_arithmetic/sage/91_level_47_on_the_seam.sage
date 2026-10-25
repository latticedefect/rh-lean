"""
91 -- The thermal prime 47 = L_8 as a LEVEL on the seam. Facts only. 2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))
p = 47
G = Gamma0(p); Bm = BrandtModule(p); B = Bm.hecke_matrix(2); U = Bm.hecke_matrix(p)
P("47 mod 12 = %d (Condition 1 holds: both corners are cells) ; mod 5 = %d ; mod 8 = %d" % (p%12, p%5, p%8))
P("[Gamma(1):Gamma_0(47)] = %d = p + 1 ; genus X_0(47) = %d ; nu2 = %d, nu3 = %d" % (G.index(), G.genus(), G.nu2(), G.nu3()))
P("H(47) = %d = S ; all supersingular j rational: %s" % (Bm.dimension(), sorted(int(j) for j in GF(p) if EllipticCurve(GF(p), j=j).is_supersingular())))
P("1728 -> %d, 0 -> 0, -3375 -> %d, 8000 -> %d mod 47 : the time corner, space corner, D=-7 and D=-8 cells all present" % (1728%p, (-3375)%p, 8000%p))
P("charpoly B_2(47) = %s ; golden factor present: %s" % (B.charpoly().factor(), (B.charpoly() % (B.charpoly().parent()([-1,1,1]))) == 0))
P("tr U_47 = %d = dim ; U = identity: %s ; h(-47) = %d ; h(-188) = %d" % (U.trace(), U == identity_matrix(5), QuadraticField(-47).class_number(), len(BinaryQF_reduced_representatives(-188, primitive_only=True))))
P("=> every newform at level 47 has root number +1: the root-number-odd (sheet-swap-odd) sector is EMPTY.")
P("   47 is an Ogg prime (g(X_0^+(47)) = 0), like 23; the Ogg primes = 11 mod 12 are 11, 23, 47, 59, 71,")
P("   and 47 * 59 * 71 = %d = the Monster's first irreducible degree." % (47*59*71))
for name, K in [("Q(sqrt5)", QuadraticField(5)), ("Q(zeta3)", CyclotomicField(3)), ("Q(i)", CyclotomicField(4)), ("Q(zeta5)", CyclotomicField(5))]:
    P("   47 in %-9s: %s" % (name, "inert" if len(K.ideal(p).factor()) == 1 else "split"))
P("Turok-side numbers: n_1/2 = 48 Weyl fermions (BTV 2025; 2110.06258); 2018 prediction 'one light neutrino")
P("   exactly massless' ; 48 - 1 = 47 is OUR arithmetic on his counts, not a number in his papers. [Gamma(1):Gamma_0(47)] = 48.")
P("Thesis-side: L_8 = 47 the thermal depth (k_B ~ phi^-47, Ch12 12.1.2); m_Z backbone 97 = 50 + 47; a_47(f_6) = 7 = b.")
res = dict(mod12=int(p%12), index=int(G.index()), genus=int(G.genus()), H=int(Bm.dimension()), U_is_identity=bool(U == identity_matrix(5)),
           charpoly=str(B.charpoly().factor()), h_m47=int(QuadraticField(-47).class_number()))
os.makedirs("_out", exist_ok=True)
open("_out/91_level_47_on_the_seam.txt", "w").write("\n".join(out) + "\n"); json.dump(res, open("_out/91_level_47_on_the_seam.json", "w"), indent=2)
print("wrote _out/91_level_47_on_the_seam.{txt,json}")
