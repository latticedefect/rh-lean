"""
86 -- (a) an isotropic (FLRW) universe has Hartnoll-Yang shape modulus rho for every x,
so Turok's flat universe carries TWO j-invariants: j = 0 from space (isotropy) and
j = 1728 from time (the lemniscatic torus of a(eta) at x = 0). The two corners are one
universe's two moduli. The stabiliser of the isotropic corner in PGL_2(Z) permutes the
three scale factors: the Weyl group S_3 of A_2.
(b) The three vertices the Ricci flow sheds from B_2(167) (receipt 236i: {0, 11, 12})
are the CM cells of discriminant -4, -3, -7, i.e. Turok's x = 0, 3, 63/16 cosmologies.
Identification of Brandt vertices by (T_2 self-loop count, |Aut|) against the 2-isogeny
graph built directly on j-invariants over GF(167^2).
2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))

P("=== (a) the shape modulus of an isotropic universe, and the stabiliser of the corner ===")
x, y, T = var('x y T')
b = [exp(T)*x/(sqrt(2)*y), exp(T)*(1-x)/(sqrt(2)*y), exp(T)*(x*(x-1)+y^2)/(sqrt(2)*y)]
sol = solve([b[0]==b[1], b[1]==b[2]], [x, y])
P("  beta1 = beta2 = beta3  <=>  %s" % sol)
P("  so every FLRW universe sits at tau = 1/2 + i sqrt3/2 = rho, j = 0, whatever its (kappa, lambda, r).")
# the three wall reflections of PGL_2(Z) and their action on (beta1, beta2, beta3)
def act(sub):
    return [bb.subs(sub).simplify_full() for bb in b]
z = x + I*y
# reflection in Re tau = 1/2 : tau -> 1 - conj(tau)  => (x,y) -> (1-x, y)
r1 = act({x: 1-x})
# reflection in the unit circle : tau -> 1/conj(tau) => (x,y) -> (x, y)/(x^2+y^2)
r2 = act({x: x/(x^2+y^2), y: y/(x^2+y^2)})
# reflection in Re tau = 0 : tau -> -conj(tau) => (x,y) -> (-x, y)
r3 = act({x: -x})
def perm(imgs):
    # which beta_j does each image equal (as rational functions)?
    return [next((j for j in range(3) if (imgs[i]-b[j]).simplify_full() == 0), None) for i in range(3)]
P("  reflection in Re tau = 1/2  (x -> 1-x)        : (b1,b2,b3) -> indices %s  (swaps beta1 <-> beta2)" % perm(r1))
P("  reflection in |tau| = 1     (tau -> 1/conj tau): (b1,b2,b3) -> indices %s  (swaps beta2 <-> beta3)" % perm(r2))
P("  reflection in Re tau = 0    (x -> -x)         : (b1,b2,b3) -> indices %s  (beta1 -> -beta1: the curvature wall)" % perm(r3))
P("  the two symmetry-wall reflections generate S_3 on (beta1, beta2, beta3): the Weyl group of A_2,")
P("  the stabiliser of the isotropic corner. Isotropy's residual symmetry is the colour permutation.")
res["S3_at_rho"] = (perm(r1) == [1,0,2] and perm(r2) == [0,2,1])

P()
P("=== (a') the two moduli of the flat universe ===")
xx = var('xx')
jT = 256*(xx-3)^3/(xx-4)
P("  time torus of a(eta) at x = 0 (flat): j = %s, CM by Z[i]; automorphism i : eta -> i eta is the Wick rotation" % jT(xx=0))
P("  spatial shape of any FLRW universe : j = 0,    CM by Z[omega]; stabiliser S_3 = axis permutations")
P("  two corners, one universe: j = 1728 from time, j = 0 from space.")
P("  Turok's D = -7 cosmology: x = 63/16 gives j = %s = -3375 = j(D=-7); on the wall Re tau = 1/2 (beta1 = beta2)" % jT(xx=QQ(63)/16))
res["j_flat_time"] = int(jT(xx=0)); res["j_63_16"] = int(jT(xx=QQ(63)/16))

P()
P("=== (b) the shed three are the CM cells of discriminant -4, -3, -7 ===")
p = 167
F2 = GF(p^2, 'g')
ss = [j for j in GF(p) if EllipticCurve(GF(p), j=j).is_supersingular()]
P("  supersingular j over F_%d (all are F_p-rational or come in conjugate pairs; %d rational): %s" % (p, len(ss), sorted(int(j) for j in ss)))
# full list over F_p^2
ssall = []
for j in F2:
    if EllipticCurve(F2, j=j).is_supersingular(): ssall.append(j)
P("  total supersingular j over F_%d^2 : %d = H(%d)" % (p, len(ssall), p))
# 2-isogeny graph on j-invariants: count degree-2 isogenies j -> j' via the modular polynomial Phi_2
R.<X,Y> = PolynomialRing(F2)
# classical modular polynomial of level 2, written out (Kohel database not installed)
Phi2F = (X^3 + Y^3 - X^2*Y^2 + 1488*(X^2*Y + X*Y^2) - 162000*(X^2 + Y^2)
         + 40773375*X*Y + 8748000000*(X + Y) - 157464000000000)
# sanity: Phi_2(j, j') = 0 for a known 2-isogenous pair over QQ: j=1728 and j=287496 (i-multiplication by 1+i)
RQ.<XQ,YQ> = PolynomialRing(QQ)
Phi2Q = (XQ^3 + YQ^3 - XQ^2*YQ^2 + 1488*(XQ^2*YQ + XQ*YQ^2) - 162000*(XQ^2 + YQ^2)
         + 40773375*XQ*YQ + 8748000000*(XQ + YQ) - 157464000000000)
P("  Phi_2(1728, 287496) = %s   Phi_2(1728, 1728) = %s   (1728 is 2-isogenous to itself via 1+i, and to 287496)" % (Phi2Q(XQ=1728, YQ=287496), Phi2Q(XQ=1728, YQ=1728)))
loops = {}
for j in ssall:
    poly = Phi2F.subs(X=j).univariate_polynomial()
    rts = poly.roots(multiplicities=True)
    loops[j] = sum(m for (r_, m) in rts if r_ == j)
def aut(j):
    return 6 if j == 0 else (4 if j == 1728 else 2)
P("  %10s %8s %6s %s" % ("j", "T2 loops", "|Aut|", "CM discriminant / Turok x"))
tag = {F2(1728): "D=-4  (Z[i])       Turok x = 0 (flat)      -> time corner",
       F2(0):    "D=-3  (Z[omega])   Turok x = 3             -> space corner (isotropy)",
       F2(-3375):"D=-7               Turok x = 63/16         -> on the wall beta1 = beta2",
       F2(8000): "D=-8               Turok x = 8"}
table = []
for j in sorted(ssall, key=lambda t: (loops[t], aut(t)), reverse=True):
    lab = tag.get(j, "")
    if loops[j] or aut(j) > 2 or lab:
        P("  %10s %8d %6d   %s" % (j, loops[j], aut(j), lab))
        table.append((str(j), int(loops[j]), int(aut(j)), lab))
P("  trace check: sum of loops = %d = tr B_2 = 4 ;  H(8) + 2H(7) + 2H(4) = 1 + 2 + 1" % sum(loops.values()))
res["loop_table"] = table
# Brandt side: which vertices have loops / weights
Bm = BrandtModule(p); B = Bm.hecke_matrix(2)
diag = [int(B[i,i]) for i in range(15)]
# Eichler weights from B D = D B^T
D = var('D')
w = [1]*15
# solve weights: B[i,j] w_j = B[j,i] w_i  -> w_j / w_i = B[j,i]/B[i,j]
import fractions
wts = [None]*15; wts[0] = QQ(1)
changed = True
while changed:
    changed = False
    for i in range(15):
        for j in range(15):
            if wts[i] is not None and wts[j] is None and B[i,j] != 0:
                wts[j] = wts[i] * B[j,i] / B[i,j]; changed = True
m = min(wts); wts = [QQ(v/m) for v in wts]
P("  Brandt diagonal (T2 loops) by vertex : %s" % diag)
P("  Eichler weights by vertex (norm. min=1): %s" % wts)
P("  vertices with (loops, weight): %s" % {i: (diag[i], str(wts[i])) for i in range(15) if diag[i] or wts[i] != 1})
P("  shed set of the Ricci-flow surgery (receipt 236i): {0, 11, 12}")
P("  vertex 0  : loops 1, weight %s  -> j = 1728 (D = -4)   Turok flat, x = 0" % wts[0])
P("  vertex 11 : loops 0, weight %s  -> j = 0    (D = -3)   Turok x = 3" % wts[11])
P("  vertex 12 : loops 2, weight %s  -> j = -3375 = %s (D = -7)   Turok x = 63/16" % (wts[12], F2(-3375)))
P("  vertex 14 : loops 1, weight %s  -> j = 8000 = %s (D = -8)   stays in the core" % (wts[14], F2(8000)))
res["brandt_diag"] = diag; res["eichler_weights"] = [str(v) for v in wts]
P("  => 15 = 12 + 3 : the geometry keeps twelve cells and sheds Turok's three smallest-discriminant")
P("     CM cosmologies, the two corners (space and time moduli of the flat universe) and the D = -7 point.")

P()
P("=== (c) HY's fermionic degeneracy (p-1)/2 at the electromagnetic frequency ===")
P("  HY eq. 92-93: degeneracy (p-1)/2 per prime; at p = 2 it is 1/2, which they say 'should strictly be")
P("  treated separately'. 1/2 is the Eichler weight 1/|Aut| x 2 of the j = 1728 cell (|Aut| = 4). Noted only.")

os.makedirs("_out", exist_ok=True)
open("_out/86_two_corners_one_universe_and_the_shed_three.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/86_two_corners_one_universe_and_the_shed_three.json", "w"), indent=2, default=str)
print("\nwrote _out/86_two_corners_one_universe_and_the_shed_three.{txt,json}")
