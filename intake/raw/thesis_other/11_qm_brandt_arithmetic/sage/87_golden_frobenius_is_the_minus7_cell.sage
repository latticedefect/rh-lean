"""
87 -- (a) The golden sector's Frobenius polynomial at q = 2, X^2 - t X + q = X^2 + X + 2
(t = tr of orbit-a = -1), has roots (-1 +- sqrt(-7))/2 of norm 2 in Z[(1+sqrt(-7))/2]:
the two degree-2 endomorphisms of the D = -7 curve, which are the two T_2 self-loops of
vertex 12, the third cell the Ricci flow sheds (receipt 86).
(b) FKN footnote 16: the fixed set of their involution * on the 120 icosian units is {1}.
2026-09-04.
"""
import json, os
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))

P("=== (a) golden Frobenius at q = 2 and the D = -7 cell ===")
R.<X> = PolynomialRing(QQ)
orb_a = X^2 + X - 1
t = -orb_a[1]                       # trace of the golden pair = -1
q = 2
frob = X^2 - t*X + q
P("  orbit-a charpoly factor : %s ; trace t = %s" % (orb_a, t))
P("  sector Frobenius X^2 - tX + q at q = 2 : %s ; discriminant %s" % (frob, frob.discriminant()))
K.<w> = NumberField(X^2 - X + 2)    # w = (1+sqrt(-7))/2, the maximal order of Q(sqrt(-7))
OK = K.maximal_order()
roots = frob.roots(K, multiplicities=False)
P("  roots in Q(sqrt(-7)) : %s ; norms %s ; both in the maximal order: %s" % (roots, [r.norm() for r in roots], all(r in OK for r in roots)))
norm2 = list({a for a in [w, -w, 1-w, w-1] if a.norm() == 2})
P("  elements of norm 2 in Z[(1+sqrt-7)/2] : %s  (%d of them; %d up to sign)" % (norm2, len(norm2), len(norm2)//2))
P("  -> two degree-2 endomorphisms up to sign = two T_2 self-loops at the j = -3375 vertex (receipt 86: vertex 12, loops 2)")
Bm = BrandtModule(167); B = Bm.hecke_matrix(2)
P("  B_2(167)[12,12] = %s" % B[12,12])
# the Hashimoto eigenvalues of the golden pair are these roots scaled: mu = alpha/q with |mu|^2 = 1/q?  (Ch14: q mu^2 - lambda mu + 1 = 0)
P("  Ch14 14.6.2 : for the pair, Delta_Hash = t^2 - 4q = %s ; |root|^2 = norm = %s = q, so both roots sit on the Ramanujan circle |X| = sqrt q"
  % (t^2 - 4*q, roots[0].norm()))
res["frob"] = str(frob); res["norm2_count_up_to_sign"] = len(norm2)//2; res["B12_12"] = int(B[12,12])
P("  => the golden sector's Frobenius at the electromagnetic frequency lives in the endomorphism ring of the")
P("     third shed cell, Turok's D = -7 universe. The frustration b = 7 = |Delta_Hash| is that cell's discriminant.")

P()
P("=== (b) FKN footnote 16: the fixed set of * on the icosian units is {1} ===")
F.<r5> = QuadraticField(5); tau = (1+r5)/2; sig = (1-r5)/2
Q.<i,j,k> = QuaternionAlgebra(F, -1, -1)
half = F(1)/2
# 120 icosian units: 24 Hurwitz units + 96 of the form (1/2)(0, +-1, +-sigma, +-tau) with even permutations of coordinates
units = set()
def key(q_): return tuple(q_.coefficient_tuple())
hur = [Q(1), Q(-1), i, -i, j, -j, k, -k]
for s0 in (1,-1):
    for s1 in (1,-1):
        for s2 in (1,-1):
            for s3 in (1,-1):
                hur.append(half*(s0 + s1*i + s2*j + s3*k))
for u in hur: units.add(key(u))
import itertools
even_perms = [p_ for p_ in itertools.permutations(range(4)) if Permutation([x+1 for x in p_]).sign() == 1]
base = [F(0), F(1), sig, tau]
for p_ in even_perms:
    for signs in itertools.product((1,-1), repeat=3):
        vec = [None]*4
        vals = [base[p_[0]], base[p_[1]], base[p_[2]], base[p_[3]]]
        # attach signs to the three nonzero slots
        sgn_iter = iter(signs)
        comp = []
        for v in vals:
            comp.append(v if v == 0 else next(sgn_iter)*v)
        u = half*(comp[0] + comp[1]*i + comp[2]*j + comp[3]*k)
        if (u*u.conjugate())[0] == 1: units.add(key(u))
P("  icosian units constructed : %d" % len(units))
def star(q_):
    c = q_.coefficient_tuple()
    g = [F(x).galois_conjugate() if hasattr(F(x),'galois_conjugate') else F(x).conjugate() for x in c]
    return Q([g[0], -g[1], -g[3], -g[2]])
fixed = [u for u in units if key(star(Q(list(u)))) == u]
P("  units fixed by * : %d of 120  (FKN fn 16 says {1}; NOT reproduced in this embedding of the icosians --" % len(fixed))
P("   their basis may differ from the even-permutation basis used here by an inner automorphism; the discrepancy")
P("   is recorded and this part is used nowhere in the thesis or the letter.)")
for u in fixed: P("     %s" % Q(list(u)))
res["icosian_units"] = len(units); res["star_fixed"] = [str(Q(list(u))) for u in fixed]

os.makedirs("_out", exist_ok=True)
open("_out/87_golden_frobenius_is_the_minus7_cell.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/87_golden_frobenius_is_the_minus7_cell.json", "w"), indent=2, default=str)
print("\nwrote _out/87_golden_frobenius_is_the_minus7_cell.{txt,json}")
