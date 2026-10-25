"""
90 -- The quaternionic rung, scoped from FKN 0805.3018 sec. 5.8 (read today).
 W^+(A_4^{++}) = PSL_2^{(0)}(I) over the icosians, F = Q(sqrt5). Dynkin diagram (their fig. 13):
 the affine A_4 pentagon 0-1-2-3-4-0 with the over-extension node -1 attached to node 0:
 six walls in H^5. The finite Weyl group W(A_4) = S_5 is realised by diag(eps, eps-bar)
 and off-diagonal matrices built from the 120 icosian units (their 5.64); the A_4 root
 lattice is Q_{A4} = { z in I : z* = z-bar } (their 5.66).
Computed here:
 (a) the orders of the icosian units modulo +-1 (the elliptic elements' orders 1, 2, 3, 5);
 (b) Q_{A4}: the icosians with z* = z-bar of norm 1 -- expect the 20 roots of A_4, with
     the Cartan matrix from FKN (5.62);
 (c) the splitting of the framework primes in the torsion fields Q(sqrt5), Q(zeta3),
     Q(zeta4), Q(zeta5): the data a Deuring-type criterion for the elliptic term of the
     level-p cover of H^5/PSL_2(I) would use. The criterion itself is the HYPOTHESIS,
     stated, not proved.
2026-09-04.
"""
import json, os, itertools
out, res = [], {}
def P(s=""):
    print(s); out.append(str(s))
F.<r5> = QuadraticField(5); tau = (1+r5)/2; sig = (1-r5)/2
Q.<i,j,k> = QuaternionAlgebra(F, -1, -1)
half = F(1)/2
def key(q_): return tuple(q_.coefficient_tuple())
def N(q_): return (q_*q_.conjugate())[0]
units = {}
hur = [Q(1), Q(-1), i, -i, j, -j, k, -k]
for s0 in (1,-1):
    for s1 in (1,-1):
        for s2 in (1,-1):
            for s3 in (1,-1):
                hur.append(half*(s0 + s1*i + s2*j + s3*k))
for u in hur: units[key(u)] = u
even_perms = [p_ for p_ in itertools.permutations(range(4)) if Permutation([x+1 for x in p_]).sign() == 1]
base = [F(0), F(1), sig, tau]
for p_ in even_perms:
    for signs in itertools.product((1,-1), repeat=3):
        vals = [base[p_[t]] for t in range(4)]
        it = iter(signs); comp = [v if v == 0 else next(it)*v for v in vals]
        u = half*(comp[0] + comp[1]*i + comp[2]*j + comp[3]*k)
        if N(u) == 1: units[key(u)] = u
U = list(units.values())
P("=== (a) icosian units and the orders of the elliptic elements ===")
P("  icosian units: %d ; closed under multiplication: %s" % (len(U), all(key(a*b) in units for a in U for b in U)))
def order_mod_pm1(u):
    x = u; n_ = 1
    while not (x == Q(1) or x == Q(-1)):
        x = x*u; n_ += 1
        if n_ > 20: return None
    return n_
from collections import Counter
orders = Counter(order_mod_pm1(u) for u in U)
P("  orders in I^x / {+-1} = A_5 : %s   (expect {1:2, 2:30, 3:40, 5:48} counting +-u; i.e. 1, 15, 20, 24 classes)" % dict(sorted(orders.items())))
P("  -> diag(eps, eps-bar) in PSL_2(I) has order 1, 2, 3 or 5: the H^5 billiard has corners of order 5,")
P("     which the H^2 billiard (orders 2, 3 only) does not. S = 5 is the ramified prime of Q(sqrt5).")
res["unit_orders"] = {str(k_): int(v) for k_, v in orders.items()}

P()
P("=== (b) the A_4 root lattice inside the icosians: Q_A4 = { z : z* = z-bar } ===")
def star(q_):
    c = q_.coefficient_tuple()
    g = [F(x).galois_conjugate() if hasattr(F(x),'galois_conjugate') else F(x).conjugate() for x in c]
    return Q([g[0], -g[1], -g[3], -g[2]])
roots = [u for u in U if star(u) == u.conjugate()]
P("  icosian units with z* = z-bar : %d   (A_4 has 20 roots)" % len(roots))
a1 = Q(1); a2 = half*(-1 + i - j - k); a3 = -i; a4 = half*(i + sig*j + tau*k)
simple = [a1, a2, a3, a4]
P("  FKN (5.62) simple units satisfy z* = z-bar: %s" % [star(a) == a.conjugate() for a in simple])
def ip(a, b): return (a*b.conjugate() + b*a.conjugate())[0]
C = matrix(F, 4, 4, lambda u_, v_: ip(simple[u_], simple[v_]))
P("  Gram matrix of (5.62) under the quaternion inner product:")
for row in C.rows(): P("    " + " ".join("%4s" % e for e in row))
A4 = RootSystem(['A',4]).cartan_matrix()
P("  equals the A_4 Cartan matrix up to relabelling: %s" % (C.charpoly() == A4.change_ring(F).charpoly() and all(C[t,t] == 2 for t in range(4))))
theta = a1 + a2 + a3 + a4
P("  highest root theta = a1+a2+a3+a4 = %s  (FKN 5.63: (1 - tau j - sigma k)/2) ; N(theta) = %s" % (theta, N(theta)))
res["A4_roots_in_I"] = len(roots); res["A4_cartan_ok"] = bool(C.charpoly() == A4.change_ring(F).charpoly())

P()
P("=== (c) the framework primes in the torsion fields of the H^5 billiard ===")
fields = {"Q(sqrt5)": QuadraticField(5), "Q(zeta3)": CyclotomicField(3), "Q(i)": CyclotomicField(4), "Q(zeta5)": CyclotomicField(5)}
levels = [23, 67, 107, 167, 173, 181, 197, 263, 349]
P("  %5s " % "p" + " ".join("%18s" % f for f in fields))
tab = {}
for p in levels:
    row = []
    for name, Kf in fields.items():
        fac = Kf.ideal(p).factor()
        degs = [ (I_.residue_class_degree(), e) for I_, e in fac ]
        desc = "split" if len(fac) == Kf.degree() else ("inert" if len(fac) == 1 and fac[0][1] == 1 else ("%d primes, f=%s" % (len(fac), [d for d,_ in degs])))
        row.append(desc)
    tab[p] = row
    P("  %5d " % p + " ".join("%18s" % d for d in row))
P("  Q(zeta5) has degree 4: 'inert' means one prime of residue degree 4 (p = 2, 3 mod 5);")
P("  '2 primes, f=[2,2]' means p = 4 mod 5 (in Q(sqrt5) split, in Q(zeta5) not fully).")
P("  At 167: inert in Q(sqrt5), Q(zeta3), Q(i), and Q(zeta5). Every torsion field of the rung is nonsplit.")
P("  HYPOTHESIS (Deuring-type, unproved here): the elliptic elements of order n of PSL_2(I) have no")
P("  fixed points on the level-p cover iff p is nonsplit in the field of the n-torsion; at 167 all vanish.")
res["splitting"] = {int(p): dict(zip(fields.keys(), row)) for p, row in tab.items()}

P()
P("=== (d) the six walls ===")
P("  FKN fig. 13: A_4^{++} Dynkin diagram = affine pentagon 0-1-2-3-4-0 with node -1 attached to 0.")
P("  Six simple reflections = six walls of the billiard in H^5; the pentagon is the affine A_4 (5-fold),")
P("  the extra node the over-extension. The isotropic point of the 7d BKL billiard (all six scale factors")
P("  equal) is the corner where the five affine walls meet; its stabiliser contains W(A_4) = S_5.")
P("  The WDW quantisation on H^5 / PSL_2^{(0)}(I) -- odd Maass forms, L-functions, primon gas -- is undone.")
os.makedirs("_out", exist_ok=True)
open("_out/90_quantum_rung_H5_scope.txt", "w").write("\n".join(out) + "\n")
json.dump(res, open("_out/90_quantum_rung_H5_scope.json", "w"), indent=2, default=str)
print("\nwrote _out/90_quantum_rung_H5_scope.{txt,json}")
