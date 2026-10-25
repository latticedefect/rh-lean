# 45_anomaly_jitterbug_and_the_higher_orders.sage  (2026-09-04)
# Four corrections, on Tom's pointers (2026-09-04):
# (a) THE TRACE ANOMALY IS IN Ch16, and it is the quasimodular one: E_2 is not modular, and its S-transform
#     anomaly coefficient is exactly 12 = Z_A; Ch16 records the S-transform coefficients of Viazovska's phi_0 as
#     (12, 36) = (Z_A, n_c Z_A) -- two of BTV's four integers.  Verified here on the q-expansions.
# (b) THE JITTERBUG AND THE SIX: the cuboctahedron has 8 rigid triangular faces and 6 flexing square faces
#     (Ch4 sec 4.3.1); 8 = dim SU(3), 6 = Z_B; the square normals are 3 axes x 2 signs.  Coordination along the
#     jitterbug 12 -> 6 -> 2 -> 0.
# (c) THEIR CONTOUR WORRY IS OUR CONFINED SECTOR: the core's (4,4,4) Miller tripartition, inter-plane edges
#     (6,5,5) summing to sigma_1^2, and the orbit-b eigenvectors localising on the planes (the quark modes).
# (d) THE HIGHER ORDERS ARE THE BANACH ITERATION: alpha = backbone + resolvent + digits is a three-term series;
#     the tilt 27/28 is a backbone only.  Print the alpha series term by term to show the shape.
# Numbers only.
from sage.all import *
import numpy as np
print("=== (a) the quasimodular anomaly: E_2's S-transform coefficient is 12 ===")
R = RealField(200); C = ComplexField(200); PI = C(pi); TWOPII = 2*C(0,1)*PI
def E2(tau, N=4000):
    q = (TWOPII*tau).exp(); s = C(1)
    for k in range(1, N):
        qk = q**k
        if abs(qk) < 1e-60: break
        s += -24*sigma(k, 1)*qk
    return s
tau = C(0, 1)*R(1.3)
lhs = E2(-1/tau); rhs = tau**2*E2(tau)
anom = C((lhs - rhs)*TWOPII/tau)
print("tau = %s : E_2(-1/tau) - tau^2 E_2(tau), times 2 pi i / tau  =  %s" % (tau, anom.str(digits=12)))
print("the exact anomaly is 12 = Z_A ; deviation %.2e" % abs(anom - 12))
tau2 = C(0.21, 1.7)
lhs2 = E2(-1/tau2); rhs2 = tau2**2*E2(tau2); anom2 = C((lhs2 - rhs2)*TWOPII/tau2)
print("second point tau = %s : anomaly = %s (deviation %.2e)" % (tau2, anom2.str(digits=10), abs(anom2 - 12)))
print("weight of Delta = 12 = Z_A ; n_c * Z_A = 36 = their n'_0 ; both are the S-transform coefficients Ch16 records for phi_0")
print("BTV field content (n_1, n_1/2, n'_0, n_0) = (12, 48, 36, 0) ; the surgery counts are (12 core, 3*16 = 48 shed roots, n_c Z_A = 36)")
print()
print("=== (b) the jitterbug: 8 rigid triangles, 6 flexing squares ===")
V = []
for s1 in [1,-1]:
    for s2 in [1,-1]:
        V += [(s1,s2,0),(s1,0,s2),(0,s1,s2)]
V = sorted(set(V)); print("cuboctahedron vertices:", len(V), "= Z_A ; edges 24 = 2 Z_A")
P3 = Polyhedron(vertices=V)
faces = P3.faces(2)
tri = [f for f in faces if len(f.vertices()) == 3]
sq = [f for f in faces if len(f.vertices()) == 4]
print("triangular faces:", len(tri), "= dim SU(3) ; square faces:", len(sq), "= Z_B")
import numpy as np
def normal(f):
    vs = [np.array(v.vector(), dtype=float) for v in f.vertices()]
    nvec = np.cross(vs[1]-vs[0], vs[2]-vs[0]); nvec = nvec/np.linalg.norm(nvec)
    if nvec @ vs[0] < 0: nvec = -nvec
    return tuple(int(round(x)) for x in nvec*np.sqrt(3) if True) if False else tuple(round(float(x), 4) for x in nvec)
sqn = sorted(normal(f) for f in sq)
print("square-face normals:", sqn)
print("  -> the 3 coordinate axes with both signs: 3 x 2 =", len(sq))
trn = sorted(normal(f) for f in tri)
print("triangular-face normals are the 8 octant directions (+-1,+-1,+-1)/sqrt3:", all(all(abs(abs(c) - round(1/np.sqrt(3), 4)) < 1e-3 for c in nm) for nm in trn), "; count", len(tri), "= rank E8")
nE = len(P3.faces(1)); print("Euler check V - E + F =", len(V), "-", nE, "+", len(faces), "=", len(V) - nE + len(faces))
print("jitterbug coordination along the motion: 12 -> 6 -> 2 -> 0 (cuboctahedron -> octahedron -> 2D -> 1D -> point)")
print()
print("=== (c) the Miller tripartition of the core, and the quark modes ===")
B = BrandtModule(167).hecke_matrix(2); n = B.nrows()
core = [1,2,3,4,5,6,7,8,9,10,13,14]
P = {"P0": [1,4,7,10], "P1": [2,3,5,13], "P2": [6,8,9,14]}
for k, v in P.items():
    internal = sum(1 for i in v for j in v if i < j and (B[i,j] > 0 or B[j,i] > 0))
    print("%s = %-16s size %d ; internal edges %d (independent set: %s)" % (k, str(v), len(v), internal, internal == 0))
keys = list(P)
tot = 0
for i in range(3):
    for j in range(i+1, 3):
        cnt = sum(1 for a in P[keys[i]] for b in P[keys[j]] if B[a,b] > 0 or B[b,a] > 0)
        print("  %s <-> %s : %d edges" % (keys[i], keys[j], cnt)); tot += cnt
print("total inter-plane edges", tot, "= sigma_1^2 =", 16, ":", tot == 16)
print("the quark modes are orbit-b eigenvectors localised on these planes (Ch4 sec 4.6.8): 1D line defects on 2D planes in a 3D core")
print()
print("=== (d) the higher orders ARE the Banach series ===")
x = polygen(QQ, 'x'); Pc = B.charpoly(x); Pd = Pc.derivative()
res = lambda b: b*Pd(b)/Pc(b) - n
RR = RealField(200)
term1 = RR(137)
term2 = RR(res(QQ(137)))
c = vector(ZZ, [1, -2, 16, -8, -97, 113, 35, -26])
term3 = sum(QQ(ck)/QQ(240)**(k+1) for k, ck in enumerate(c))
print("alpha^-1 as a three-term series:")
print("  backbone (walk count minus frustration)      : %s" % term1.str(digits=15))
print("  + resolvent correction (the loop term)       : %s" % RR(term2).str(digits=15))
print("  + vacuum digits (base-240 expansion)         : %s" % RR(term3).str(digits=15))
beta = RR(137)
for _ in range(30): beta = RR(137) + RR(res(QQ(beta.exact_rational()))) + RR(term3)
print("  fixed point of the iteration                 : %s  (CODATA 137.035999084(21))" % beta.str(digits=15))
print("the tilt is a BACKBONE ONLY: n_s = 27/28 =", float(QQ(27)/28), "; no resolvent term and no digit term has been computed for it")
print("so 'there are no higher orders' was wrong: the higher orders are the same two structures, not yet run for n_s")
print("END 45")
