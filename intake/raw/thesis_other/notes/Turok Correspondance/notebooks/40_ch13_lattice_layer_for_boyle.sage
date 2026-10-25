# 40_ch13_lattice_layer_for_boyle.sage  (2026-09-04)
# The lattice/E8 layer of Ch13 that sits on Boyle's objects, recomputed.  Sources (Ch13 read whole 2026-09-04):
#   13.1.4  the zeta-FCC ladder: zeta(-n)^-1 at odd n and the irregularity primes 691, 3617
#   13.1.10 the Elser-Sloane / Coxeter-plane projection of the 240 E8 roots: five shells, central 144;
#           the equal-sector principle (parallel and perpendicular Coxeter exponent sums both 60 = 2h)
#   13.1.34 the 240 bridge: N_B6 / |Phi(E8)| = 3/5 = n_c/S, unique to k = 6; the GUT hypercharge normalisation
#   13.2.1-3 the exceptional ladder E8 = F4 x G2: 248 = (52,1)+(1,14)+(26,7); |det B| = 27 = dim J3(O);
#           N_B6 - beta_0 = 133 = dim E7; Q_b'(1) = 54 = 2 dim J3(O)
#   13.1.6  the Chebyshev doubling tower: T_4 = T_2^2 - 2I, the Eisenstein orbit 3 -> 7 -> 47 -> 2207 = L_2,4,8,16
#   13.1.20 the extremality identity Sigma = S/(d-2) = 1/2 at every even d
# Numbers only.
from sage.all import *
print("=== (a) the zeta-FCC ladder: zeta(-n)^-1 at odd n (Euler-Bernoulli, exact) ===")
print("%3s %14s %10s" % ("n", "zeta(-n)^-1", "integer?"))
for n in [1, 3, 5, 7, 9, 11, 13, 15]:
    z = zeta(-n); zi = 1/z
    print("%3d %14s %10s" % (n, zi, zi in ZZ))
print("readings: -12 = -Z_A ; 120 = |2I| = 5! ; -252 = -Z_A n_c b ; 240 = |Phi(E8)| ; -132 = -Z_A beta_0 ; -12 again at n = 13")
print("break at n = 11: zeta(-11)^-1 =", 1/zeta(-11), "-> numerator prime", factor(ZZ((1/zeta(-11)).denominator())))
print("break at n = 15: zeta(-15)^-1 =", 1/zeta(-15), "-> denominator", factor(ZZ((1/zeta(-15)).denominator())))
print("the same 691 in the Leech theta ratio 65520/691 and the same 3617 in the BW32 ratio 16320/3617:",
      factor(65520), "/", 691, " ; ", factor(16320), "/", 3617)
print()
print("=== (b) the Coxeter-plane projection of the 240 E8 roots (orthogonal basis: Bourbaki simple roots in R^8) ===")
import numpy as np
def e(i):
    v = np.zeros(8); v[i] = 1.0; return v
a = [0.5*(e(0) - e(1) - e(2) - e(3) - e(4) - e(5) - e(6) + e(7)),
     e(0) + e(1), e(1) - e(0), e(2) - e(1), e(3) - e(2), e(4) - e(3), e(5) - e(4), e(6) - e(5)]
print("simple-root norms (all 2):", [round(float(v @ v), 6) for v in a])
Cm = np.eye(8)
for v in a:
    S = np.eye(8) - np.outer(v, v)          # reflection, norm-2 root
    Cm = Cm @ S
print("Coxeter element orthogonal to %.1e ; order-30 check ||C^30 - I|| = %.1e" % (np.max(np.abs(Cm.T @ Cm - np.eye(8))), np.max(np.abs(np.linalg.matrix_power(Cm, 30) - np.eye(8)))))
w, Vv = np.linalg.eig(Cm)
m_of = sorted(int(round((np.angle(z) % (2*np.pi))/(2*np.pi)*30)) for z in w)
print("eigenvalues as zeta_30^m, m =", m_of, "(the E8 exponents and their complements)")
par = {1, 11, 19, 29}
sel = [i for i in range(8) if int(round((np.angle(w[i]) % (2*np.pi))/(2*np.pi)*30)) in par]
Pl = np.zeros((8, 8), dtype=complex)
for i in sel:
    v = Vv[:, i]; v = v/np.linalg.norm(v); Pl += np.outer(v, v.conj())
Pl = np.real(Pl)
print("parallel projector: %d eigenvectors, rank %d, idempotent to %.1e, symmetric to %.1e" %
      (len(sel), np.linalg.matrix_rank(Pl, tol=1e-8), np.max(np.abs(Pl @ Pl - Pl)), np.max(np.abs(Pl - Pl.T))))
roots = []
for i in range(8):
    for j in range(i+1, 8):
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                r = np.zeros(8); r[i] = s1; r[j] = s2; roots.append(r)
for bits in range(256):
    r = np.array([(-0.5 if (bits >> k) & 1 else 0.5) for k in range(8)])
    if bin(bits).count('1') % 2 == 0: roots.append(r)
Rt = np.array(roots)
print("E8 roots:", Rt.shape[0], "; all norm 2:", np.allclose(np.einsum('ij,ij->i', Rt, Rt), 2.0))
proj = Rt @ Pl
nrm = np.round(np.einsum('ij,ij->i', proj, proj), 6)
from collections import Counter
cnt = Counter(np.round(nrm, 5))
print("shells by projected norm^2 (norm^2 : multiplicity):")
for v, c in sorted(cnt.items()): print("   %.5f : %d" % (v, c))
print("multiplicities in radial order:", [c for v, c in sorted(cnt.items())])
print("expected from Ch13 sec 13.1.10: {24, 24, 144, 24, 24}, central shell 144 = Z_A^2 = N_B6")
phi = (1 + np.sqrt(5))/2
print("shell radii^2 as multiples of the smallest:", [round(v/min(cnt), 6) for v in sorted(cnt)], " ; phi^2 =", round(phi**2, 6), ", phi^4 =", round(phi**4, 6))
print("equal-sector principle: parallel exponent sum", sum([1,11,19,29]), "= perpendicular", sum([7,13,17,23]), "= 2h =", 60)
print()
print("=== (c) the 240 bridge and the walk-count dictionary ===")
B = BrandtModule(167).hecke_matrix(2); n = B.nrows(); I = identity_matrix(QQ, n); pk = [I, B]
for k in range(2, 8): pk.append(B*pk[-1] - 2*pk[-2])
NB = [pk[k].trace() for k in range(1, 8)]
print("N_Bk (k=1..7):", NB)
print("%3s %6s %10s" % ("k", "N_Bk", "N_Bk/240"))
for k in range(1, 8): print("%3d %6d %10s" % (k, NB[k-1], QQ(NB[k-1])/240))
print("N_B6/240 =", QQ(144)/240, "= n_c/S =", QQ(3)/5, "; unique to k = 6 among these:", [k for k in range(1,8) if QQ(NB[k-1])/240 == QQ(3)/5])
print("alpha^-1 backbone = 240*(n_c/S) - b =", 240*QQ(3)/5 - 7, "; SU(5) hypercharge normalisation 5/3, sin^2 theta_W^GUT = (3/5)/(1+3/5) =", (QQ(3)/5)/(1 + QQ(3)/5))
print("alpha_s = 1/sqrt(Z_A Z_B) = 1/sqrt72 =", float(1/sqrt(72.0)), "(PDG alpha_s(M_Z) = 0.1180(9))")
print()
print("=== (d) the exceptional ladder E8 = F4 x G2 anchored on the operator ===")
print("248 = (52,1) + (1,14) + (26,7):", 52 + 14 + 26*7, "= dim E8 ;  52 = dim F4, 14 = dim G2, 26*7 =", 26*7)
print("|det B_2(167)| =", abs(B.det()), "= n_c^3 = dim J3(O) =", 27)
x = polygen(QQ, 'x'); Qb = [f for f, e in B.charpoly(x).factor() if f.degree() == 12][0]
print("Q_b'(1) =", Qb.derivative()(1), "= 2 dim J3(O) =", 54, "; m_p/m_e backbone = sigma_3 * Q_b'(1) =", (B*B*B).trace(), "*", Qb.derivative()(1), "=", (B*B*B).trace()*Qb.derivative()(1))
print("N_B6 - beta_0 =", 144 - 11, "= dim E7 ;  |Phi(E8)| + rank E8 =", 240 + 8, "= dim E8")
print("Freudenthal 27 -> 56 -> 133 -> 248 with 56 = rank(E8)*b =", 8*7, "; magic-square right column dims:", [14, 52, 78, 133, 248])
print()
print("=== (e) the Chebyshev doubling tower T_4 = T_2^2 - 2I ===")
T4 = BrandtModule(167).hecke_matrix(4)
print("T_4 == T_2^2 - 2I:", T4 == B*B - 2*identity_matrix(ZZ, n))
orb = [3]
for _ in range(3): orb.append(orb[-1]**2 - 2)
L = [2, 1]
for k in range(2, 17): L.append(L[-1] + L[-2])
print("Eisenstein orbit under lambda -> lambda^2 - 2:", orb, " ; Lucas at powers of two L_2,4,8,16:", [L[2], L[4], L[8], L[16]])
K5 = QuadraticField(5, 'r5'); phi = (1 + K5.gen())/2
a1 = 1/phi; a2 = -phi
print("orbit-a is a 2-cycle:", a1**2 - 2 == a2, "and", a2**2 - 2 == a1)
print("doubling is 2cos(t) -> 2cos(2t); their CPT vacuum is the HALF-angle Bogoliubov rotation (2018 eq. 8) -- inverse map")
print()
print("=== (f) equal-spin Myers-Perry extremality Sigma = S/(d-2) at even d ===")
for d in [8, 16, 24, 32]:
    S = (d - 2)//2; print("d = %2d : S = %2d : Sigma = %s" % (d, S, QQ(S)/(d-2)))
for d in [5, 7]:
    S = (d - 2)//2; print("d = %2d (odd) : S = %2d : Sigma = %s" % (d, S, QQ(S)/(d-2)))
print("END 40")
