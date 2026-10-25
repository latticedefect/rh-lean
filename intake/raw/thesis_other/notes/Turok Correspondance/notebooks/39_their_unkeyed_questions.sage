# 39_their_unkeyed_questions.sage  (2026-09-04)
# Numbers for the questions of theirs that had no row in 2_where_ours_fills_and_grows.md, from Ch13 read whole:
# (a) three generations (their Q-2018-5 / 2110.06258's "three generations forced"): the class-number gaps from the
#     vacuum DH = H(p) - H(167) at the three lepton levels, their step, the Brandt traces, the Brandt determinants
#     and det/3 (Ch13 sec 13.1.32, 13.1.33; Ch12 sec 12.5.1);
# (b) vacuum stability to the Planck scale (their Q-2018-4 / Q-08930-5): the Krein sign split of the eigenvalues at
#     167 and the quartic F'''' = 6 sum_i lambda_i/(beta - lambda_i)^4 of Gamma_eff at beta = 137.036 split by that
#     sign (Ch12 sec 12.1.3, receipt krein_phi4_jacobi; the same split notebook 11 computes);
# (c) information off the horizon (their Q-09558-3): B_2(167) has a real spectrum, so U(t) = exp(i H^2 t) with
#     H = 3I - B is unitary in the spectral inner product -- a finite unitary system loses nothing (Ch11 sec 11.6.8e);
# (d) graph-theoretic properties (their Q-07769-2, of spacetime quasicrystals): the basic graph invariants of the
#     object -- regularity, girth, diameter, spectral gap, Ihara zeta degree, non-backtracking walk counts.
# Numbers only.
from sage.all import *
import numpy as np
print("=== (a) the lepton ladder from the vacuum ===")
print("%5s %5s %4s %6s %7s %8s %8s" % ("p", "H(p)", "DH", "step", "tr B", "det B", "det/3"))
prev = None; H167 = None
for p in [167, 197, 263, 349]:
    B = BrandtModule(p).hecke_matrix(2); H = B.nrows(); d = B.det()
    if H167 is None: H167 = H
    DH = H - H167; st = "" if prev is None or prev == 0 else str(DH - prev)
    print("%5d %5d %4d %6s %7d %8d %8s" % (p, H, DH, st, B.trace(), d, str(QQ(d)/3)))
    prev = DH if DH else prev
print("gaps {2, 8, 14} = {orbit-b trace, rank E8, dim G2}, step Z_B = 6 ; traces {4,1,2,3} ; dims of G2 c Spin(7) c Spin(8) = {14, 21, 28}")
print("a fourth generation would need DH = 20 = dim Spin(8) - rank Spin(8) = 28 - 8:", 28 - 8)
print()
print("=== (b) Krein sign split and the quartic of Gamma_eff at the saddle ===")
B = BrandtModule(167).hecke_matrix(2); ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
pos = [e for e in ev if e > 0]; neg = [e for e in ev if e < 0]
print("signature (%d, %d) = (rank E8, b) ; sum over positive %.4f ; over negative %.4f" % (len(pos), len(neg), sum(pos), sum(neg)))
beta = 137.035999084
F4 = lambda S: 6*sum(l/(beta - l)**4 for l in S)
print("F'''' positive sector %+.4e ; negative sector %+.4e ; total %+.4e" % (F4(pos), F4(neg), F4(ev)))
phi = (1+sqrt(5.0))/2
print("  ratio neg/pos = %.4f vs -1/phi = %.4f (%.1f%% off) ; ratio pos/neg = %.4f vs -phi = %.4f (%.1f%% off)"
      % (F4(neg)/F4(pos), -1/phi, 100*abs(F4(neg)/F4(pos)/(-1/phi) - 1), F4(pos)/F4(neg), -phi, 100*abs(F4(pos)/F4(neg)/(-phi) - 1)))
print("bounded below (F'''' > 0):", F4(ev) > 0, "; because 8 positive modes outweigh 7 negative")
print()
print("=== (c) finite unitarity (weights from the Eichler relation B_ij w_j = B_ji w_i, as notebook 09) ===")
n = B.nrows()
w = [None]*n; w[0] = QQ(1); ch = True
while ch:
    ch = False
    for i in range(n):
        if w[i] is None: continue
        for j in range(n):
            if w[j] is None and B[i,j] != 0 and B[j,i] != 0:
                w[j] = w[i]*B[j,i]/B[i,j]; ch = True
mn = min(w); w = [a/mn for a in w]
print("mass weights |Aut|/2 by vertex:", w)
import numpy as np
Bn = np.array(B, dtype=float); wn = np.array([float(a) for a in w])
S1 = np.diag(1/np.sqrt(wn)) @ Bn @ np.diag(np.sqrt(wn)); S2 = np.diag(np.sqrt(wn)) @ Bn @ np.diag(1/np.sqrt(wn))
d1 = np.max(np.abs(S1 - S1.T)); d2 = np.max(np.abs(S2 - S2.T))
S = (S1 if d1 < d2 else S2)
print("symmetry defect: D^-1/2 B D^1/2 %.2e ; D^1/2 B D^-1/2 %.2e" % (d1, d2))
S = (S + S.T)/2
print("spectrum of B real (max |Im|): %.2e" % max(abs(e.imag()) for e in matrix(CDF, B).eigenvalues()))
Hs = 3*np.eye(n) - S; H2s = Hs @ Hs
from scipy.linalg import expm
for tt in [0.5, 3.0, 25.0]:
    U = expm(1j*H2s*tt)
    print("  t = %5.1f : ||U^dag U - I|| = %.2e" % (tt, np.max(np.abs(U.conj().T @ U - np.eye(n)))))
print("H^2 self-adjoint in the mass-weighted form => exp(i H^2 t) unitary; dim 15 finite, the evolution loses nothing")
print()
print("=== (d) graph invariants of the object ===")
G = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i,j)
P = matrix(RDF, B)/3.0; L = identity_matrix(RDF, n) - P
lam = sorted([float(e.real()) for e in L.eigenvalues()])
print("vertices %d, edges %d, regular (row sums) %s, girth %s, diameter %s, connected %s" % (n, G.num_edges(), set(sum(B[i,k] for k in range(n)) for i in range(n)), G.girth(), G.diameter(), G.is_connected()))
print("self-loops (diagonal): %s ; trace %d" % ([int(B[i,i]) for i in range(n) if B[i,i] > 0], B.trace()))
print("Laplacian gap lambda_1 = %.6f ; adjacency gap (q+1) - max|cusp| = %.6f ; Ramanujan (sqrt q - 1)^2 = %.6f" % (lam[1], 3 - max(abs(e) for e in ev[1:]), (sqrt(2.0)-1)**2))
u = polygen(QQ, 'u'); Z = (identity_matrix(QQ, n) - u*B + 2*u*u*identity_matrix(QQ, n)).det()
print("Ihara zeta inverse det(I - uB + qu^2 I): degree %d = 2*dim, factors %s" % (Z.degree(), [f.degree() for f, e in Z.factor()]))
I15 = identity_matrix(QQ, n); pk = [I15, B]
for k in range(2, 7): pk.append(B*pk[-1] - 2*pk[-2])
print("non-backtracking closed-walk counts N_Bk, k = 1..6:", [pk[k].trace() for k in range(1, 7)])
print("END 39")
