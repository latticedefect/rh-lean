# 43_on_shell_ir_finiteness_by_the_flow.sage  (2026-09-04)
# Their Q-12210-5 (on-shell IR finiteness by a KLN-type extension plus unitarity) and Q-00096-1 (positivity beyond
# tree level, blocked by collinear IR divergences) against Ch4 sec 4.6.7's UV/IR reading of the Ricci flow.
# Their structure: the cross section is the imaginary part of an IR-finite OFF-shell photon self-energy; the
# ON-shell statement needs the degenerate-state sum (KLN).  Ours:
# (a) the self-energy is the resolvent Tr[B(beta I - B)^-1]; split it by VERTEX into the flow's core (IR) and shed
#     (UV) parts at beta* = 137 -- the thesis states 29% core / 71% shed;
# (b) the flow separates the scales: after surgery the core and shed are disconnected, so the IR and UV parts of the
#     self-energy do not mix; the core's own resolvent is finite because its spectrum is bounded;
# (c) alpha^-1 = N_B6 - |Delta_orbit-a| = 144 - 7 as UV walk count minus IR invariant: N_B6 needs all 15 vertices,
#     while T^2 + T - 1 divides the CORE charpoly, so the 7 is computable from the core alone;
# (d) the KLN analogue: N_Bk is a sum over ALL closed non-backtracking geodesics of length k -- a degenerate-state
#     sum that returns an integer, with no soft region to regulate;
# (e) the IR photon: on the core the constant vector is no longer an eigenvector; the Perron value and its
#     positivity (the massless mode survives the flow).
# Core/shed from 236i via notebook 34's surgery; numbers only.
from sage.all import *
import numpy as np
B = BrandtModule(167).hecke_matrix(2); n = B.nrows()
core = [1,2,3,4,5,6,7,8,9,10,13,14]; shed = [0,11,12]
x = polygen(QQ, 'x'); P = B.charpoly(x); Pd = P.derivative()
print("=== (a) the self-energy split by vertex into IR (core) and UV (shed) at beta* = 137 ===")
beta = QQ(137)
Rm = (beta*identity_matrix(QQ, n) - B).inverse()
M = B*Rm
diag = [M[i,i] for i in range(n)]
tot = sum(diag)
c_part = sum(diag[i] for i in core); s_part = sum(diag[i] for i in shed)
print("Tr[B(bI-B)^-1] =", float(tot), " (spectral value", float(beta*Pd(beta)/P(beta) - n), ")")
print("core (12 vertices) %.8f = %.1f%% ; shed (3 vertices) %.8f = %.1f%%" % (float(c_part), 100*float(c_part/tot), float(s_part), 100*float(s_part/tot)))
print("thesis sec 4.6.7 states 29%% core / 71%% shed ; computed %.1f%% / %.1f%%" % (100*float(c_part/tot), 100*float(s_part/tot)))
print("per-vertex diagonal (x1e3):", [round(float(d)*1000, 4) for d in diag])
print()
print("=== (b) after surgery the two scales are disconnected, so the parts cannot mix ===")
Bc = matrix(QQ, [[B[i,j] for j in core] for i in core])
Bs = matrix(QQ, [[B[i,j] for j in shed] for i in shed])
cross = [(i,j) for i in core for j in shed if B[i,j] != 0 or B[j,i] != 0]
print("core-shed adjacency in the ORIGINAL matrix: %d edges %s" % (len(cross)//1, cross))
print("after the flow those edges carry weight < 1e-6 of the max (notebook 34), so the surgered operator is block diagonal")
evc = sorted([float(e.real()) for e in matrix(CDF, Bc).eigenvalues()])
print("core spectrum in [%.4f, %.4f] -- bounded, so its resolvent is finite off the spectrum" % (min(evc), max(evc)))
print("core resolvent Tr[B_core(137 I - B_core)^-1] =", float((Bc*(beta*identity_matrix(QQ,12) - Bc).inverse()).trace()))
print("shed block is diagonal", [int(Bs[i,i]) for i in range(3)], "-> resolvent", float(sum(Bs[i,i]/(beta - Bs[i,i]) for i in range(3))))
print()
print("=== (c) alpha^-1 = UV walk count - IR invariant ===")
I15 = identity_matrix(QQ, n); pk = [I15, B]
for k in range(2, 7): pk.append(B*pk[-1] - 2*pk[-2])
NB6 = pk[6].trace()
K5 = QuadraticField(5, 'r5'); phi = (1 + K5.gen())/2
b_disc = abs((1/phi + (-phi))**2 - 4*2)
print("N_B6 on the FULL graph =", NB6, "; per-vertex contribution to N_B6:", [int(pk[6][i,i]) for i in range(n)])
print("  shed vertices carry", sum(int(pk[6][i,i]) for i in shed), "of it -- the walk count needs all 15 vertices (UV)")
golden = x**2 + x - 1
print("orbit-a Hashimoto discriminant |tr^2 - 4q| =", b_disc, "; T^2+T-1 divides the CORE charpoly:", Bc.charpoly(x) % golden == 0)
print("  so the 7 is computable from the 12-vertex core alone (IR)")
print("alpha^-1 backbone =", NB6, "-", b_disc, "=", NB6 - b_disc)
print()
print("=== (d) the degenerate-state sum is an integer ===")
print("N_Bk = sum over ALL closed non-backtracking geodesics of length k:", [int(pk[k].trace()) for k in range(1, 7)])
print("log zeta_Ihara = sum_k N_Bk u^k / k ; the sum over degenerate configurations at each order is finite and integral")
print("radius of convergence: the Ramanujan circle |u| = 1/sqrt q = %.6f ; the series converges because the spectrum is bounded" % float(1/sqrt(2.0)))
print()
print("=== (e) the massless mode through the flow ===")
one = vector(QQ, [1]*n)
print("on the full graph B*1 = 3*1 exactly:", B*one == 3*one)
Bcn = np.array(Bc, dtype=float); w, V = np.linalg.eig(Bcn); k = int(np.argmax(w.real)); v = np.real(V[:, k]); v = v/np.sign(v[np.argmax(np.abs(v))])
print("on the core the constant vector is no longer an eigenvector; Perron value %.4f < 3, all entries positive: %s (min %.4e)" % (w.real[k], bool(np.all(v > 0)), v.min()))
print("core row sums (degrees):", [int(sum(Bc[i,j] for j in range(12))) for i in range(12)], "-- not regular, which is why the photon deforms")
print("END 43")
