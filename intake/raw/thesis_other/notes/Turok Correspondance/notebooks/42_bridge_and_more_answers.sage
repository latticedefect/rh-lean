# 42_bridge_and_more_answers.sage  (2026-09-04)
# (A) The Hartnoll -> us -> Turok bridge (Ch13 sec 13.1.24): Blacker-Hartnoll's 2x2 phase matrix M_wk (their eq. 36)
#     has eigenvalues {2 cos Theta, 2i sin Theta}; solve 2 cos Theta = the golden pair.  The angles are the
#     pentagonal ones, and the golden pair is the sector Turok's CPT mirror acts on.  Also their integer-Delta
#     degeneracy against the framework's modular weights.
# (B) Their Q-2018-2 / Q-08930-3, how the flat radiation background arises: the FCC tight frame sum n^ (x) n^ = sigma_1 I
#     and the integer cancellation d*sigma_1/Z_A = 1 that makes the metric Minkowski (Ch11 sec 11.6.3).
# (C) Their Q-12210-5 / Q-00096-1, on-shell IR finiteness and positivity beyond tree level: our self-energy is the
#     resolvent, a finite sum over 15 poles; its value and its sector split at the coupling's fixed point, and the
#     decay rate of the cuspidal modes relative to the photon (Ch11 sec 11.6.8f).
# (D) Their Q-01142-3, no thermodynamic reading for lambda < 0: our Lambda fraction is a ratio of non-negative
#     counts, so its sign is not free (Ch12).
# Numbers only.
from sage.all import *
import numpy as np
print("=== (A) the golden pair as eigenvalues of the Blacker-Hartnoll phase matrix ===")
K5 = QuadraticField(5, 'r5'); phi = (1 + K5.gen())/2
for name, val in [("1/phi", 1/phi), ("-phi", -phi)]:
    c = val/2
    th = arccos(float(c))
    print("2 cos(Theta) = %6s = %+.9f  =>  cos Theta = %+.9f, Theta = %.4f deg" % (name, float(val), float(c), float(th*180/pi)))
print("the two angles are 72 = 360/S and 144 = 2*72 degrees exactly:",
      bool(cos(pi*72/180) == (sqrt(5)-1)/4), bool(cos(pi*144/180) == -(sqrt(5)+1)/4))
print("check 2cos72 =", float(2*cos(pi*72/180)), " and 1/phi =", float(1/phi), " ; 2cos144 =", float(2*cos(pi*144/180)), " and -phi =", float(-phi))
print("other eigenvalue 2i sin Theta at 72 deg: |.| =", float(2*sin(pi*72/180)), "; at 144 deg:", float(2*sin(pi*144/180)))
print("144 is also Z_A^2 = N_B6 as a degree label; 72 = 360/S with S = 5 the ramified prime of Q(sqrt5)")
print()
print("--- their integer-Delta degeneracy against the framework's modular weights ---")
for D in [0, 2, 3, 4]:
    z = exp(I*pi*D/2)
    print("Delta = %d : e^{i pi Delta/2} = %-8s ; sin(pi Delta) = %d (spreading denominator)" % (D, str(z.simplify_full()), 0))
print("Delta = 0 is Turok's dimension-zero scalar; Delta = 2 the weight-2 (D=4) sector; Delta = 4 the weight-4 (D=5) target")
print()
print("=== (B) how a flat background arises here: the FCC tight frame ===")
v = []
for a in [1,-1]:
    for b in [1,-1]:
        v += [(a,b,0), (a,0,b), (0,a,b)]
v = sorted(set(v)); print("FCC nearest-neighbour directions:", len(v), "= Z_A")
N = np.zeros((3,3))
for x in v:
    u = np.array(x, dtype=float); u = u/np.linalg.norm(u); N += np.outer(u, u)
print("sum n^ (x) n^ =\n", np.round(N, 12))
print("= sigma_1 * I_3 with sigma_1 =", round(N[0,0], 12), "; off-diagonal max %.1e" % np.max(np.abs(N - np.diag(np.diag(N)))))
print("frame weight d/Z_A = 3/12 =", QQ(3)/12, "; the cancellation d*sigma_1/Z_A =", QQ(3*4)/12, "(exactly 1: the metric is Minkowski)")
print("if sigma_1 were not 4, or Z_A not 12, or d not 3, the metric would not be Minkowski")
print()
print("=== (C) the self-energy is a finite sum over 15 poles ===")
B = BrandtModule(167).hecke_matrix(2); n = B.nrows(); x = polygen(QQ, 'x')
P = B.charpoly(x); Pd = P.derivative()
res = lambda b: b*Pd(b)/P(b) - n
ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
b0 = QQ(137)
print("Tr[B(bI - B)^-1] at b = 137 =", res(b0), "=", float(res(b0)))
print("as a pole sum: sum_i lambda_i/(b - lambda_i) =", float(sum(l/(137 - l) for l in ev)))
print("poles are the 15 eigenvalues, all real, all in [%.4f, %.4f]; no integral, no regulator, no divergence" % (min(ev), max(ev)))
print("sector split at b = 137: photon %.8f ; golden %.8f ; wild %.8f" % (3/(137-3), sum(l/(137-l) for l in ev if abs(abs(l)-1.618) < 0.01 or abs(l-0.618) < 0.01), sum(l/(137-l) for l in ev) - 3/(137-3) - sum(l/(137-l) for l in ev if abs(abs(l)-1.618) < 0.01 or abs(l-0.618) < 0.01)))
print("cuspidal decay per non-backtracking step relative to the photon: (sqrt q/(q+1))^k with sqrt2/3 =", float(sqrt(2.0)/3))
print("Tsirelson 2 sqrt 2 = %.5f = the Ramanujan ceiling; actual max cuspidal = %.5f (strict)" % (2*sqrt(2.0), max(abs(l) for l in ev[1:])))
print()
print("=== (D) the sign of the vacuum fraction is not free here ===")
print("Omega_Lambda = N_+/(H + sigma_1) = 13/(15+4) =", QQ(13)/19, "=", float(QQ(13)/19), "(Planck 0.6889 +- 0.0056)")
print("numerator and denominator are counts of modes, both non-negative; a negative Lambda has no representation as a mode fraction")
print("matter share 6/19 =", float(QQ(6)/19), "; dark:baryon 16/3 =", float(QQ(16)/3), "(Planck 5.36 +- 0.05)")
print("END 42")
