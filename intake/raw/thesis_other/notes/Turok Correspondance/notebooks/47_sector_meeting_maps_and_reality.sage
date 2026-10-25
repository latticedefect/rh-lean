# 47 — the three sector meeting maps and the reality condition on the angle (2026-09-04).
# Sets the Hashimoto spectral angle equal to the magic angle sector by sector: q' + 1 = 4q/t^2.
# Reports the golden / wild / photon maps, and the condition |t| <= 2 sqrt q for a real angle.

from sage.all import *
R = RealField(150); D = lambda x: R(x)*180/R(pi)
B = BrandtModule(167).hecke_matrix(2)
x = polygen(QQ,'x'); P = B.charpoly(x)
Qb = [f for f,e in P.factor() if f.degree()==12][0]
print("sector traces on B_2(167): Eisenstein %d ; orbit-a %s ; orbit-b %s"
      % (3, (x**2+x-1).coefficients(sparse=False)[1]*-1, -Qb.coefficients(sparse=False)[11]))
print("  (orbit-a trace = -1 ; orbit-b trace = sigma_1^(b) = 2 ; photon = q+1 = 3 at q=2)")
print()
print("=== the meeting map  q' + 1 = 4q/t^2,  i.e.  q' = (4q - t^2)/t^2 ===")
# NOTE: the photon trace is NOT a fixed number -- it is the Eisenstein eigenvalue q+1, which tracks q.
# Holding it at 3 while varying q would misreport the photon row. t=None below means "use q+1".
for t, name in [(-1,"golden (orbit-a)"), (2,"wild (orbit-b)"), (None,"photon (Eisenstein, t = q+1)")]:
    print("t = %s  %s" % (("%+d" % t) if t is not None else "q+1", name))
    for q in [2,3,5,7]:
        tq = t if t is not None else q+1
        qp = QQ(4*q - tq**2)/tq**2
        arg = R(1)/sqrt(R(qp+1)) if qp+1 > 0 else None
        real = (tq**2 <= 4*q)
        s = "t = %-3d  q' = %-8s" % (tq, str(qp))
        if real:
            th = D(arccos(R(1)/sqrt(R(qp+1))))
            s += " -> magic angle %s deg (REAL)" % th.str(digits=8)
        else:
            v = R(1)/sqrt(R(qp+1)) if qp+1>0 else R(0)
            s += " -> 1/sqrt(q'+1) = %s > 1  => angle IMAGINARY" % v.str(digits=8)
        print("   q = %d : %s" % (q, s))
    print()
print("=== the reality condition ===")
print("angle real  <=>  1/sqrt(q'+1) <= 1  <=>  q'+1 = 4q/t^2 >= 1  <=>  t^2 <= 4q  <=>  |t| <= 2 sqrt q")
print("that is the RAMANUJAN BOUND on the sector trace.")
print()
for q in [2,3,5,7]:
    print("q = %d: 2 sqrt q = %s ; |t| golden 1 (real), wild 2 (real), photon %d (%s)"
          % (q, R(2*sqrt(R(q))).str(digits=7), q+1, "real" if (q+1)**2 <= 4*q else "IMAGINARY"))
print()
print("photon: (q+1)^2 <= 4q  <=>  (q-1)^2 <= 0  <=>  q = 1 only.")
print("  so the photon's angle is imaginary at EVERY q > 1, and becomes real exactly at q = 1 --")
print("  the same q = 1 where the mass gap (tan theta - 1)^2 vanishes.")
print()
print("=== Tom's landing points, checked ===")
print("golden t=-1: q=2 -> %s (b, gravity freq) ; q=3 -> %s (beta_0, matter prime) ; q=7 -> %s (n_c^3 = |det B| = %d)"
      % (QQ(4*2-1), QQ(4*3-1), QQ(4*7-1), abs(B.det())))
print("wild  t=+2: q=2 -> %s (archimedean) ; q=3 -> %s (EM) ; q=7 -> %s" % (QQ(4*2-4)/4, QQ(4*3-4)/4, QQ(4*7-4)/4))
print("photon t=3 : q=2 -> %s  (negative)" % (QQ(4*2-9)/9))
