# 24_the_cell_extremality_profile_orbits.sage  (2026-09-03)
# Re-verifies write-up §1 (thesis receipts 04_substrate/sage/01_extremality_golden.sage, 06_kerr_schild_profile.sage;
# chapter 04 §4.1.2, §4.1.6, §4.1.8): equal-spin Myers-Perry extremality ratio r_+/a = 1/sqrt(d-3) for
# d in {5, 8, 16, 24, 32} and the golden identity phi + 1/phi = sqrt5; the extremal Kerr-Schild profile
# phi(r, theta) = 2r/(r^2 + cos^2 theta) at r/M in {1, 2, 4, 9}, equatorial and polar; the polar value 8/17 at
# r = 4M and the spin correction 1 + 1/r^2; the Hawking temperature T_H = eps/(4 pi M (1+eps)^2) at eps = 0;
# extremal-Kerr equatorial ISCO radii (prograde M, retrograde 9M) and the retrograde ISCO orbital frequency
# Omega M = 1/(r^{3/2} - 1) at r = 9M.  Numbers only.
from sage.all import *
K = QuadraticField(5, 'r5'); r5 = K.gen(); phi = (1 + r5)/2
print("phi + 1/phi =", phi + 1/phi, "; 1/sqrt(d-3) golden iff d - 3 = 5 iff d = 8")
print("d | d-3 | (r_+/a)^2 = 1/(d-3)")
for d in [5, 8, 16, 24, 32]:
    print("%2d | %2d | 1/%d" % (d, d-3, d-3))
print()
def prof(r, th): return SR(2*r)/(SR(r)**2 + cos(SR(th))**2)
print("r/M | equatorial phi | polar phi | polar/equatorial correction 1 + 1/r^2 check")
for r in [1, 2, 4, 9]:
    e = prof(QQ(r), pi/2).simplify_full(); p = prof(QQ(r), 0).simplify_full()
    print("%d | %s | %s | %s" % (r, e, p, (e/p).simplify_full()))
print("polar phi at r = 4M:", prof(QQ(4), 0).simplify_full(), " (8/17 ; 17 = H(197), 8 = rank E8) ; frame-dragging Im[2M/(r + iM cos theta)] at (4, 0):", (SR(2)/(4 + I)).imag_part().simplify_full())
print()
var('eps'); TH = eps/(4*pi*(1 + eps)**2)
print("T_H(eps) = eps/(4 pi M (1+eps)^2): T_H(0) =", TH.subs(eps=0), " ; series at eps=0:", TH.series(eps, 2))
# extremal Kerr (a = M) equatorial ISCO: prograde r = M, retrograde r = 9M (Bardeen-Press-Teukolsky 1972)
def isco(a, sign):
    Z1 = 1 + (1 - a**2)**(QQ(1)/3)*((1 + a)**(QQ(1)/3) + (1 - a)**(QQ(1)/3))
    Z2 = sqrt(3*a**2 + Z1**2)
    return 3 + Z2 - sign*sqrt((3 - Z1)*(3 + Z1 + 2*Z2))
print("ISCO at a = 1 (extremal): prograde r =", isco(QQ(1), +1), " retrograde r =", isco(QQ(1), -1))
r = 9
print("retrograde ISCO orbital frequency at a = M, r = 9M: Omega M = 1/(r^{3/2} - a) =", 1/(QQ(r)**(QQ(3)/2) - 1), " (= 1/26 = 1/(2 N_+))")
