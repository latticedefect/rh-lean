# 46_tilt_higher_orders_attempt.sage  (2026-09-04)
# AN ATTEMPT, registered before the run: does the spectral tilt carry the same three-term structure as the coupling?
#
# The coupling's structure (Ch6; notebook 26):   alpha^-1 = 137 + Tr[B(beta I - B)^-1] + delta,  self-consistently,
# with 137 = N_B6 - b an integer backbone, the resolvent the loop term, delta the base-240 vacuum digits.
# The tilt's backbone (Ch12 sec 12.5.1):         1 - n_s = 1/(sigma_1 b) = 1/28,  i.e. (1 - n_s)^-1 = 28 = sigma_1 b.
#
# THE TRANSCRIPTION TESTED HERE (an assumption, not a derivation): if the tilt has the coupling's structure then
#     (1 - n_s)^-1 = 28 + Tr[B(beta I - B)^-1] + delta_ns,   beta = (1 - n_s)^-1.
# Registered in advance: the backbone alone gives n_s = 27/28 = 0.964286.  Planck 2018 is 0.9649 +- 0.0042, so the
# needed shift from the backbone is +0.00061.  A correction of the WRONG SIGN, or one larger than ~0.004, would say
# the transcription is wrong.  No digit array for n_s exists, so delta_ns is NOT computed -- it is reported as what
# would remain.
# Numbers only.
from sage.all import *
R = RealField(120)
B = BrandtModule(167).hecke_matrix(2); n = B.nrows()
x = polygen(QQ, 'x'); P = B.charpoly(x); Pd = P.derivative()
res = lambda b: b*Pd(b)/P(b) - n
ev = sorted([float(e.real()) for e in matrix(CDF, B).eigenvalues()], reverse=True)
print("backbone: sigma_1 * b =", 4*7, "; 1 - n_s = 1/28 =", float(QQ(1)/28), "; n_s = 27/28 =", float(QQ(27)/28))
print("Planck 2018 n_s = 0.9649 +- 0.0042 ; shift needed from the backbone: %+.5f" % (0.9649 - float(QQ(27)/28)))
print()
print("--- the same resolvent functional, evaluated at the tilt's own backbone ---")
r28 = res(QQ(28))
print("Tr[B(28 I - B)^-1] =", r28, "=", float(r28))
print("as a pole sum:", float(sum(l/(28 - l) for l in ev)))
print("sector split: photon %.6f ; golden %.6f ; wild %.6f" % (3/25, sum(l/(28-l) for l in ev if abs(l - 0.618034) < 1e-4 or abs(l + 1.618034) < 1e-4), sum(l/(28-l) for l in ev) - 3/25 - sum(l/(28-l) for l in ev if abs(l - 0.618034) < 1e-4 or abs(l + 1.618034) < 1e-4)))
print()
print("--- the self-consistent iteration beta -> 28 + res(beta), delta = 0 ---")
beta = R(28)
for i in range(40):
    beta = R(28) + R(res(QQ(beta.exact_rational())))
    if i < 4 or i == 39: print("  iterate %2d : %s" % (i, beta.str(digits=12)))
ns_corr = 1 - 1/beta
print("fixed point (1-n_s)^-1 =", beta.str(digits=12), " ->  1 - n_s =", R(1/beta).str(digits=10), " ->  n_s =", ns_corr.str(digits=10))
print()
print("=== the result, against the registered criteria ===")
bb = R(QQ(27)/28); pl = R("0.9649"); sig = R("0.0042")
print("%-28s %14s %12s" % ("", "n_s", "(n_s - Planck)/sigma"))
for name, v in [("backbone only 27/28", bb), ("backbone + resolvent", ns_corr), ("Planck 2018 central", pl)]:
    print("%-28s %14s %12s" % (name, v.str(digits=8), ((v - pl)/sig).str(digits=3)))
print()
print("sign of the correction: %+.6f (needed %+.6f) -> right sign: %s" % (float(ns_corr - bb), 0.9649 - float(bb), bool(ns_corr > bb)))
print("fraction of the gap closed: %.1f%%" % (100*float((ns_corr - bb)/(pl - bb))))
print("size test: correction %.6f is %s than the Planck 1-sigma %.4f" % (float(ns_corr - bb), "smaller" if float(ns_corr-bb) < float(sig) else "LARGER", float(sig)))
print()
print("what would remain for a digit term, if the transcription is right:")
print("  needed (1-n_s)^-1 at Planck central =", R(1/(1 - pl)).str(digits=10), "; after backbone+resolvent =", beta.str(digits=10))
print("  residual delta_ns =", R(1/(1 - pl) - beta).str(digits=6), " (NOT derived -- no digit array for n_s exists)")
print("  for comparison the coupling's digit term is", R(sum(QQ(c)/QQ(240)**(k+1) for k, c in enumerate([1,-2,16,-8,-97,113,35,-26]))).str(digits=6))
print()
print("their value for comparison: n_s - 1 = -7 alpha_3/pi at alpha_3(M_P) = 0.0189 gives n_s =", R(1 - 7*0.0189/pi.n()).str(digits=8))
print("END 46")
