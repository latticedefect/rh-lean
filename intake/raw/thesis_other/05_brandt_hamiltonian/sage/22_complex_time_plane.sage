# =============================================================================
# 22_complex_time_plane.sage
# The Hamiltonian H = 3I - B_2(167) and the effective action
# Gamma_eff(z) = -z + log P(z) + 122 log z, both evaluated at COMPLEX TIME.
#
# Coordinates:
#   u = q^{-s} = e^{-t}   (Ihara variable; s = complex time in flips, t = s log q)
#   z = u^{-1} + q u      (the effective-action / charpoly variable)
#   H = (q+1)I - B_q      (the Hamiltonian; Z_H(t) = Tr exp(-t H))
#
# Computed here:
#   §1  spectrum of B_2(167) and of H
#   §2  Z_H(t) at complex t: the photon term, t=0, t->oo, the imaginary axis
#   §3  the 30 poles of the Ihara zeta in u, and in t
#   §4  the identity det(I - Bu + qu^2 I) = u^H * P(u^{-1} + qu)
#   §5  the map z(s) = 2 sqrt(q) cosh((s - 1/2) log q)
#   §6  the saddle z* = alpha^{-1} in the u / s coordinate
#   §7  pole heights vs Hashimoto phases; the functional equation t -> log q - t
#   §8  the framework's quark complex times (Ch7 §7.7.1h) placed in this plane
#
# DATE: 2026-09-04
# =============================================================================

from sage.all import *
import json, os

OUT = os.path.join(os.path.dirname(os.path.abspath("__file__")), "_out")
RES = {}

RR200 = RealField(200)
CC200 = ComplexField(200)

p = 167
q = 2
Hn = 15                      # H(167) = class number = matrix dimension
ALPHA_INV = RR200("137.035999084")

print("=" * 74)
print(" THE COMPLEX-TIME PLANE OF B_2(167):  HAMILTONIAN AND LAGRANGIAN")
print("=" * 74)

# ---------------------------------------------------------------------------
# §1  Spectrum
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §1  SPECTRUM OF B_2(167) AND OF H = 3I - B")
print("=" * 74)

B = BrandtModule(p).hecke_matrix(q)
B = matrix(ZZ, B)
cp = B.charpoly()
print("charpoly factorization:", cp.factor())

lams = sorted([CC200(r) for r, m in cp.roots(CC200) for _ in range(m)],
              key=lambda x: -x.real())
lams = [l.real() for l in lams]          # spectrum is totally real
print("\n15 Brandt eigenvalues lambda_i (descending):")
for i, l in enumerate(lams):
    print("  %2d  %+.12f" % (i, l))

perron = lams[0]
cusp = lams[1:]
ram = 2 * sqrt(RR200(q))
print("\n  Perron (Eisenstein / photon) = %.15f   (exact %d = q+1)" % (perron, q + 1))
print("  Ramanujan bound 2*sqrt(q)    = %.15f" % ram)
print("  max |cuspidal|               = %.15f" % max(abs(l) for l in cusp))
print("  Deligne margin               = %.15f" % (ram - max(abs(l) for l in cusp)))
print("  mass gap  (q+1) - max|cusp|  = %.15f" % (perron - max(abs(l) for l in cusp)))
print("  Deligne floor (sqrt q - 1)^2 = %.15f" % ((sqrt(RR200(q)) - 1) ** 2))

eigH = [perron - l for l in lams]
print("\nH = 3I - B eigenvalues mu_i (photon first):")
for i, m in enumerate(eigH):
    print("  %2d  %+.12f" % (i, m))
RES["perron"] = float(perron)
RES["max_abs_cuspidal"] = float(max(abs(l) for l in cusp))
RES["ramanujan_bound"] = float(ram)

# ---------------------------------------------------------------------------
# §2  Z_H(t) = Tr exp(-t H) at complex time
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §2  Z_H(t) = Tr exp(-tH) AT COMPLEX TIME")
print("=" * 74)

def ZH(t):
    t = CC200(t)
    return sum(exp(-t * CC200(m)) for m in eigH)

def photon_term(t):
    return exp(-CC200(t) * CC200(eigH[0]))

print("\nphoton term exp(-t*mu_photon) with mu_photon = %.3e  (Euler-Noether: == 1 for all t)"
      % float(eigH[0]))
probes = [CC200(0), CC200(1), CC200(10), CC200(50),
          CC200(0, 1), CC200(0, pi), CC200(1, 1),
          CC200(RR200(log(2)) / 2, 0), CC200(RR200(log(2)) / 2, 1)]
maxdev = RR200(0)
for t in probes:
    pt = photon_term(t)
    maxdev = max(maxdev, abs(pt - 1))
print("  max |photon term - 1| over 9 complex probes = %.3e" % float(maxdev))
RES["photon_term_max_dev_from_1"] = float(maxdev)

print("\n  Z_H(t) along the real axis (Euclidean / heat direction):")
for tv in [0, RR200("0.1"), RR200("0.5"), 1, 2, 5, 20, 100]:
    z = ZH(CC200(tv))
    print("    t = %8.3f   Z_H = %+.12f   (photon 1 + rest %.3e)"
          % (float(tv), float(z.real()), float(z.real() - 1)))
print("  -> Z_H(0) = %d = H(167);  Z_H(t) -> 1 as t -> +oo  (photon is the only survivor)"
      % Hn)

print("\n  |Z_H(t)| along the imaginary axis (Lorentzian / unitary direction):")
for b in [0, RR200("0.5"), 1, RR200(pi) / 4, RR200(pi) / 2, RR200(pi), 2 * RR200(pi)]:
    z = ZH(CC200(0, b))
    print("    Im t = %8.5f   |Z_H| = %.12f" % (float(b), float(abs(z))))
print("  -> no decay on the imaginary axis: pure phase rotation (unitary), |Z| bounded by 15")

# ---------------------------------------------------------------------------
# §3  The Ihara poles in u and in t
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §3  THE IHARA ZETA POLES:  det(I - Bu + q u^2 I) = 0")
print("=" * 74)
print(" for each eigenvalue lambda:  q u^2 - lambda u + 1 = 0")

Ru = PolynomialRing(CC200, "u")
uvar = Ru.gen()

poles = []
for i, l in enumerate(lams):
    rts = (q * uvar ** 2 - CC200(l) * uvar + 1).roots(CC200, multiplicities=False)
    for r in rts:
        poles.append((i, l, r))

print("\n  30 poles u, with t = -log(u):")
print("  %-4s %-16s %-30s %-28s" % ("eig", "lambda", "u", "t = -log u"))
crit_re = RR200(log(q)) / 2
on_line = 0
offs = []
for i, l, r in poles:
    t = -log(CC200(r))
    tag = ""
    if i == 0:
        tag = "  <- EISENSTEIN (photon)"
    else:
        d = abs(t.real() - crit_re)
        offs.append(d)
        if d < RR200("1e-40"):
            on_line += 1
    print("  %-4d %-16.9f (%+.9f,%+.9f)   (%+.9f,%+.9f)%s"
          % (i, float(l), float(r.real()), float(r.imag()),
             float(t.real()), float(t.imag()), tag))

print("\n  critical line Re(t) = (log q)/2 = %.15f" % float(crit_re))
print("  cuspidal poles ON that line: %d / 28    max deviation = %.3e"
      % (on_line, float(max(offs)) if offs else 0.0))
print("  equivalently |u| = 1/sqrt(q) = %.15f  <=>  Re(s) = 1/2" % float(1 / sqrt(RR200(q))))
print("  Eisenstein poles sit at u = 1 and u = 1/q, i.e. t = 0 and t = log q = %.9f"
      % float(log(RR200(q))))
RES["critical_line_Re_t"] = float(crit_re)
RES["cuspidal_poles_on_critical_line"] = int(on_line)
RES["cuspidal_pole_max_deviation"] = float(max(offs)) if offs else 0.0

print("\n  e^{-Re t*} = %.15f  =  1/sqrt(q) = the Born amplitude"
      % float(exp(-crit_re)))
print("  |u*|^2     = %.15f  =  1/q       = the Born probability"
      % float(exp(-2 * crit_re)))

# ---------------------------------------------------------------------------
# §4  det(I - Bu + qu^2 I) = u^15 * P(u^{-1} + qu)
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §4  THE BRIDGE IDENTITY:  det(I - Bu + q u^2 I) = u^H * P(u^{-1} + q u)")
print("=" * 74)

P = cp   # P(z) = det(zI - B)
worst = RR200(0)
for uv in [CC200("0.3"), CC200("0.11"), CC200(0, "0.4"), CC200("0.2", "0.35"),
           CC200("0.7071067811865475", "0.1")]:
    lhs = (identity_matrix(CC200, Hn) - B.change_ring(CC200) * uv
           + CC200(q) * uv ** 2 * identity_matrix(CC200, Hn)).determinant()
    rhs = uv ** Hn * CC200(P(uv ** -1 + q * uv))
    worst = max(worst, abs(lhs - rhs))
    print("  u = (%+.6f,%+.6f)  |lhs - rhs| = %.3e"
          % (float(uv.real()), float(uv.imag()), float(abs(lhs - rhs))))
print("  max |lhs - rhs| = %.3e   -> IDENTITY HOLDS" % float(worst))
RES["bridge_identity_max_error"] = float(worst)
print("\n  So:  log zeta_Ihara(u) = -log det(...) = -H*log u - log P(z)  with  z = u^{-1} + qu.")
print("  The Lagrangian's variable z and complex time are the SAME variable.")

# ---------------------------------------------------------------------------
# §5  z(s) = 2 sqrt(q) cosh((s - 1/2) log q)
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §5  THE MAP  z(s) = 2 sqrt(q) * cosh((s - 1/2) log q)")
print("=" * 74)

lq = RR200(log(q))
def z_of_s(s):
    s = CC200(s)
    return 2 * sqrt(CC200(q)) * cosh((s - CC200(1) / 2) * lq)

# consistency with z = u^{-1} + qu, u = q^{-s}
w = RR200(0)
for sv in [CC200("0.3"), CC200("2.5"), CC200("0.5", "1.7"), CC200("1.2", "-0.4")]:
    uu = exp(-sv * lq)
    w = max(w, abs(z_of_s(sv) - (uu ** -1 + q * uu)))
print("  max |2 sqrt(q) cosh((s-1/2)log q)  -  (u^{-1}+qu)| = %.3e" % float(w))
RES["z_of_s_max_error"] = float(w)

print("\n  s = 0 :  z = %.15f" % float(z_of_s(CC200(0)).real()))
print("  s = 1 :  z = %.15f" % float(z_of_s(CC200(1)).real()))
print("  -> both give z = q+1 = %d = the EISENSTEIN eigenvalue (the photon)" % (q + 1))

print("\n  on the critical line s = 1/2 + i*gamma,  z is REAL and confined to [-2sqrt q, 2sqrt q]:")
print("    2 sqrt(q) = %.15f" % float(ram))
mx = RR200(0)
for g in [RR200(0), RR200("0.3"), RR200("1.0"), RR200("2.0"), RR200("4.5"), RR200("9.0")]:
    zz = z_of_s(CC200(RR200(1) / 2, g))
    mx = max(mx, abs(zz.imag()))
    print("    gamma = %6.2f   z = (%+.12f, %+.3e)   |z| <= 2sqrt q : %s"
          % (float(g), float(zz.real()), float(zz.imag()),
             abs(zz.real()) <= ram + RR200("1e-30")))
print("    max |Im z| on the critical line = %.3e" % float(mx))
print("  -> critical line  <->  Ramanujan interval.  GRAPH-RH == DELIGNE'S BOUND.")
RES["max_Im_z_on_critical_line"] = float(mx)

# each cuspidal lambda's own gamma
print("\n  each cuspidal eigenvalue as a point on the critical line, lambda = 2 sqrt(q) cos(gamma log q):")
gammas = []
for l in cusp:
    th = arccos(CC200(l) / ram).real()      # Hashimoto phase
    g = th / lq
    gammas.append((l, th, g))
    print("    lambda = %+.12f   theta = %.12f rad = %8.4f deg   gamma = theta/log q = %.9f"
          % (float(l), float(th), float(th * 180 / RR200(pi)), float(g)))

sum_theta = sum(t for _, t, _ in gammas)
print("\n  sum of the 14 Hashimoto phases = %.9f = %.6f * pi"
      % (float(sum_theta), float(sum_theta / RR200(pi))))
print("  deficit from 7*pi              = %.9f = pi/%.6f"
      % (float(7 * RR200(pi) - sum_theta), float(RR200(pi) / (7 * RR200(pi) - sum_theta))))
RES["sum_hashimoto_phases_over_pi"] = float(sum_theta / RR200(pi))
RES["deficit_from_7pi"] = float(7 * RR200(pi) - sum_theta)

# ---------------------------------------------------------------------------
# §6  Where the saddle z* = alpha^{-1} sits in complex time
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §6  THE SADDLE  z* = alpha^{-1}  IN THE COMPLEX-TIME COORDINATE")
print("=" * 74)

# solve u^{-1} + q u = alpha^{-1}  ->  q u^2 - alpha^{-1} u + 1 = 0
rts = (q * uvar ** 2 - CC200(ALPHA_INV) * uvar + 1).roots(CC200, multiplicities=False)
u_star = min(rts, key=lambda r: abs(r))      # the small root
print("  alpha^{-1}                 = %.15f" % float(ALPHA_INV))
print("  u* (small root)            = %.18f" % float(u_star.real()))
print("  alpha = 1/alpha^{-1}       = %.18f" % float(1 / ALPHA_INV))
print("  u* - alpha                 = %.3e   (u* = alpha - 2 alpha^3 + ... )"
      % float(abs(u_star.real() - 1 / ALPHA_INV)))
s_star = -log(u_star.real()) / lq
print("  s* = -log_q(u*)            = %.15f" % float(s_star))
print("  t* = s* log q              = %.15f" % float(s_star * lq))
print("  log_q(alpha^{-1})          = %.15f" % float(log(ALPHA_INV) / lq))
print("  b = 7 ;  s* - b            = %.15f" % float(s_star - 7))
RES["u_star"] = float(u_star.real())
RES["s_star"] = float(s_star)
RES["alpha"] = float(1 / ALPHA_INV)

print("\n  distance from saddle to nearest singularity, in the u-plane:")
print("    |u*|          = %.15f   (the saddle)" % float(abs(u_star)))
print("    1/q           = %.15f   (nearest pole, Eisenstein)" % float(RR200(1) / q))
print("    1/sqrt(q)     = %.15f   (critical circle, 28 cuspidal poles)" % float(1 / sqrt(RR200(q))))
print("    |u*| * 2sqrt q = %.15f   = the walk-sum convergence ratio"
      % float(abs(u_star) * ram))
print("    |u*| * q       = %.15f   = ratio to the nearest pole"
      % float(abs(u_star) * q))
RES["convergence_ratio_ustar_times_2sqrtq"] = float(abs(u_star) * ram)

# ---------------------------------------------------------------------------
# §7  Functional equation:  t -> log q - t   (s -> 1 - s)
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §7  THE FUNCTIONAL EQUATION  s -> 1 - s   (t -> log q - t)")
print("=" * 74)
print("  z(s) is even about s = 1/2, so z(s) = z(1-s) exactly:")
w = RR200(0)
for sv in [CC200("0.2"), CC200("3.1"), CC200("0.5", "2.2"), CC200("-1.3", "0.7")]:
    d = abs(z_of_s(sv) - z_of_s(1 - sv))
    w = max(w, d)
    print("    s = (%+.4f,%+.4f)   |z(s) - z(1-s)| = %.3e"
          % (float(sv.real()), float(sv.imag()), float(d)))
print("  max = %.3e" % float(w))
print("  fixed line of s -> 1-s  is  Re(s) = 1/2  =  Re(t) = (log q)/2  = the critical line.")
print("  the two Eisenstein poles t = 0 and t = log q are exchanged by it:")
print("    photon poles at s = 0 and s = 1 -> one full flip;  critical line is the MIDPOINT.")
RES["functional_equation_max_error"] = float(w)

# ---------------------------------------------------------------------------
# §8  The framework's quark complex times placed in this plane
# ---------------------------------------------------------------------------
print("\n" + "=" * 74)
print(" §8  THE CH7 QUARK COMPLEX TIMES (heat-kernel clock) vs THE IHARA CLOCK")
print("=" * 74)
print("  Ch7 §7.7.1h times are for Z(t) = Tr exp(-t dL) on a Hecke TRANSITION Laplacian dL,")
print("  which is a different clock from the Ihara s. Reported side by side, not identified.")

quarks = [
    ("up",      RR200(0),             RR200(pi) / 6,  "i*pi/Z_B"),
    ("down",    RR200(1) / 2,         RR200(pi) / 4,  "1/2 + i*pi/sigma_1"),
    ("strange", 2 * log((1 + sqrt(RR200(5))) / 2), RR200(0), "2 log phi"),
    ("charm",   RR200(2),             RR200(0),       "q = 2"),
]
print("\n  %-9s %-22s %-14s %-14s %-12s" % ("quark", "t (Ch7)", "Re t", "|u|=e^-Re t", "vs 1/sqrt q"))
for name, re_t, im_t, lab in quarks:
    uu = exp(-re_t)
    print("  %-9s %-22s %-14.9f %-14.9f %+.9f"
          % (name, lab, float(re_t), float(uu), float(uu - 1 / sqrt(RR200(q)))))
print("\n  critical value 1/sqrt(q) = %.9f  <->  Re t = (log 2)/2 = %.9f"
      % (float(1 / sqrt(RR200(q))), float(crit_re)))
print("  NOTE: the down quark's Re(t) = 1/2 is NOT (log 2)/2 = %.6f." % float(crit_re))
print("        The two '1/2's live on different clocks. Flagged, not identified.")
RES["down_quark_Re_t"] = float(0.5)
RES["ihara_critical_Re_t"] = float(crit_re)

# ---------------------------------------------------------------------------
# save
# ---------------------------------------------------------------------------
if not os.path.isdir(OUT):
    os.makedirs(OUT)
with open(os.path.join(OUT, "22_complex_time_plane.json"), "w") as f:
    json.dump({k: (int(v) if isinstance(v, int) else float(v)) for k, v in RES.items()},
              f, indent=2, sort_keys=True)
print("\n" + "=" * 74)
print(" saved: _out/22_complex_time_plane.json")
print("=" * 74)
