# =============================================================================
# 41_qg_path_integral_ihara.sage
# Q4 (quantum gravity): the QG path integral IS the Ihara zeta -- the sum over the
# substrate's closed-geodesic histories (11.5.1).  For the supersingular 2-isogeny
# graph B_2(167) (3-regular, q=2) the Bass-Hashimoto form is
#     1/zeta(u) = det(I - u B_2 + 2 u^2 I) = prod_lambda (1 - lambda u + 2 u^2),
# and equivalently the SUM OVER HISTORIES  zeta(u) = exp( sum_m N_m u^m / m ),
# N_m = #closed non-backtracking walks of length m (the geodesics).  Two QG readings:
#   - the cuspidal poles lie on the Ramanujan circle |u| = 1/sqrt(q) = 1/sqrt2 (the
#     graph-RH, Ch14) -- the UNITARITY of the path integral / the Hartnoll-Yang primon
#     gas partition function Z = zeta = prod_geodesics (1 - u^len)^{-1} (5.5.5);
#   - the Perron (photon, lambda=3 > 2 sqrt2) gives the trivial poles u = 1, 1/2.
# DATE: 2026-06-30.
# =============================================================================

from sage.all import *

M = BrandtModule(167); N = M.dimension(); B = M.hecke_matrix(2)
q = 2
evs = sorted([CDF(e) for e in matrix(CDF, B).eigenvalues()], key=lambda z: -z.real())
u = polygen(QQ, 'u')

print("=" * 76)
print(" Q4: the QG path integral = Ihara zeta of B_2(167)  (sum over geodesic histories)")
print("=" * 76)

# (1) 1/zeta(u) = det(I - u B + 2 u^2 I) -- the Bass-Hashimoto determinant
zinv = (identity_matrix(u.parent(), N) - u * B + q * u**2 * identity_matrix(u.parent(), N)).det()
print("\n (1) 1/zeta(u) = det(I - uB + 2u^2 I), a degree-%d polynomial" % zinv.degree())
print("     leading + trailing terms: %s ... %s" %
      (" + ".join(str(c) + "u^%d" % i for i, c in list(enumerate(zinv))[:3]),
       "%su^%d" % (zinv.list()[-1], zinv.degree())))

# (2) poles u_lambda = roots of 2u^2 - lambda u + 1 = 0 per eigenvalue; classify
ram = 1 / sqrt(2.0)
print("\n (2) poles per eigenvalue (2u^2 - lambda u + 1 = 0):  trivial vs Ramanujan circle")
print("     %8s | %22s | %8s | %s" % ("lambda", "u (pole)", "|u|", "class"))
ncusp_on = 0; ncusp = 0
for lam in evs:
    disc = (lam * lam - 4 * q) ** 0.5
    for s in (1, -1):
        upole = (lam + s * disc) / (2 * q)
        cls = ""
        if abs(lam.real() - 3) < 1e-6 and abs(lam.imag()) < 1e-6:
            cls = "TRIVIAL (photon lambda=3)"
        else:
            ncusp += 1
            on = abs(abs(upole) - ram) < 1e-6
            ncusp_on += on
            cls = "Ramanujan |u|=1/sqrt2" if on else "OFF-CIRCLE"
        if abs(lam.imag()) < 1e-9:   # print one row per real eigenvalue pair
            print("     %8.4f | %9.4f%+9.4fi | %8.5f | %s" %
                  (lam.real(), upole.real(), upole.imag(), abs(upole), cls))
print("     cuspidal poles ON the Ramanujan circle |u|=1/sqrt2: %d of %d  (graph-RH/unitarity) %s"
      % (ncusp_on, ncusp, "OK" if ncusp_on == ncusp else "(check)"))

# (3) sum over histories: N_m = Tr p_m(B), zeta = exp( sum_m N_m u^m/m )
def pm(m):
    p0 = identity_matrix(QQ, N); p1 = B
    if m == 0: return p0
    if m == 1: return p1
    for _ in range(2, m + 1):
        p0, p1 = p1, B * p1 - q * p0
    return p1
print("\n (3) sum over geodesic histories  N_m = #closed non-backtracking walks length m:")
print("     m   :  " + "  ".join("%5d" % m for m in range(1, 9)))
print("     N_m :  " + "  ".join("%5d" % ZZ(pm(m).trace()) for m in range(1, 9)))
print("     zeta(u) = exp( sum_m N_m u^m / m ) = prod_geodesics (1 - u^len)^{-1}  [path integral]")

print("\n  Reading: the QG path integral is the Ihara zeta -- the generating function of the")
print("  substrate's closed-geodesic histories; its cuspidal poles sit on the Ramanujan circle")
print("  (graph-RH = unitarity), and it IS the Hartnoll-Yang primon-gas partition function of")
print("  gravity (5.5.5, Thm 1.6.K). The prime-level tower is the sum over geometries.")
print("=" * 76)
