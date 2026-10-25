# Turok notebook 151 (2026-09-07) — copy of thesis receipt `06_alpha/sage/14_alpha_as_a_temperature_of_the_167_gas.sage` (float-formatting patched, flag 136); outputs in _out/ under this notebook's name.
# 151_alpha_as_a_depth_of_the_167_gas.sage (2026-09-06)
# Writes the Chapter 6 alpha equation in the variables of 07_mass_spectrum/sage/77 and
# LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md.
#   (1) Tr[B(bI-B)^-1] = Z_167(b) - H, H = 15, B = B_2(167).
#   (2) s_alpha from 2^s + 2^{1-s} = b*, beta_HY = s - 1/2, t = 2^-s, r = sqrt2 t, u = t/(1+2t^2) = 1/b*.
#   (3) sector split of the occupation at b*: Eisenstein, golden pair, twelve wild; 30 digits.
#   (4) A(nu) = e^nu - (137+delta) nu - log det(I - e^-nu B) and its stationary point;
#       comparison with Chapter 10's Gamma_eff(z) = -z + log det(zI - B) + 122 log z
#       (06_alpha/sage/10_saddle_effective_action.sage).
#   (5) Ward factor 1 - 3u, Eisenstein response 3u/(1-3u), lepton-domain test u < 1/3.
#   (6) HY charged-oscillator occupation N_a at the place 2 for every eigenvalue at u = 1/b*.
# Stands on 06_alpha/sage/01, 04, 07, 10, 13; 07_mass_spectrum/sage/77;
# 11_qm_brandt_arithmetic/sage/137; experiments/sage/lepton_banach_chemical_ricci.sage.
# Output: _out/151_alpha_as_a_depth_of_the_167_gas.{txt,json}
import json, os

RF = RealField(400)

# 2026-09-07 (flag 136): never format a Sage real with %f — it goes through float(). S() prints the real at full precision.
def S(v, d=30):
    try:
        return v.str(digits=d)
    except Exception:
        return ('%%.%df' % d) % v
lines = []
def P(s=""):
    print(s); lines.append(str(s))

B = BrandtModule(167).hecke_matrix(2)
H = B.nrows()
Bz = matrix(ZZ, B)
cp = Bz.charpoly()
facs = [(f, m) for f, m in cp.factor()]
Qb = [f for f, m in facs if f.degree() == 12][0]
c_alpha = [1, -2, 16, -8, -97, 113, 35, -26]
delta = sum(RF(c_alpha[k]) / RF(240)**(k+1) for k in range(8))

# ---- eigenvalues from the three charpoly factors, high precision -------------
lam_eis = [RF(3)]
phi = (1 + RF(5).sqrt()) / 2
lam_gold = [1/phi, -phi]
lam_wild = sorted([RF(r) for r in Qb.roots(RF, multiplicities=False)])
lam_all = lam_eis + lam_gold + lam_wild

P("(0) SPECTRUM OF B_2(167)")
P("  H = dim B = %d ; charpoly factors: %s" % (H, [ (f, m) for f, m in facs ]))
P("  Eisenstein: %s" % [str(RF(v)) for v in lam_eis])
P("  golden pair (1/phi, -phi): %s  %s" % (S(lam_gold[0], 30), S(lam_gold[1], 30)))
P("  wild orbit-b (12 roots of Q_b):")
for v in lam_wild:
    P("    %s" % S(v, 30))
P("  count = %d" % len(lam_all))

# ---- (1) the alpha equation in the lepton form ------------------------------
def resolvent(bv):
    return sum(l / (bv - l) for l in lam_all)

def Z167(xv):
    return sum(xv / (xv - l) for l in lam_all)

beta = RF(137)
for _ in range(200):
    beta = RF(137) + resolvent(beta) + delta
bstar = beta

Bm = matrix(RF, Bz)
Im = identity_matrix(RF, H)
tr_matrix = (Bm * (bstar * Im - Bm).inverse()).trace()

P()
P("(1) THE ALPHA EQUATION IN THE LEPTON FORM  b = 137 + delta + [Z_167(b) - H]")
P("  delta = sum c_k/240^k, c = %s" % c_alpha)
P("  delta                          = %s" % S(delta, 30))
P("  fixed point b* (400-bit)       = %s" % S(bstar, 30))
P("  Tr[B(b*I-B)^-1] (matrix)       = %s" % S(tr_matrix, 30))
P("  sum_a lam/(b*-lam) (spectrum)  = %s" % S(resolvent(bstar), 30))
P("  Z_167(b*) - H                  = %s" % S((Z167(bstar) - H), 30))
P("  |matrix - spectrum|            = %.3e" % abs(tr_matrix - resolvent(bstar)))
P("  |Z-H - resolvent|              = %.3e" % abs(Z167(bstar) - H - resolvent(bstar)))
P("  137 + delta + [Z-H] - b*       = %.3e" % abs(RF(137) + delta + Z167(bstar) - H - bstar))
P("  lepton form F(n) = b + delta + c[Z_p(x) - H]: for alpha b = 137, c = 1, x = b* (not phi^n)")

# ---- (2) the temperature coordinate at the place 2 --------------------------
def s_real(xv):
    return ((xv + (xv**2 - 8).sqrt()) / 2).log() / RF(2).log()

s_alpha = s_real(bstar)
beta_HY = s_alpha - RF(1)/2
t_alpha = RF(2)**(-s_alpha)
r_alpha = RF(2).sqrt() * t_alpha
u_alpha = t_alpha / (1 + 2*t_alpha**2)

P()
P("(2) THE TEMPERATURE COORDINATE  x = 2^s + 2^{1-s} AT THE PLACE 2")
P("  x = b* = %s" % S(bstar, 30))
P("  s_alpha                       = %s" % S(s_alpha, 30))
P("  beta_HY = s - 1/2             = %s" % S(beta_HY, 30))
P("  t = 2^-s                      = %s" % S(t_alpha, 30))
P("  r = sqrt2 t = 2^{1/2 - s}     = %s" % S(r_alpha, 30))
P("  u = t/(1+2t^2)                = %s" % S(u_alpha, 30))
P("  1/b*                          = %s" % S((1/bstar), 30))
P("  |u - 1/b*|                    = %.3e" % abs(u_alpha - 1/bstar))
P("  2^s + 2^{1-s} - b*            = %.3e" % abs(RF(2)**s_alpha + RF(2)**(1-s_alpha) - bstar))
P("  s(x=3) = 1 (photon) ; s(x=2sqrt2) = 1/2 (Deligne edge, minimum)")
P("  log2(b*)                      = %s" % S((bstar.log()/RF(2).log()), 30))
P("  s_alpha - log2(b*)            = %.3e   (= log2(1 + 2^{1-2s}) )" % (s_alpha - bstar.log()/RF(2).log()))

# ---- (3) the occupation split by sector at b* -------------------------------
occ_eis = sum(l/(bstar - l) for l in lam_eis)
occ_gold = sum(l/(bstar - l) for l in lam_gold)
occ_wild = sum(l/(bstar - l) for l in lam_wild)
occ_gold_closed = (2 - bstar) / (bstar**2 + bstar - 1)

P()
P("(3) OCCUPATION OF THE LEVEL-167 GAS AT s_alpha, BY SECTOR (30 digits)")
P("  Eisenstein 3/(b*-3)                 = %s" % S(occ_eis, 30))
P("  golden (1/phi)/(b*-1/phi) + (-phi)/(b*+phi)")
P("            = (2-b*)/(b*^2+b*-1)      = %s" % S(occ_gold, 30))
P("            closed form check          = %s" % S(occ_gold_closed, 30))
P("            |diff|                     = %.3e" % abs(occ_gold - occ_gold_closed))
P("  wild (twelve orbit-b poles)         = %s" % S(occ_wild, 30))
P("  total                               = %s" % S((occ_eis + occ_gold + occ_wild), 30))
P("  b* - 137 - delta                    = %s" % S((bstar - 137 - delta), 30))
P("  per-pole table (lambda, lambda/(b*-lambda)):")
for l in lam_all:
    P("    %+.30f   %+.30f" % (l, l/(bstar - l)))

# ---- (4) the action, its sign, and Chapter 10's Gamma_eff -------------------
def logdetK(nu):
    z = nu.exp()
    return sum((1 - l/z).log() for l in lam_all)

def A(nu):
    return nu.exp() - (RF(137) + delta)*nu - logdetK(nu)

def Aprime(nu):
    z = nu.exp()
    return z - (RF(137) + delta) - sum(l/(z - l) for l in lam_all)

def Adouble(nu):
    z = nu.exp()
    return z + sum(l*z/(z - l)**2 for l in lam_all)

nu_star = bstar.log()

def gamma_prime(z, shift):
    return -1 + sum(1/(z - l) for l in lam_all) + shift/z

def saddle(shift):
    z = RF(137)
    for _ in range(200):
        gp = gamma_prime(z, shift)
        gpp = -sum(1/(z - l)**2 for l in lam_all) - shift/z**2
        z = z - gp/gpp
    return z

z_122 = saddle(RF(122))
z_122d = saddle(RF(122) + delta)
beta_nodelta = RF(137)
for _ in range(200):
    beta_nodelta = RF(137) + resolvent(beta_nodelta)

P()
P("(4) THE ACTION A(nu) = e^nu - (137+delta) nu - log det(I - e^-nu B), nu = log b")
P("  nu* = log b*                        = %s" % S(nu_star, 30))
P("  A'(nu*)                             = %.3e" % abs(Aprime(nu_star)))
P("  A''(nu*)                            = %s   (positive: minimum)" % S(Adouble(nu_star), 30))
P("  A(nu) = -Gamma_eff(z) with shift 122+delta, z = e^nu:")
P("    log det(I - B/z) = log det(zI - B) - H log z, H = %d, 137 - H = 122" % H)
lhs = A(nu_star)
z = bstar
rhs = -(-z + sum((z - l).log() for l in lam_all) + (RF(122) + delta)*z.log())
P("    A(nu*)                            = %s" % S(lhs, 30))
P("    -[-z + log det(zI-B) + (122+delta) log z] = %s" % S(rhs, 30))
P("    |diff|                            = %.3e" % abs(lhs - rhs))
P("  saddle of Gamma_eff, shift 122      = %s" % S(z_122, 30))
P("  Banach fixed point with delta = 0   = %s" % S(beta_nodelta, 30))
P("  |saddle(122) - Banach(delta=0)|     = %.3e" % abs(z_122 - beta_nodelta))
P("  saddle of Gamma_eff, shift 122+delta= %s" % S(z_122d, 30))
P("  b* (Banach with delta)              = %s" % S(bstar, 30))
P("  |saddle(122+delta) - b*|            = %.3e" % abs(z_122d - bstar))
P("  b* - saddle(122)                    = %s" % S((bstar - z_122), 30))
P("  delta                               = %s" % S(delta, 30))
P("  |(b* - saddle(122)) - delta|        = %.3e" % abs(bstar - z_122 - delta))
P("  sign of the determinant term in A: -log det K  (Grassmann/Witten-index sign)")
P("  coefficient of -log det K in A      = 1 (one complex multiplet; leptons carry c/log phi)")
P("  boson would give +1/2 log det K")

# ---- (5) Ward factor and the lepton domain ----------------------------------
P()
P("(5) WARD / EISENSTEIN FACTOR AT u = 1/b*")
P("  u                                   = %s" % S(u_alpha, 30))
P("  1 - 3u                              = %s" % S((1 - 3*u_alpha), 30))
P("  3u/(1-3u)                           = %s" % S((3*u_alpha/(1 - 3*u_alpha)), 30))
P("  3/(b*-3)                            = %s" % S((3/(bstar - 3)), 30))
P("  u < 1/3 (lepton domain, s > 1)      = %s" % bool(u_alpha < RF(1)/3))
P("  s_alpha > 1                         = %s" % bool(s_alpha > 1))
P("  1 - 3u = 0 at s = 1 (photon) and s = 0")

# ---- (6) HY charged-oscillator occupation numbers at the place 2 ------------
P()
P("(6) HY CHARGED-PAIR DATA AT THE PLACE 2, r = sqrt2 t, 2 sqrt2 cos th_a = lam_a")
P("  %-32s %-24s %-24s %-24s" % ("lambda", "theta_a/pi", "N_a", "lam/(b*-lam)"))
rows_occ = []
CFp = ComplexField(400)
for l in lam_all:
    D_a = 1 - l*t_alpha + 2*t_alpha**2
    N_a = (l*t_alpha - 4*t_alpha**2) / D_a
    arg = l/(2*RF(2).sqrt())
    if abs(arg) <= 1:
        th = arg.arccos(); thstr = S(th/RF.pi(), 20)
    else:
        th = CFp(arg).arccos(); thstr = S(th.imag(), 20) + " i (non-tempered)"
    P("  %+.24f  %-24s %+.20f  %+.20f" % (l, thstr, N_a, l/(bstar - l)))
    rows_occ.append({"lambda": str(l), "theta_over_pi": thstr, "N_a": str(N_a),
                     "resolvent_term": str(l/(bstar - l))})
sumN = sum((l*t_alpha - 4*t_alpha**2)/(1 - l*t_alpha + 2*t_alpha**2) for l in lam_all)
jac = (1 - 2*t_alpha**2)/(1 + 2*t_alpha**2)
ZmH = (sumN + 4*H*t_alpha**2/(1 + 2*t_alpha**2)) / jac
P("  sum_a N_a                           = %s" % S(sumN, 30))
P("  [sum N_a + 4H t^2/(1+2t^2)]/[(1-2t^2)/(1+2t^2)] = %s" % S(ZmH, 30))
P("  Z_167(b*) - H                       = %s" % S((Z167(bstar) - H), 30))
P("  |diff|                              = %.3e" % abs(ZmH - (Z167(bstar) - H)))

os.makedirs("_out", exist_ok=True)
open("_out/151_alpha_as_a_depth_of_the_167_gas.txt", "w").write("\n".join(lines) + "\n")
json.dump({
    "beta_star": str(bstar),
    "delta": str(delta),
    "s_alpha": str(s_alpha),
    "beta_HY": str(beta_HY),
    "t": str(t_alpha), "r": str(r_alpha), "u": str(u_alpha),
    "occ_eisenstein": str(occ_eis),
    "occ_golden": str(occ_gold),
    "occ_wild": str(occ_wild),
    "occ_total": str(occ_eis + occ_gold + occ_wild),
    "saddle_shift_122": str(z_122),
    "banach_delta_zero": str(beta_nodelta),
    "saddle_shift_122_plus_delta": str(z_122d),
    "ward_one_minus_3u": str(1 - 3*u_alpha),
    "A_second_derivative": str(Adouble(nu_star)),
    "eigenvalues": [str(l) for l in lam_all],
    "oscillators": rows_occ,
}, open("_out/151_alpha_as_a_depth_of_the_167_gas.json", "w"), indent=1)
