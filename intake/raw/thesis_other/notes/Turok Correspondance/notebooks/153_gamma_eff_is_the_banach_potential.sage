# Turok notebook 153 (2026-09-07) — copy of thesis receipt `10_sm_lagrangian/sage/11_gamma_eff_is_the_banach_potential.sage` (float-formatting patched, flag 136); outputs in _out/ under this notebook's name.
# 153_gamma_eff_is_the_banach_potential.sage (2026-09-06)
# Chapter 10 §10.1.1 Gamma_eff(z) = -z + log det(zI - B) + 122 log z written in the
# variables of the lepton Banach note (LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md,
# cell_action_lepton_audit.md, Ch7 §7.3.1c).
#   (1) exact saddle identity  z*Gamma'(z) = -z + 122 + H + Tr[B(zI-B)^-1]  over QQ(z);
#       hence saddle <=> z = (122 + H) + Tr[B(zI-B)^-1] and 122 = 137 - H.
#   (2) numeric saddle at shift 122 and 122+delta_alpha, 400 bits; Gamma'' at the saddle;
#       -z d/dz log P at the saddle.
#   (3) temperature coordinate z = 2^s + 2^{1-s}; u = 1/z; Ward factor 1 - 3u.
#   (4) sign: A(nu) = -Gamma_eff(e^nu) = e^nu - 137 nu - log det(I - e^-nu B);
#       coefficient of -log det K, boson (+1/2) vs Grassmann (-1) comparison.
#   (5) the same action shape at the lepton levels 263, 349: harmonic tree
#       A_l(nu) = (1/(2 c log phi))(nu - (b+delta) log phi)^2 - log det(I - e^-nu B_p),
#       its stationary point and curvature, vs the Chapter 10 tree e^nu - Lambda nu.
#   (6) the shift Lambda_p that would put the lepton root at a Chapter-10-shaped saddle.
#   (7) exp(Gamma_eff) = z^122 e^-z det(zI - B): Laplace/Gamma-measure form and
#       int_0^inf exp(Gamma_eff) dz = sum_k c_k Gamma(123 + k).
# Stands on: 10_sm_lagrangian/sage/10_sm_walk_count_taylor.sage;
#   06_alpha/sage/10_saddle_effective_action.sage; 06_alpha/sage/14_alpha_as_a_temperature_of_the_167_gas.sage;
#   07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage;
#   experiments/sage/cell_action_lepton_audit_check.sage;
#   experiments/sage/lepton_banach_chemical_ricci.sage.
# Output: _out/153_gamma_eff_is_the_banach_potential.{txt,json}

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

rec = {}

# ---------------------------------------------------------------- (1) identity
B = BrandtModule(167).hecke_matrix(2)
H = B.nrows()
Bz = matrix(ZZ, B)
Rz = PolynomialRing(QQ, 'z')
z = Rz.gen()
Pz = Bz.charpoly()(z)
dPz = Pz.derivative(z)
adj_num = (z * dPz - z * Pz)          # z*(P' - P)
# z*Gamma'(z) = -z + z P'/P + 122 ; multiply through by P:
lhs = -z * Pz + z * dPz + 122 * Pz
# Tr[B(zI-B)^-1] = P'/P - H/z  times ... use polynomial form: z P' - H P = P * Tr[B(zI-B)^-1]
resid_poly = z * dPz - H * Pz         # = P(z) * Tr[B(zI-B)^-1]
rhs = -z * Pz + (122 + H) * Pz + resid_poly
P("(1) THE SADDLE IDENTITY OVER Q[z]")
P("  H = dim B_2(167) = %d" % H)
P("  z*Gamma'(z)*P(z) - [ -z + 122 + H + Tr[B(zI-B)^-1] ]*P(z) = %s" % (lhs - rhs))
P("  z*P'(z) - H*P(z) == P(z)*Tr[B(zI-B)^-1] as polynomials: %s" % ((z*dPz - H*Pz) == resid_poly))
P("  saddle condition: z = (122 + H) + Tr[B(zI-B)^-1] = %d + Tr[B(zI-B)^-1]" % (122 + H))
P("  122 + H = %d ; 137 - H = %d ; N_B6 - b - H = 144 - 7 - 15 = %d" % (122 + H, 137 - H, 144 - 7 - 15))
rec["H_167"] = int(H)
rec["identity_lhs_minus_rhs_is_zero"] = bool((lhs - rhs) == 0)
rec["shift_122_equals_137_minus_H"] = bool(122 == 137 - H)

# ------------------------------------------------------------- (2) the saddle
cp = Bz.charpoly()
facs = [(f, m) for f, m in cp.factor()]
Qb = [f for f, m in facs if f.degree() == 12][0]
phi = (1 + RF(5).sqrt()) / 2
lam = [RF(3), 1/phi, -phi] + sorted([RF(r) for r in Qb.roots(RF, multiplicities=False)])
c_alpha = [1, -2, 16, -8, -97, 113, 35, -26]
delta_a = sum(RF(c_alpha[k]) / RF(240)**(k + 1) for k in range(8))

def resolv(x, ls):    # Tr[B(xI-B)^-1]
    return sum(l / (x - l) for l in ls)

def gam(x, shift):    # Gamma_eff
    return -x + sum(log(abs(x - l)) for l in lam) + shift * log(x)

def gam1(x, shift):
    return -1 + sum(1 / (x - l) for l in lam) + shift / x

def gam2(x, shift):
    return -sum(1 / (x - l)**2 for l in lam) - shift / x**2

def saddle(shift):
    x = RF(137)
    for _ in range(300):
        x = x - gam1(x, shift) / gam2(x, shift)
    return x

zs122 = saddle(RF(122))
zs122d = saddle(RF(122) + delta_a)
ban0 = RF(137)
for _ in range(300):
    ban0 = RF(137) + resolv(ban0, lam)
band = RF(137)
for _ in range(300):
    band = RF(137) + delta_a + resolv(band, lam)

P()
P("(2) THE SADDLE, 400 BITS")
P("  delta_alpha                        = %s" % S(delta_a, 30))
P("  saddle(shift 122)                  = %s" % S(zs122, 30))
P("  Banach fixed point (delta = 0)     = %s" % S(ban0, 30))
P("  |saddle(122) - Banach(0)|          = %.3e" % abs(zs122 - ban0))
P("  saddle(shift 122 + delta)          = %s" % S(zs122d, 30))
P("  Banach fixed point (with delta)    = %s" % S(band, 30))
P("  |saddle(122+delta) - Banach|       = %.3e" % abs(zs122d - band))
P("  CODATA alpha^-1                    = 137.035999084")
P("  Gamma_eff (shift 122)  at saddle   = %s" % S(gam(zs122, RF(122)), 24))
P("  Gamma_eff'  at saddle              = %.3e" % gam1(zs122, RF(122)))
P("  Gamma_eff'' at saddle              = %s" % S(gam2(zs122, RF(122)), 24))
P("  Gamma_eff'' sign                   = %s" % ("negative (maximum of Gamma_eff)" if gam2(zs122, RF(122)) < 0 else "positive"))
P("  -z d/dz log P at saddle(122)       = %s" % S((-(H + resolv(zs122, lam))), 24))
P("  H + Tr[B(z*I-B)^-1]                = %s" % S((H + resolv(zs122, lam)), 24))
P("  Tr[B(z*I-B)^-1] (the occupation)   = %s" % S(resolv(zs122, lam), 24))
for k, v in [("saddle_122", zs122), ("saddle_122_plus_delta", zs122d),
             ("banach_delta0", ban0), ("banach_delta", band),
             ("delta_alpha", delta_a), ("gamma2_at_saddle", gam2(zs122, RF(122))),
             ("resolvent_at_saddle", resolv(zs122, lam))]:
    rec[k] = str(v)

# ------------------------------------------------- (3) temperature coordinate
def s_of_x(xv):
    return log((xv + (xv**2 - 8).sqrt()) / 2) / log(RF(2))

s_a = s_of_x(zs122d)
u_a = 1 / zs122d
P()
P("(3) TEMPERATURE COORDINATE AT THE CHAPTER 10 SADDLE")
P("  z* = 2^s + 2^{1-s} at s          = %s" % S(s_a, 24))
P("  2^s + 2^{1-s} - z*               = %.3e" % (RF(2)**s_a + RF(2)**(1 - s_a) - zs122d))
P("  beta_HY = s - 1/2                = %s" % S((s_a - RF(1) / 2), 24))
P("  u = 1/z*                         = %s" % S(u_a, 24))
P("  1 - 3u                           = %s" % S((1 - 3 * u_a), 24))
P("  3u/(1-3u)                        = %s" % S((3 * u_a / (1 - 3 * u_a)), 24))
P("  3/(z*-3)                         = %s" % S((3 / (zs122d - 3)), 24))
P("  u < 1/3                          = %s" % bool(u_a < RF(1) / 3))
P("  s(x=3) = 1 ; s(x=2sqrt2) = 1/2")
rec["s_alpha"] = str(s_a)
rec["u_alpha"] = str(u_a)

# ------------------------------------------------------------ (4) the sign
def logdetK(x, ls):   # log det(I - B/x) = sum log(1 - l/x)
    return sum(log(1 - l / x) for l in ls)

def A_of_nu(nu, shift_lin, ls, Hd):
    x = exp(nu)
    return x - shift_lin * nu - logdetK(x, ls)

nu_s = log(zs122)
P()
P("(4) SIGN OF THE DETERMINANT TERM")
P("  -Gamma_eff(z) = z - 137 log z - log det(I - B/z)   [137 = 122 + H]")
lhs4 = -gam(zs122, RF(122))
rhs4 = zs122 - RF(137) * log(zs122) - logdetK(zs122, lam)
P("  -Gamma_eff(z*)                   = %s" % S(lhs4, 24))
P("  z* - 137 log z* - log det(I-B/z*)= %s" % S(rhs4, 24))
P("  |difference|                     = %.3e" % abs(lhs4 - rhs4))
P("  coefficient of -log det K in -Gamma_eff = 1")
P("  one complex Grassmann multiplet gives -1 * log det K")
P("  one real boson gives            +1/2 * log det K")
P("  lepton potential needs          -(c/log phi) * log det K")
P("  c/log phi at 167 (Chapter 10)   = 1  =>  c = log phi = %s" % S(log(phi), 24))
rec["minus_gamma_eq_grassmann_form_err"] = str(abs(lhs4 - rhs4))
rec["c_equivalent_at_167"] = str(log(phi))

# -------------------------------------------- (5) lepton levels in the same form
lep = {
    "muon": {"p": 263, "b": QQ(144) / 13, "c": QQ(3) / 13,
             "d": [0, -1, -22, 35, 9, -85, -53, 116]},
    "tau": {"p": 349, "b": QQ(305) / 18, "c": QQ(33) / 46,
            "d": [0, -21, -34, -49, 89, -103, -116, 86]},
}
P()
P("(5) THE LEPTON LEVELS IN THE SAME ACTION SHAPE")
P("  A_l(n) = (log phi / 2c)(n - b - delta)^2 - log det(I - phi^-n B_p)")
P("  A_10(nu) = e^nu - 137 nu - log det(I - e^-nu B)   [Chapter 10, level 167]")
logphi = log(phi)
for name in ["muon", "tau"]:
    d = lep[name]
    Bp = matrix(ZZ, BrandtModule(d["p"]).hecke_matrix(2))
    Hp = Bp.nrows()
    lp = sorted([RF(r) for r in Bp.charpoly().roots(RF, multiplicities=False)])
    if len(lp) < Hp:
        lp = sorted([RF(r) for r in Bp.change_ring(RF).eigenvalues()])
    dl = sum(RF(d["d"][k]) / RF(240)**(k + 1) for k in range(8))
    bb = RF(d["b"]); cc = RF(d["c"])
    n = bb
    for _ in range(400):
        n = bb + dl + cc * resolv(phi**n, lp)
    x = phi**n
    Fn = -cc * logphi * x * sum(l / (x - l)**2 for l in lp)
    A2_n = (logphi / cc) * (1 - Fn)
    s_l = s_of_x(x)
    Lam_p = x - resolv(x, lp)            # Chapter-10-shaped shift that would fix this root
    P("  %s: p = %d  H = %d  b = %s  c = %s" % (name, d["p"], Hp, d["b"], d["c"]))
    P("    delta                          = %s" % S(dl, 24))
    P("    n*                             = %s" % S(n, 24))
    P("    x = phi^n*                     = %s" % S(x, 18))
    P("    m/MeV (m_e = 0.51099895069)    = %s" % S((x * RF("0.51099895069")), 12))
    P("    Tr[B(xI-B)^-1] = Z_p - H       = %s" % S(resolv(x, lp), 24))
    P("    F_n                            = %s" % S(Fn, 24))
    P("    A_l''(n*) = (log phi/c)(1-F_n) = %s" % S(A2_n, 24))
    P("    s (x = 2^s + 2^{1-s})          = %s" % S(s_l, 18))
    P("    u = 1/x                        = %s" % S((1 / x), 24))
    P("    1 - 3u                         = %s" % S((1 - 3 / x), 24))
    P("    Chapter-10-shaped shift Lambda_p = x - Tr[B(xI-B)^-1] = %s" % S(Lam_p, 18))
    P("      compare 122 + H(p) = %d ; H(p) = %d ; frac part of Lambda_p = %.12f"
      % (122 + Hp, Hp, Lam_p - floor(Lam_p)))
    rec[name] = {"p": int(d["p"]), "H": int(Hp), "delta": str(dl), "n_star": str(n),
                 "x": str(x), "resolvent": str(resolv(x, lp)), "F_n": str(Fn),
                 "A2_n": str(A2_n), "s": str(s_l), "one_minus_3u": str(1 - 3 / x),
                 "Lambda_ch10_shape": str(Lam_p)}

# Chapter 10 curvature in the nu coordinate for comparison
def A10_2(nu, ls, shift_lin):
    x = exp(nu)
    return x + sum((l * x) / (x - l)**2 for l in ls)   # d^2/dnu^2 of e^nu - shift*nu - logdetK

A10_2v = A10_2(nu_s, lam, RF(137))
P("  Chapter 10 at 167: A_10''(nu*) = z* + sum_a lam x/(x-lam)^2 = %s" % S(A10_2v, 18))
P("  in the n = nu/log phi coordinate: A_10''(n*) = (log phi)^2 * A_10''(nu*) = %.18f"
  % (logphi**2 * A10_2v))
rec["A10_second_derivative_nu"] = str(A10_2v)

# ------------------------------------------------------- (7) the Laplace form
P()
P("(7) exp(Gamma_eff) = z^122 e^-z det(zI - B)")
coeffs = Pz.list()
tot = sum(QQ(coeffs[k]) * factorial(122 + k) for k in range(len(coeffs)))
P("  det(zI-B) = sum_k c_k z^k, deg = %d" % (len(coeffs) - 1))
P("  int_0^inf z^122 e^-z det(zI-B) dz = sum_k c_k Gamma(123+k)")
P("  value / Gamma(123) = %s" % (tot / factorial(122)))
P("  log10(value)       = %s" % S(float(log(RF(tot), 10)), 12))
P("  Gaussian check: exp(Gamma_eff(z*)) * sqrt(2 pi / |Gamma''|) = %.12e"
  % float(exp(gam(zs122, RF(122))) * sqrt(2 * RF.pi() / abs(gam2(zs122, RF(122))))))
P("  exact integral                              = %.12e" % float(RF(tot)))
P("  ratio saddle/exact = %.12f"
  % float(exp(gam(zs122, RF(122))) * sqrt(2 * RF.pi() / abs(gam2(zs122, RF(122)))) / RF(tot)))
rec["laplace_exact_over_Gamma123"] = str(tot / factorial(122))

os.makedirs("_out", exist_ok=True)
open("_out/153_gamma_eff_is_the_banach_potential.txt", "w").write("\n".join(lines) + "\n")
json.dump(rec, open("_out/153_gamma_eff_is_the_banach_potential.json", "w"), indent=1)
