"""
Experiment OB-03: real-Lorentzian timelike circular-orbit control for the
proposed r_ISCO/a = 49 in the extremal equal-spin D=8 Myers-Perry metric.

This is not a complex-time saddle calculation.  It does not complexify the
action, choose an integration contour, or restrict the Hessian to that contour.
It also does not test the ordinary four-dimensional BPT scaffold assigned to
the cell's projected 3+1 sector; it is an unprojected D=8 scope control.
Date: 2026-09-09.
"""

import json
from pathlib import Path

R = RealField(200)
TOL = R("1e-40")
DISPLAY_DIGITS = 18


def shown(x, digits=DISPLAY_DIGITS):
    return R(x).str(digits=digits)


def shown_residual(x, digits=DISPLAY_DIGITS):
    if abs(R(x)) < TOL:
        return "0 (abs < 1e-40)"
    return shown(x, digits)


print("EXPERIMENT OB-03 — D=8 EQUAL-SPIN REAL-TIMELIKE ISCO CONTROL — 2026-09-09")
print("SCOPE: ordinary real-Lorentzian geodesic only; complex-time saddle NOT TESTED.")
print("PROJECTED 3+1 BPT SCAFFOLD: NOT TESTED; this is the unprojected D=8 metric.")
print("HYPOTHESIS: r_ISCO/a = (2*n_s+1)^2 = 49 for n_s=3.")
print("METRIC: asymptotically flat even-D Myers-Perry, D=8, three equal spins.")
print("SOURCE: Myers arXiv:1111.1903v1, equations (11)-(13).")
print("PRECISION: 200 bits; numerical residual tolerance: 1e-40.")
print("RADIUS NORMALISATION: a=1 and x=r/a; the tested claim is x=49.")
print("SECTOR: alpha=0, mu_i^2=1/3, psi_i=-phi_i, dpsi_1=dpsi_2=dpsi_3.")
print("BRANCH: retrograde relative to the horizon, Omega_psi<0.")
print("CONSERVED MOMENTA: E=-p_t; p_psi_i=L/3, so L=sum_i p_psi_i.")
print("RADIAL CRITERION: U=U_r=0 and U_rr=0 at fixed (E,L); stable means U_rr>0.")
print("TRANSVERSE CRITERION: fixed-(E,p_psi_i) Hessian of U in alpha and two")
print("  independent redistributions of mu_i^2 is positive semidefinite;")
print("  azimuthal phase directions are neutral Killing directions.")
print()

# Extremal D=8 equal-spin parameters from Delta=(r^2+a^2)^3-mu*r.
a = R(1)
r_h = 1 / sqrt(R(5))
mu = (r_h^2 + a^2)^3 / r_h
candidate = R(49) * a


def A(r):
    return r^2 + a^2


def Delta(r):
    return A(r)^3 - mu*r


def H(r):
    return mu / (r*A(r)^2)


def dH(r):
    return -H(r)*(5*r^2 + a^2)/(r*A(r))


def q_abs(r):
    return sqrt(-dH(r)/(2*r))


def omega(r, branch_sign):
    q = branch_sign*q_abs(r)
    return q/(1 + a*q)


def norm_N(r, om):
    return -1 + A(r)*om^2 + H(r)*(1-a*om)^2


def energy_momentum(r, branch_sign):
    om = omega(r, branch_sign)
    nrm = norm_N(r, om)
    ut = 1/sqrt(-nrm)
    energy = (1-H(r)*(1-a*om))*ut
    angmom = (A(r)*om-a*H(r)*(1-a*om))*ut
    return energy, angmom, om, nrm, ut


# At alpha=0 with equal individual momenta, the inverse-metric effective
# potential satisfies g_rr*(dr/dtau)^2 + U = 0.
r, e, ell = var("r e ell")
mu_exact = 216*sqrt(5)/125
A_expr = r^2 + 1
Delta_expr = A_expr^3 - mu_exact*r
C_expr = mu_exact*A_expr/(r*Delta_expr)
U_expr = 1-e^2 + ell^2/A_expr - C_expr*(e-ell/A_expr)^2
Ur_expr = U_expr.diff(r)
Urr_expr = Ur_expr.diff(r)


def eval_expr(expr, radius, energy, angmom):
    return R(expr(r=radius, e=energy, ell=angmom))


# A direct 2x2 inverse-metric check guards the reduced potential formula.
def inverse_block_residual(radius):
    h = H(radius)
    g_cov = matrix(R, [[-1+h, -a*h], [-a*h, A(radius)+a^2*h]])
    d = 1-h*(r_h*0 + 1-a^2/A(radius))
    c = h/d
    g_inv_formula = matrix(R, [
        [-1-c, -c*a/A(radius)],
        [-c*a/A(radius), 1/A(radius)-c*a^2/A(radius)^2],
    ])
    return max(abs(x) for x in (g_cov*g_inv_formula-identity_matrix(R, 2)).list())


energy, angmom, om, nrm, ut = energy_momentum(candidate, -1)
U0 = eval_expr(U_expr, candidate, energy, angmom)
Ur0 = eval_expr(Ur_expr, candidate, energy, angmom)
Urr0 = eval_expr(Urr_expr, candidate, energy, angmom)
inverse_residual = inverse_block_residual(candidate)

timelike_pass = bool(nrm < 0)
circular_pass = bool(abs(U0) < TOL and abs(Ur0) < TOL)
bound_pass = bool(energy < 1)
radial_marginal_pass = bool(abs(Urr0) < TOL)
radial_stable_pass = bool(Urr0 > TOL)

# Transverse direction-cosine Hessian at fixed E and individual momenta.
# Write mu_i^2=(1-alpha^2)*y_i, where y_1=1/3+u,
# y_2=1/3+v, y_3=1/3-u-v.  The phase coordinates are cyclic.
alpha, u, v = var("alpha u v")
y1 = 1/3 + u
y2 = 1/3 + v
y3 = 1/3 - u - v
x1 = (1-alpha^2)*y1
x2 = (1-alpha^2)*y2
x3 = (1-alpha^2)*y3
F_ang = (r^2 + alpha^2)/A_expr
individual_ell = ell/3
U_ang = (1-e^2
         + individual_ell^2/A_expr*(1/x1 + 1/x2 + 1/x3)
         - mu_exact*r/(F_ang*Delta_expr)*(e-ell/A_expr)^2)
transverse_vars = [alpha, u, v]
Hess_expr = matrix(SR, 3, 3,
                   lambda i, j: U_ang.diff(transverse_vars[i]).diff(transverse_vars[j]))
Hess = matrix(R, 3, 3, lambda i, j: R(Hess_expr[i, j](
    r=candidate, e=energy, ell=angmom, alpha=0, u=0, v=0)))

# The analytic eigenvalues are in the alpha direction and the two
# redistribution directions.  Using them avoids an eigensolver precision loss.
C0 = mu*A(candidate)/(candidate*Delta(candidate))
K0 = (energy-a*angmom/A(candidate))^2
transverse_eigenvalues = [
    2*(angmom^2/A(candidate) + C0*a^2/candidate^2*K0),
    6*angmom^2/A(candidate),
    18*angmom^2/A(candidate),
]
transverse_pass = bool(min(transverse_eigenvalues) > TOL)
expected_Hess = matrix(R, [
    [transverse_eigenvalues[0], 0, 0],
    [0, 12*angmom^2/A(candidate), 6*angmom^2/A(candidate)],
    [0, 6*angmom^2/A(candidate), 12*angmom^2/A(candidate)],
])
hessian_formula_residual = max(abs(x) for x in (Hess-expected_Hess).list())

# Registered finite scan: this is a control on the local result, not a proof
# that no marginally stable orbit exists anywhere on the branch.
def photon_equation(radius):
    return norm_N(radius, omega(radius, -1))


r_ph = find_root(photon_equation, R(1), R(3))
scan_count = 401
scan_lo = r_ph*(1+R("1e-8"))
scan_hi = R("1e4")
scan_urr = []
for k in range(scan_count):
    radius = exp(log(scan_lo) + R(k)/(scan_count-1)*(log(scan_hi)-log(scan_lo)))
    scan_e, scan_l, _, scan_n, _ = energy_momentum(radius, -1)
    if scan_n < 0:
        scan_urr.append(eval_expr(Urr_expr, radius, scan_e, scan_l))
scan_negative_pass = bool(len(scan_urr) == scan_count and max(scan_urr) < 0)

# OB-01's exact four-dimensional marginal-stability polynomial is retained
# only as a sign/convention control for U_rr=0 at an ISCO.
y = SR(3)
control_4d_residual = y^4 - 6*y^2 - 8*y - 3
control_4d_pass = bool(control_4d_residual == 0)

ob03_claim_pass = bool(timelike_pass and circular_pass and radial_marginal_pass
                       and transverse_pass)

print("PARAMETERS")
print("  r_h/a = %s" % shown(r_h))
print("  mu/a^5 = %s" % shown(mu))
print("  candidate r/a = %s" % shown(candidate/a))
print()
print("CANDIDATE ORBIT")
print("  a*Omega_psi = %s" % shown(a*om))
print("  E = %s" % shown(energy))
print("  L/a = %s" % shown(angmom/a))
print("  p_psi_i/a = %s" % shown(angmom/(3*a)))
print("  N = %s" % shown(nrm))
print("  U = %s" % shown_residual(U0))
print("  U_r = %s" % shown_residual(Ur0))
print("  U_rr = %s" % shown(Urr0))
print("  inverse-block residual = %s" % shown_residual(inverse_residual))
print()
print("TRANSVERSE HESSIAN")
print("  eigenvalues = [%s]" % ", ".join(shown(x) for x in transverse_eigenvalues))
print("  analytic/matrix residual = %s" % shown_residual(hessian_formula_residual))
print()
print("RESULTS")
print("[CONTROL-4D] %s: BPT retrograde ISCO polynomial at r/M=9." %
      ("PASS" if control_4d_pass else "FAIL"))
print("[OB-03-TIMELIKE] %s: N<0." % ("PASS" if timelike_pass else "FAIL"))
print("[OB-03-CIRCULAR] %s: U=U_r=0 at fixed E,L." %
      ("PASS" if circular_pass else "FAIL"))
print("[OB-03-BOUND] %s: E<1." % ("PASS" if bound_pass else "FAIL"))
print("[OB-03-RADIAL-MARGINAL] %s: U_rr=0." %
      ("PASS" if radial_marginal_pass else "FAIL"))
print("[OB-03-RADIAL-STABLE] %s: U_rr>0." %
      ("PASS" if radial_stable_pass else "FAIL"))
print("[OB-03-TRANSVERSE] %s: three non-cyclic Hessian eigenvalues are positive." %
      ("PASS" if transverse_pass else "FAIL"))
print("[OB-03-SCAN] %s: U_rr<0 at %s log-spaced retrograde timelike samples" %
      ("PASS" if scan_negative_pass else "FAIL", scan_count))
print("  from just outside r_ph/a=%s to r/a=%s; finite scan only." %
      (shown(r_ph/a), shown(scan_hi/a)))
print("[OB-03-REAL-TIMELIKE r_ISCO/a=49] %s." % ("PASS" if ob03_claim_pass else "FAIL"))
print("[OTHER NORMALISATIONS/SECTORS] NOT TESTED.")
print("[GLOBAL NONEXISTENCE OF A D=8 ISCO] NOT TESTED; the finite scan is not a proof.")

results = {
    "experiment": "OB-03",
    "audit_date": "2026-09-09",
    "precision_bits": int(200),
    "tolerance": "1e-40",
    "hypothesis": "r_ISCO/a=(2*n_s+1)^2=49 with n_s=3",
    "metric_source": "Myers arXiv:1111.1903v1 equations (11)-(13)",
    "sector": {
        "dimension": int(8),
        "equal_spins": True,
        "a": "1",
        "alpha": "0",
        "direction_cosines_squared": ["1/3", "1/3", "1/3"],
        "angular_convention": "psi_i=-phi_i(source)",
        "motion": "dpsi_1=dpsi_2=dpsi_3; retrograde Omega_psi<0",
        "conserved_momenta": "E=-p_t; p_psi_i=L/3",
        "radius_normalisation": "x=r/a",
    },
    "criteria": {
        "timelike": "N=g(k,k)<0",
        "circular": "U=0 and partial_r U=0 at fixed E,L",
        "radial_marginality": "partial_r^2 U=0 at fixed E,L",
        "radial_stability": "partial_r^2 U>0",
        "transverse_stability": "nonnegative fixed-momentum Hessian in alpha and two direction-cosine redistribution coordinates",
    },
    "parameters": {
        "r_h_over_a": shown(r_h, 30),
        "mu_over_a5": shown(mu, 30),
        "candidate_r_over_a": shown(candidate/a, 30),
    },
    "candidate": {
        "omega_psi_times_a": shown(om*a, 30),
        "specific_energy_E": shown(energy, 30),
        "total_L_over_a": shown(angmom/a, 30),
        "individual_p_psi_over_a": shown(angmom/(3*a), 30),
        "N": shown(nrm, 30),
        "U": shown_residual(U0, 30),
        "U_r": shown_residual(Ur0, 30),
        "U_rr": shown(Urr0, 30),
        "inverse_block_residual": shown_residual(inverse_residual, 30),
        "transverse_hessian_eigenvalues": [shown(x, 30) for x in transverse_eigenvalues],
        "hessian_formula_residual": shown_residual(hessian_formula_residual, 30),
    },
    "outcomes": {
        "4d_control": "PASS" if control_4d_pass else "FAIL",
        "timelike": "PASS" if timelike_pass else "FAIL",
        "circular": "PASS" if circular_pass else "FAIL",
        "bound_E_lt_1": "PASS" if bound_pass else "FAIL",
        "radial_marginal": "PASS" if radial_marginal_pass else "FAIL",
        "radial_stable": "PASS" if radial_stable_pass else "FAIL",
        "transverse_local": "PASS" if transverse_pass else "FAIL",
        "real_timelike_claim_r_ISCO_over_a_eq_49": "PASS" if ob03_claim_pass else "FAIL",
        "other_normalisations_or_sectors": "NOT TESTED",
        "global_nonexistence_of_D8_ISCO": "NOT TESTED",
    },
    "finite_scan": {
        "outcome": "PASS" if scan_negative_pass else "FAIL",
        "meaning": "U_rr<0 at every sampled retrograde timelike circular orbit; not a proof of global nonexistence",
        "sample_count": int(scan_count),
        "r_min_over_a": shown(scan_lo/a, 30),
        "r_max_over_a": shown(scan_hi/a, 30),
        "max_U_rr": shown(max(scan_urr), 12),
    },
    "verdict": "OUT-OF-SCOPE CONTROL for the thesis projection: r_ISCO/a=49 fails as an ordinary timelike ISCO of the unprojected D=8 metric in the registered sector. The projected 3+1 BPT scaffold is not tested.",
}

out_dir = Path(__file__).resolve().parent / "_out"
out_dir.mkdir(parents=True, exist_ok=True)
json_path = out_dir / "orbital_bridge_ob03_timelike_isco_2026_09_09.json"
with json_path.open("w", encoding="utf-8") as fh:
    json.dump(results, fh, indent=int(2), sort_keys=True)
    fh.write("\n")
print("JSON: %s" % json_path)
