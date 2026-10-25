"""Conditional finite-floor matter action and shear diagnostic, 2026-09-08.

This does not derive a Brandt-to-cosmology action.  It tests the minimal
generally covariant local field that produces the assumed negative stiff term,
and the Bianchi-I shear obstruction to the finite-volume free-boundary
condition.  The script prints JSON and does not write files.
"""

import json
import sympy as sp


checks = {}


def check(name, condition):
    checks[name] = bool(condition)
    if not checks[name]:
        raise AssertionError(name)


def zero(name, expression):
    check(name, sp.simplify(expression) == 0)


a, C, M, Rr, S, Lambda = sp.symbols(
    "a C M R_r S Lambda", positive=True
)
Q, qdot, lapse = sp.symbols("Q qdot lapse", real=True, nonzero=True)
t = sp.symbols("t", real=True)
kappa, hbar_c, n0 = sp.symbols("kappa hbar_c n_0", positive=True)

# Existing effective isotropic model.
F_iso = C * (M / a**3 + Rr / a**4 - S / a**6) + Lambda / 3
balance = M * a**3 + Rr * a**2 + Lambda * a**6 / (3 * C)
zero("isotropic_floor_balance", (F_iso * a**6 / C).subs(S, balance))
dotH_iso = a * sp.diff(F_iso, a) / 2
expected_dotH = 3 * C * M / (2 * a**3) + C * Rr / a**4 + Lambda
zero(
    "isotropic_positive_acceleration_formula",
    dotH_iso.subs(S, balance) - expected_dotH,
)

# The ECKS spin-fluid coefficient quoted in the canonical Poplawski source:
# s^2=(hbar*c*n)^2/8 and rho_spin=p_spin=-kappa*s^2/4, with n=n0/a^3.
spin_density_sq = (hbar_c * n0 / a**3)**2 / 8
rho_spin = -kappa * spin_density_sq / 4
p_spin = rho_spin
S_ecks = kappa * (hbar_c * n0)**2 / 32
zero("ecks_negative_stiff_density", rho_spin + S_ecks / a**6)
zero("ecks_effective_w_one", p_spin - rho_spin)
zero("ecks_source_coefficient", S_ecks - kappa * (hbar_c * n0)**2 / 32)

# Conditional microscopic candidate:
# S_chi = -(epsilon/2) integral sqrt(-g) (d chi)^2, epsilon=-1.
# In homogeneous lapse-one minisuperspace L_chi=-a^3 chi_dot^2/2.
L_phantom = -a**3 * qdot**2 / (2 * lapse)
p_chi = sp.diff(L_phantom, qdot)
hamiltonian_density = sp.simplify((p_chi * qdot - L_phantom) * lapse / a**3)
zero("phantom_canonical_momentum", p_chi + a**3 * qdot / lapse)
zero("phantom_energy_density", hamiltonian_density + qdot**2 / 2)
zero("shift_charge_solution", (a**3 * qdot).subs(qdot, Q / a**3) - Q)
source_from_charge = Q**2 / 2
zero(
    "negative_stiff_source_coefficient",
    hamiltonian_density.subs({qdot: Q / a**3, lapse: 1})
    + source_from_charge / a**6,
)
zero("fully_free_scalar_boundary_kills_charge", source_from_charge.subs(Q, 0))
check("phantom_kinetic_hessian_negative", sp.diff(L_phantom.subs(lapse, 1), qdot, 2) == -a**3)

# Gravitational canonical momentum density at finite volume.
H, shear = sp.symbols("H shear", real=True)
K = sp.diag(H + shear, H - shear, H)
Pi = a**3 * (K - sp.trace(K) * sp.eye(3))
Pi_norm2 = sp.expand(sp.trace(Pi.T * Pi))
zero("boundary_momentum_norm", Pi_norm2 - a**6 * (12 * H**2 + 2 * shear**2))
zero("zero_mean_expansion_not_zero_momentum", Pi_norm2.subs(H, 0) - 2 * a**6 * shear**2)
zero("isotropic_turning_point_zero_momentum", Pi_norm2.subs({H: 0, shear: 0}))

# Bianchi-I mean-volume constraint.  Sigma2 := a^6 sigma^2, where
# sigma^2=(1/2)sigma_ij sigma^ij.  With no anisotropic stress Sigma2 is constant.
Sigma2 = sp.symbols("Sigma2", positive=True)
F_aniso = F_iso + Sigma2 / (3 * a**6)
effective_source = S - Sigma2 / (3 * C)
aniso_balance = balance + Sigma2 / (3 * C)
zero("anisotropic_floor_balance", (F_aniso * a**6 / C).subs(S, aniso_balance))
dotH_aniso = a * sp.diff(F_aniso, a) / 2
zero(
    "anisotropic_positive_acceleration_formula",
    dotH_aniso.subs(S, aniso_balance) - expected_dotH,
)
zero(
    "shear_to_negative_stiff_ratio_constant",
    sp.diff((Sigma2 / (3 * a**6)) / (C * S / a**6), a),
)

# Exact dust solution with shear, D=C*S-Sigma2/3.
D = C * S - Sigma2 / 3
V = D / (C * M) + sp.Rational(9, 4) * C * M * t**2
H_volume = sp.diff(V, t) / (3 * V)
zero(
    "dust_shear_exact_solution",
    H_volume**2 - (C * M / V - D / V**2),
)
zero("dust_shear_floor_volume", V.subs(t, 0) - effective_source / M)
zero(
    "dust_shear_bounce_acceleration",
    sp.diff(H_volume, t).subs(t, 0) - 3 * C**2 * M**2 / (2 * D),
)

# For diag(s,-s,0), shear^2=s^2 and s=Sigma/a^3.  The traceless
# boundary-momentum norm is 2*Sigma^2, independent of the floor radius.
Sigma = sp.symbols("Sigma", nonzero=True, real=True)
zero(
    "conserved_shear_boundary_obstruction",
    (2 * a**6 * shear**2).subs(shear, Sigma / a**3) - 2 * Sigma**2,
)

samples = []
for ratio in [sp.Rational(0), sp.Rational(1, 10), sp.Rational(1, 2),
              sp.Rational(9, 10), sp.Rational(1), sp.Rational(11, 10)]:
    # C=M=S=1 and Sigma2=3*ratio, so ratio=(shear term)/(negative stiff term).
    if ratio < 1:
        v_min = 1 - ratio
        acceleration = sp.Rational(3, 2) / (1 - ratio)
        status = "mean-volume bounce; free boundary only when ratio=0"
    else:
        v_min = None
        acceleration = None
        status = "no positive finite floor from the a^-6 competition"
    samples.append({
        "shear_ratio": str(ratio),
        "V_min": None if v_min is None else str(v_min),
        "dotH_min": None if acceleration is None else str(acceleration),
        "Pi_TF_norm_squared": str(6 * ratio),
        "status": status,
    })

print(json.dumps({
    "calculation": "finite_floor_free_boundary_scalar_shear_diagnostic",
    "checks_passed": sum(checks.values()),
    "checks_total": len(checks),
    "checks": checks,
    "derived": {
        "source_action_in_corpus": "Einstein-Cartan plus Dirac; torsion is algebraic and yields an effective axial-axial interaction",
        "ecks_spin_average": "s^2=(hbar*c*n)^2/8 with n=n0/a^3",
        "ecks_effective_density_pressure": "rho_spin=p_spin=-kappa*(hbar*c*n0)^2/(32 a^6)",
        "ecks_source_coefficient": "S_ECKS=kappa*(hbar*c*n0)^2/32",
        "conditional_action": "S_chi=+(1/2) integral sqrt(-g) (d chi)^2 (wrong-sign scalar in mostly-plus signature)",
        "shift_charge": "a^3 chi_dot=Q",
        "effective_density": "rho_chi=-Q^2/(2 a^6)",
        "source_coefficient": "S=Q^2/2",
        "scalar_boundary_momentum": "p_chi=-Q (orientation changes only the sign)",
        "fully_free_scalar_boundary": "p_chi=0 implies Q=0 implies S=0",
        "anisotropic_bounce_condition": "C*S>Sigma2/3, equivalently 8*pi*G*S>Sigma2",
        "anisotropic_effective_source": "S_eff=S-Sigma2/(3C)",
        "metric_boundary_condition": "H=0 and sigma_i_j=0 at finite nonzero volume",
        "shear_scaling": "sigma^2=Sigma2/a^6, the same scaling as the negative stiff term",
    },
    "dust_shear_samples_C_M_S_1": samples,
    "scope": {
        "theorem_grade": "symbolic identities for the explicitly postulated Einstein plus wrong-sign scalar model",
        "conditional": "the corpus contains the cited ECKS-Dirac action, but the thesis does not derive n0 or couple it to the Brandt operator; the scalar is only a background surrogate",
        "stability": "the negative kinetic Hessian is a ghost warning, not a unitarity result",
        "selection": "local Neumann data can make a chosen one-sided cut stationary but do not forbid the smooth continuation",
    },
}, indent=2))

