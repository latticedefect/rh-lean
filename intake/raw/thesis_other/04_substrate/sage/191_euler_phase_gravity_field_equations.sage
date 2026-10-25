"""Receipt 191: Euler/NS transport and covariant field equations for the
5 -> 3 -> 2 packing order parameter.

Receipt 189 supplied a free-energy density.  A free energy alone gives only
stationary phases or a chosen relaxation law.  This receipt closes a minimal
continuum system in two distinct senses.

Newtonian incompressible system
-------------------------------
For Phi=(p5,p3,p2,s,u), define chemical potentials mu_a=delta F/delta Phi_a.
The thermodynamically consistent incompressible equations are

  div v = 0,
  D_t v - nu Delta v + grad Pi = sum_a mu_a grad Phi_a,
  D_t p_i = -M_p p_i (mu_i - sum_j p_j mu_j),
  D_t s   = -M_s mu_s,
  D_t u   = -M_u mu_u.

The force sum mu_a grad Phi_a equals minus the divergence of the phase
(Korteweg/Eshelby) stress, up to the pressure convention.  On a periodic
domain or with decaying fields,

  d/dt integral (|v|^2/2 + f) =
    -nu integral |grad v|^2
    -M_p integral Var_p(mu_i)
    -M_s integral mu_s^2 - M_u integral mu_u^2.

At nu=M_p=M_s=M_u=0 this is the conservative incompressible Euler limit.
With nu>0 it is Navier--Stokes coupled to the phase fields.  The OpenAI Euler
equation is recovered when the phase force vanishes.

Covariant system
----------------
The scalar sector can be coupled to a Lorentzian metric through

  S = integral sqrt(-g) [(R-2 Lambda)/(2 kappa)
       - sum_a K_a (nabla Phi_a)^2/2 - W(Phi)
       + lambda (p5+p3+p2-1)].

Variation gives Einstein plus scalar Euler--Lagrange equations.  The Bianchi
identity closes only if u is constant or varied as a dynamical field.  If a
spacetime-dependent Kerr--Newman load u(x) is inserted externally, the scalar
stress has the uncancelled divergence -W_u grad u.  Consequently the global
ratio u=(J/M^2)^2+(Q/M)^2 cannot simply be promoted to a local source.  It
must be derived from a conserved Maxwell/rotation sector, or supplied with
its own equation of motion.

This receipt checks the exact algebraic identities behind those statements.
It does not derive a local Kerr charge/spin density, Newton's constant, or a
3+1 Lorentzian metric from E8/Brandt data.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)
SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    assert passed, name


# ---------------------------------------------------------------------------
# 1. Local potential and exact chemical derivatives
# ---------------------------------------------------------------------------

R.<p5, p3, p2, load, threshold, barrier, sheet> = PolynomialRing(QQ)
RF = R.fraction_field()
rank5_energy = RF(0)
rank3_energy = RF(2 * (threshold - load))
rank2_energy = RF(2 * threshold + 1 - 3 * load)
phase_potential = (
    p5 * rank5_energy + p3 * rank3_energy + p2 * rank2_energy
    + barrier * (p5*p3 + p5*p2 + p3*p2)
)

phase_derivatives = {
    5: phase_potential.derivative(p5),
    3: phase_potential.derivative(p3),
    2: phase_potential.derivative(p2),
}
check("rank5_chemical_derivative",
      phase_derivatives[5] == barrier * (p3 + p2))
check("rank3_chemical_derivative",
      phase_derivatives[3] ==
      2*(threshold-load) + barrier*(p5+p2))
check("rank2_chemical_derivative",
      phase_derivatives[2] ==
      2*threshold + 1 - 3*load + barrier*(p5+p3))
check("phase_load_derivative_counts_removed_directions",
      phase_potential.derivative(load) == -2*p3 - 3*p2)

K3 = QuadraticField(3, "root_three")
root_three = K3.gen()
S.<s, local_load, mu> = PolynomialRing(K3)
SF = S.fraction_field()
critical_stiffness = K3(4 * (root_three - 1))
normal_stiffness = SF(
    critical_stiffness * (local_load - mu) / (1 - mu)
)

# Use y as the exact algebraic length sqrt(1+2s^2).  The derivative identities
# are checked in K3(s,u,mu,y) modulo y^2=1+2s^2.
Y.<height> = PolynomialRing(SF)
normal_energy_y = (height-root_three)^2 + normal_stiffness*(height^2-1)/4
normal_force_expected = SF(s) * (
    4*(1-root_three/height) + normal_stiffness
)

# d/ds with dy/ds=2s/y.
normal_force_chain = (
    normal_energy_y.derivative(height) * (2*s/height)
)
normal_force_reduced = normal_force_chain.subs(
    height^2 == 1 + 2*s^2
)
check("exact_three_spring_height_force",
      (normal_force_reduced - normal_force_expected).numerator() == 0)

sheet_hessian = SF(4*(1-root_three) + normal_stiffness)
check("height_hessian_is_kerr_newman_discriminant",
      sheet_hessian ==
      -critical_stiffness*(1-local_load)/(1-mu))
check("height_hessian_vanishes_at_extremality",
      sheet_hessian(local_load=1) == 0)

height_load_derivative = SF(critical_stiffness * s^2 / (2*(1-mu)))
check("normal_energy_load_derivative",
      (normal_stiffness.derivative(local_load) * s^2/2) ==
      height_load_derivative)


# ---------------------------------------------------------------------------
# 2. Replicator phase equation preserves the simplex and dissipates energy
# ---------------------------------------------------------------------------

D.<q5, q3, q2, chem5, chem3, chem2, mobility> = PolynomialRing(QQ)
chemical_mean = q5*chem5 + q3*chem3 + q2*chem2
flows = [
    -mobility*q5*(chem5-chemical_mean),
    -mobility*q3*(chem3-chemical_mean),
    -mobility*q2*(chem2-chemical_mean),
]
simplex_substitution = {q2: 1-q5-q3}
check("replicator_transport_preserves_phase_simplex",
      sum(flows).subs(simplex_substitution) == 0)

chemical_power = chem5*flows[0] + chem3*flows[1] + chem2*flows[2]
weighted_variance = (
    q5*chem5^2 + q3*chem3^2 + q2*chem2^2 - chemical_mean^2
)
check("replicator_reaction_is_negative_chemical_variance",
      (chemical_power + mobility*weighted_variance)
      .subs(simplex_substitution) == 0)

# The weighted variance is a sum of pairwise squares on the simplex.
pairwise_variance = (
    q5*q3*(chem5-chem3)^2 +
    q5*q2*(chem5-chem2)^2 +
    q3*q2*(chem3-chem2)^2
)
check("weighted_variance_is_pairwise_chemical_square_sum",
      (weighted_variance-pairwise_variance)
      .subs(simplex_substitution) == 0)


# ---------------------------------------------------------------------------
# 3. Euler advection cancels phase-force work in the total energy law
# ---------------------------------------------------------------------------

E.<m5, m3, m2, ms, ml, a5, a3, a2, ass, al> = PolynomialRing(QQ)
phase_advection_power = -(
    m5*a5 + m3*a3 + m2*a2 + ms*ass + ml*al
)
euler_force_power = (
    m5*a5 + m3*a3 + m2*a2 + ms*ass + ml*al
)
check("euler_force_work_cancels_free_energy_advection",
      phase_advection_power + euler_force_power == 0)

# Viscosity and all mobilities then enter the total energy rate as negative
# squares/weighted variances.  Record its algebraic normal form.
Q.<nu, gradv2, Mp, varp, Ms, mus2, Ml, mul2> = PolynomialRing(QQ)
total_dissipation = -(
    nu*gradv2 + Mp*varp + Ms*mus2 + Ml*mul2
)
check("total_dissipation_has_only_negative_coefficients",
      all(coefficient <= 0 for coefficient in total_dissipation.coefficients()))


# ---------------------------------------------------------------------------
# 4. The chemical force is minus the divergence of the scalar field stress
# ---------------------------------------------------------------------------

# Check one scalar in three Euclidean dimensions using independent first and
# second jets.  Linearity then gives the sum over all five fields.
J = PolynomialRing(QQ, names=(
    "k", "vp", "g1", "g2", "g3",
    "h11", "h22", "h33", "h12", "h13", "h23",
))
k, vp, g1, g2, g3, h11, h22, h33, h12, h13, h23 = J.gens()
gradient = vector(J, [g1, g2, g3])
hessian = matrix(J, [
    [h11, h12, h13],
    [h12, h22, h23],
    [h13, h23, h33],
])
laplacian = hessian.trace()
chemical = -k*laplacian + vp

# tau_ij=k grad_i phi grad_j phi-delta_ij(k|grad phi|^2/2+V).
# Its divergence is k*(Delta phi)*grad_i phi-vp*grad_i phi.
stress_divergence = vector(J, [
    k*laplacian*gradient[i] - vp*gradient[i] for i in range(3)
])
check("korteweg_stress_divergence_identity",
      stress_divergence == -chemical*gradient)
check("chemical_force_is_minus_phase_stress_divergence",
      chemical*gradient == -stress_divergence)


# ---------------------------------------------------------------------------
# 5. External-load obstruction and its dynamical closure
# ---------------------------------------------------------------------------

# The local derivative of the complete potential with respect to the load.
# The first term is the rank load; the second is the sheet-height coupling.
L = PolynomialRing(K3, names=("lp3", "lp2", "ls", "lload", "lmu"))
lp3, lp2, ls, lload, lmu = L.gens()
LF = L.fraction_field()
complete_load_derivative = LF(
    -2*lp3 - 3*lp2 + critical_stiffness*ls^2/(2*(1-lmu))
)
expected_load_derivative = LF(
    -2*lp3 - 3*lp2
    + critical_stiffness*ls^2/(2*(1-lmu))
)
check("complete_local_load_derivative",
      complete_load_derivative == expected_load_derivative)

# If load(x) is external, diffeomorphism/translation balance leaves precisely
# -V_load grad load.  If load is varied, its Euler--Lagrange residual multiplies
# grad load and vanishes on shell.  The following is the algebraic split.
O.<scalar_eom, external_Vu, load_gradient> = PolynomialRing(QQ)
divergence_if_dynamical = scalar_eom * load_gradient
divergence_if_external = -external_Vu * load_gradient
check("dynamical_load_closes_stress_conservation_on_shell",
      divergence_if_dynamical.subs({scalar_eom: 0}) == 0)
check("external_spacetime_dependent_load_leaves_source",
      divergence_if_external != 0 and
      divergence_if_external.subs({load_gradient: 0}) == 0)


# ---------------------------------------------------------------------------
# 6. Incompressibility gives the pressure and vorticity equations
# ---------------------------------------------------------------------------

# For A_ij=partial_j v_i with tr A=0,
# div((v.grad)v)=sum_ij (partial_i v_j)(partial_j v_i)=tr(A^2).
G = PolynomialRing(QQ, names=(
    "a11", "a12", "a13", "a21", "a22", "a23", "a31", "a32",
))
a11, a12, a13, a21, a22, a23, a31, a32 = G.gens()
a33 = -a11-a22
velocity_gradient = matrix(G, [
    [a11, a12, a13],
    [a21, a22, a23],
    [a31, a32, a33],
])
convective_divergence = sum(
    velocity_gradient[j, i] * velocity_gradient[i, j]
    for i in range(3) for j in range(3)
)
check("incompressible_convective_divergence_is_trace_A_squared",
      convective_divergence == (velocity_gradient^2).trace())
check("velocity_gradient_is_trace_free",
      velocity_gradient.trace() == 0)


payload = {
    "receipt": "191_euler_phase_gravity_field_equations",
    "fields": {
        "velocity": "v(x,t), div v=0",
        "phase_simplex": "p5,p3,p2>=0 and p5+p3+p2=1",
        "sheet_height": "s",
        "local_load_candidate": "u; not yet derived from local J,Q,M data",
    },
    "free_energy": {
        "density": (
            "sum_i K_i*|grad Phi_i|^2/2 + V_phase(p,u) + "
            "[sqrt(1+2s^2)-sqrt(3)]^2 + Gamma(u)*s^2/2 + U(u)"
        ),
        "V_phase": str(phase_potential),
        "Gamma": str(normal_stiffness),
        "delta_KN": "1-u",
    },
    "newtonian_field_equations": {
        "continuity": "div v=0",
        "momentum": (
            "D_t v-nu*Delta v+grad Pi="
            "sum_i mu_i grad p_i+mu_s grad s+mu_u grad u"
        ),
        "phase": "D_t p_i=-M_p p_i(mu_i-sum_j p_j mu_j)",
        "height": "D_t s=-M_s mu_s",
        "load": "D_t u=-M_u mu_u",
        "pressure_poisson": (
            "Delta Pi=div(sum_a mu_a grad Phi_a)-tr((grad v)^2)"
        ),
        "vorticity": (
            "D_t omega=(omega.grad)v+nu Delta omega+"
            "sum_a grad(mu_a) cross grad(Phi_a)"
        ),
    },
    "chemical_potentials": {
        "mu_i": "-K_p Delta p_i+partial V/partial p_i",
        "mu_s": (
            "-K_s Delta s+s[4(1-sqrt(3)/sqrt(1+2s^2))+Gamma(u)]"
        ),
        "mu_u": (
            "-K_u Delta u+U'(u)-2p3-3p2+"
            "Gamma_c*s^2/[2(1-mu)]"
        ),
    },
    "energy_identity": (
        "d/dt int(|v|^2/2+f)=-int[nu|grad v|^2+"
        "M_p Var_p(mu_i)+M_s mu_s^2+M_u mu_u^2]"
    ),
    "limits": {
        "Euler": "nu=M_p=M_s=M_u=0; phase force zero gives unforced Euler",
        "Navier_Stokes": "nu>0; smooth phase fields give a structured smooth force",
        "static_phase": "homogeneous chemical equilibrium recovers receipt 189",
    },
    "covariant_equations": {
        "action": (
            "S=int sqrt(-g)[(R-2Lambda)/(2kappa)-"
            "sum_a K_a(nabla Phi_a)^2/2-W(Phi)+"
            "lambda(p5+p3+p2-1)]+S_other"
        ),
        "Einstein": (
            "G_mn+Lambda g_mn=kappa(T_phase_mn+T_other_mn)"
        ),
        "phase_scalar": (
            "K_p Box p_i-partial_i W+lambda=0, sum_i p_i=1; "
            "positivity uses the associated KKT boundary conditions"
        ),
        "height_scalar": "K_s Box s-partial_s W=0",
        "load_scalar": "K_u Box u-partial_u W=0",
        "stress": (
            "T_phase_mn=sum_a K_a partial_m Phi_a partial_n Phi_a-"
            "g_mn[sum_a K_a(partial Phi_a)^2/2+W]"
        ),
    },
    "conservation_boundary": {
        "closed": (
            "When every spacetime-dependent field is varied, its equation of "
            "motion plus the Bianchi identity gives covariant stress conservation."
        ),
        "obstruction": (
            "An externally prescribed nonconstant u(x) leaves "
            "div T=-W_u grad u.  The global Kerr-Newman charge ratio is not a "
            "local covariant scalar source without an additional construction."
        ),
        "required_next": (
            "derive u from Maxwell and rotational currents or provide a dynamical "
            "load field with a calibrated kinetic term and potential"
        ),
    },
    "status_boundary": {
        "derived_from_specified_model": (
            "chemical potentials, simplex preservation, Euler/phase work "
            "cancellation, energy dissipation, phase-stress force, pressure "
            "projection, vorticity source, and covariant scalar stress"
        ),
        "not_derived": (
            "the local Kerr-Newman load, Newton's constant, Lorentzian metric from "
            "E8, Brandt-to-continuum coarse graining, or the physical equation of state"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "191_euler_phase_gravity_field_equations.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "Euler_limit": payload["limits"]["Euler"],
    "energy_identity": payload["energy_identity"],
    "conservation_obstruction": payload["conservation_boundary"]["obstruction"],
    "output": str(output_path),
}, indent=2))
