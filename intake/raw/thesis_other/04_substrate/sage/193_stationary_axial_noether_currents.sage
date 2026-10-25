"""Receipt 193: stationary/axial Noether currents without a local J(x).

Receipt 192 closes covariant stress conservation for the Maxwell--phase
effective action.  Angular momentum is not then introduced as another scalar.
Instead, if the solved spacetime possesses a Killing vector k^mu, the current

  j_k^mu = T^{mu}{}_{nu} k^nu

obeys

  nabla_mu j_k^mu
    = (nabla_mu T^{mu}{}_{nu}) k^nu
      + T^{mu nu} nabla_mu k_nu.

The second term vanishes because T is symmetric and the derivative of a
Killing vector is antisymmetric.  Thus a stationary Killing field xi and an
axial Killing field psi give conserved energy and angular-momentum currents
only after the total stress equation is imposed.

This is the correct local-to-global direction: integrate the currents on a
hypersurface, or use the corresponding asymptotic/Komar boundary charges in
general relativity.  There is no local scalar J(x).  Full Kerr mass and angular
momentum are global gravitational charges and are not derived here.

For constant Omega, k=xi+Omega psi is also Killing.  Its charge is the linear
combination E-Omega J (with the energy-current sign convention below).  Adding
the already derived electric charge gives the stationary grand generator

  G = H - Omega J - Phi Q.

Analytic continuation t=-i beta converts exp(-i t G) to exp(-beta G).  This
relates complex time to rotational/electric chemical potentials only after
H,J,Q and the background symmetries exist; it does not derive beta, Omega,
Phi, a horizon, or the Kerr--Newman extremality equation.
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
# 1. Symmetric stress contracted with a Killing derivative
# ---------------------------------------------------------------------------

stress_names = [f"t{i}{j}" for i in range(4) for j in range(i, 4)]
killing_names = [f"k{i}{j}" for i in range(4) for j in range(i + 1, 4)]
R = PolynomialRing(QQ, names=stress_names + killing_names)
rg = R.gens_dict()


def stress(i, j):
    if i <= j:
        return rg[f"t{i}{j}"]
    return rg[f"t{j}{i}"]


def killing_derivative(i, j):
    if i == j:
        return R.zero()
    if i < j:
        return rg[f"k{i}{j}"]
    return -rg[f"k{j}{i}"]


stress_killing_contraction = sum(
    stress(i, j) * killing_derivative(i, j)
    for i in range(4) for j in range(4)
)
check("symmetric_stress_antisymmetric_Killing_contraction",
      stress_killing_contraction == 0)

# Negative controls: neither symmetry condition can be omitted.  The first
# uses a nonsymmetric rank-two tensor; the second uses a symmetric derivative.
N = PolynomialRing(QQ, names=("a01", "a10", "b01", "b10"))
a01, a10, b01, b10 = N.gens()
check("nonsymmetric_stress_negative_control",
      a01*b01 + a10*b10 != 0)
check("nonKilling_derivative_negative_control",
      a01*b01 + a01*b10 != 0)


# ---------------------------------------------------------------------------
# 2. Off-shell divergence retains the stress-equation residual
# ---------------------------------------------------------------------------

D = PolynomialRing(QQ, names=(
    "e0", "e1", "e2", "e3", "v0", "v1", "v2", "v3"
))
e = D.gens()[:4]
v = D.gens()[4:]
current_divergence = sum(e[nu] * v[nu] for nu in range(4))
check("off_shell_current_divergence_is_visible",
      current_divergence != 0)
check("Killing_current_conserved_only_on_stress_shell",
      current_divergence.subs({item: 0 for item in e}) == 0)


# ---------------------------------------------------------------------------
# 3. Stationary, axial, and horizon-generator combinations
# ---------------------------------------------------------------------------

# Work at the level of the current divergence after the symmetry contraction.
# E_xi and E_psi are contractions of div(T) with the two Killing fields.
C = PolynomialRing(QQ, names=(
    "E_xi", "E_psi", "Omega", "energy_flux", "angular_flux"
))
E_xi, E_psi, Omega, energy_flux, angular_flux = C.gens()

# With energy current e^mu=-T^mu_nu xi^nu and angular current
# ell^mu=T^mu_nu psi^nu, the k=xi+Omega psi current is -e+Omega ell.
horizon_current_flux = -energy_flux + Omega*angular_flux
horizon_current_divergence = E_xi + Omega*E_psi
check("constant_linear_combination_preserves_Killing_current",
      horizon_current_divergence.subs({E_xi: 0, E_psi: 0}) == 0)
check("horizon_current_charge_combination",
      horizon_current_flux == -(energy_flux-Omega*angular_flux))

# A varying Omega would add T^mu_nu psi^nu partial_mu Omega.  Keep this term
# explicit as a negative control: local angular velocity cannot be inserted
# into the Killing generator without an additional equation.
V = PolynomialRing(QQ, names=("axial_current", "grad_Omega"))
axial_current, grad_Omega = V.gens()
varying_Omega_source = axial_current * grad_Omega
check("varying_angular_velocity_is_not_automatically_conserved",
      varying_Omega_source != 0)
check("constant_angular_velocity_removes_extra_source",
      varying_Omega_source.subs({grad_Omega: 0}) == 0)


# ---------------------------------------------------------------------------
# 4. Complex time and chemical potentials: algebra, not a derivation
# ---------------------------------------------------------------------------

K.<Iunit> = QuadraticField(-1)
P = PolynomialRing(K, names=("beta", "H", "J", "Q", "Omega", "Phi"))
beta, H, J, Q, Omega, Phi = P.gens()
grand_generator = H - Omega*J - Phi*Q
complex_time = -Iunit*beta
continued_exponent = -Iunit*complex_time*grand_generator
check("imaginary_time_gives_grand_canonical_exponent",
      continued_exponent == -beta*grand_generator)
check("rotation_and_charge_enter_as_distinct_chemical_terms",
      grand_generator.derivative(J) == -Omega
      and grand_generator.derivative(Q) == -Phi)
check("energy_coefficient_is_not_changed_by_continuation",
      grand_generator.derivative(H) == 1)


payload = {
    "receipt": "193_stationary_axial_noether_currents",
    "inputs": {
        "stress": "symmetric total T_mn from receipt 192",
        "stress_residual": "E_nu=nabla_mu T^mu_nu kept off shell",
        "stationarity": "a Killing field xi^mu, if the solved geometry has one",
        "axisymmetry": "an axial Killing field psi^mu, if the solved geometry has one",
    },
    "currents": {
        "energy": "e^mu=-T^mu_nu xi^nu",
        "angular": "ell^mu=T^mu_nu psi^nu",
        "divergence": (
            "nabla_mu(T^mu_nu k^nu)=E_nu k^nu because symmetric T "
            "contracts to zero with nabla_mu k_nu for Killing k"
        ),
    },
    "charges": {
        "matter_energy": "E[Sigma]=integral_Sigma n_mu e^mu",
        "matter_angular_momentum": "J[Sigma]=integral_Sigma n_mu ell^mu",
        "gravity_boundary": (
            "Full stationary GR charges require ADM/Komar or covariant phase-space "
            "boundary definitions; they are not local scalars"
        ),
        "electric": "Q[S]=(1/4pi) integral_S Z(Phi) *F from receipt 192",
    },
    "stationary_generator": {
        "Killing_combination": "k=xi+Omega psi only for constant Omega",
        "grand_generator": "G=H-Omega J-Phi Q",
        "complex_time": "t=-i beta sends exp(-itG) to exp(-beta G)",
    },
    "no_smuggling_audit": {
        "not_a_local_field": "J is an integrated symmetry charge, not J(x)",
        "symmetry_is_assumption": (
            "xi and psi exist only in stationary/axisymmetric solutions; the action "
            "does not guarantee them"
        ),
        "Omega_is_constant": (
            "Omega must be constant for xi+Omega psi to remain Killing; a varying "
            "Omega produces an explicit extra divergence source"
        ),
        "complex_time": (
            "analytic continuation reorganizes a generator already derived; it does "
            "not create H,J,Q or determine their chemical potentials"
        ),
        "not_derived": (
            "Kerr-Newman solution, equality of these charges with Kerr M,J,Q, "
            "extremality, horizon values Omega_H and Phi_H, or a local load u"
        ),
    },
    "status_boundary": {
        "theorem": (
            "A symmetric conserved stress and a Killing field give a conserved "
            "Noether current; constant linear combinations remain Killing"
        ),
        "computation": (
            "4D symmetry contractions, residual bookkeeping, variable-Omega "
            "negative control, and imaginary-time exponent identity"
        ),
        "identification": (
            "Reading the axial charge as the rotational part of the packing load"
        ),
        "open": (
            "derive stationary axisymmetric solutions, gravitational boundary "
            "charges, Kerr-Newman matching, and the microscopic phase action"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "193_stationary_axial_noether_currents.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "grand_generator": payload["stationary_generator"]["grand_generator"],
    "not_derived": payload["no_smuggling_audit"]["not_derived"],
    "output": str(output_path),
}, indent=2))
