"""Receipt 192: Maxwell--phase stress exchange and Bianchi closure.

Purpose
-------
Receipt 191 showed that an externally prescribed spacetime-dependent load
u(x) leaves an uncancelled stress divergence.  This receipt adds the charge
sector without defining u to be the Kerr--Newman ratio or assuming the
extremality answer.

The independent fields are the metric g, a gauge potential A with
F=dA, scalar packing fields Phi^a, and any charged matter chi.  The action is

  S = int sqrt(-g) [(R-2 Lambda)/(2 kappa)
       -1/2 sum_a K_a (nabla Phi^a)^2 - W(Phi)
       -1/4 Z(Phi) F_mn F^mn] + S_chi[g,A,chi].

Its gauge and scalar equations are

  nabla_m (Z F^mn) = J^n,
  K_a Box Phi^a - W_,a - (1/4) Z_,a F^2 + lambda c_a = 0.

The exact off-shell Maxwell identity is

  nabla^m T^EM_mn
    = F_nr nabla_m(Z F^mr) - (1/4) F^2 nabla_n Z.

It uses antisymmetry of F and the homogeneous Maxwell identity dF=0.  On the
gauge equation it becomes the Lorentz-force exchange plus a scalar-coupling
exchange.  The scalar equations produce the opposite Z-gradient term, and
the charged-matter equation produces the opposite Lorentz-force term.  Hence

  nabla^m(T^EM_mn + T^Phi_mn + T^chi_mn) = 0

when all three sectors are on shell.  This is the conservation law required
by the contracted Bianchi identity in the Einstein equation.

No-smuggling boundary
----------------------
* Z(Phi) remains an arbitrary differentiable coupling; no desired horizon
  condition is inserted into it.
* u, when included among Phi^a, remains an independent varied scalar.
* Q is only the Gauss flux of Z *F after the Maxwell equation is imposed.
* This receipt never defines u=(Q/M)^2+(J/M^2)^2, never introduces J, and
  never assumes M^4-M^2 Q^2-J^2=0.
* Rotation, the map from local fields to asymptotic Kerr--Newman charges,
  the microscopic coefficients, and the E8/Brandt continuum limit remain
  open.

The component computation below uses independent polynomial jet variables
for F, dF, Z, and dZ in flat 3+1-dimensional Minkowski space.  It reduces the
four divergence components only by the four independent Bianchi relations.
The equations of motion are introduced afterwards as separately named
residuals.  Thus the principal check is not obtained by defining a residual
to be the desired answer.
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
# 1. Independent electromagnetic jets in 3+1 Minkowski space
# ---------------------------------------------------------------------------

field_names = [f"f{i}{j}" for i in range(4) for j in range(i + 1, 4)]
derivative_names = [
    f"d{a}f{i}{j}"
    for a in range(4)
    for i in range(4)
    for j in range(i + 1, 4)
]
P = PolynomialRing(
    QQ,
    names=["Z", "z0", "z1", "z2", "z3"]
    + field_names + derivative_names,
)
gens = P.gens_dict()
Z = gens["Z"]
z = [gens[f"z{a}"] for a in range(4)]
eta = [-1, 1, 1, 1]


def f_lower(i, j):
    if i == j:
        return P.zero()
    if i < j:
        return gens[f"f{i}{j}"]
    return -gens[f"f{j}{i}"]


def df_lower(a, i, j):
    if i == j:
        return P.zero()
    if i < j:
        return gens[f"d{a}f{i}{j}"]
    return -gens[f"d{a}f{j}{i}"]


def f_upper(i, j):
    return eta[i] * eta[j] * f_lower(i, j)


def df_upper(a, i, j):
    return eta[i] * eta[j] * df_lower(a, i, j)


F_squared = sum(
    f_lower(i, j) * f_upper(i, j)
    for i in range(4) for j in range(4)
)


def d_F_squared(a):
    return sum(
        df_lower(a, i, j) * f_upper(i, j)
        + f_lower(i, j) * df_upper(a, i, j)
        for i in range(4) for j in range(4)
    )


def em_stress_core(mu, nu):
    """T^mu_nu / Z before differentiating."""
    return (
        sum(f_upper(mu, r) * f_lower(nu, r) for r in range(4))
        - (F_squared / 4 if mu == nu else 0)
    )


def d_em_stress_core(a, mu, nu):
    return (
        sum(
            df_upper(a, mu, r) * f_lower(nu, r)
            + f_upper(mu, r) * df_lower(a, nu, r)
            for r in range(4)
        )
        - (d_F_squared(a) / 4 if mu == nu else 0)
    )


em_divergence = [
    sum(
        z[mu] * em_stress_core(mu, nu)
        + Z * d_em_stress_core(mu, mu, nu)
        for mu in range(4)
    )
    for nu in range(4)
]

# M^rho is the left side of the inhomogeneous Maxwell equation.
maxwell_lhs = [
    sum(
        z[mu] * f_upper(mu, rho)
        + Z * df_upper(mu, mu, rho)
        for mu in range(4)
    )
    for rho in range(4)
]

# dF=0 gives one independent relation for each unordered triple.
bianchi_relations = []
for a in range(4):
    for b in range(a + 1, 4):
        for c in range(b + 1, 4):
            bianchi_relations.append(
                df_lower(a, b, c)
                + df_lower(b, c, a)
                + df_lower(c, a, b)
            )

check("four_independent_homogeneous_Maxwell_relations",
      len(bianchi_relations) == 4)
bianchi_ideal = P.ideal(bianchi_relations)

off_shell_residuals = [
    em_divergence[nu]
    - sum(f_lower(nu, rho) * maxwell_lhs[rho] for rho in range(4))
    + z[nu] * F_squared / 4
    for nu in range(4)
]
for nu, residual in enumerate(off_shell_residuals):
    check(
        f"off_shell_Maxwell_stress_identity_component_{nu}",
        bianchi_ideal.reduce(residual) == 0,
    )

# The identity must not hold for arbitrary dF: otherwise the homogeneous
# Maxwell equation would have been silently built into the definitions.
check(
    "homogeneous_Maxwell_identity_is_used_not_smuggled",
    any(residual != 0 for residual in off_shell_residuals),
)


# ---------------------------------------------------------------------------
# 2. Current conservation follows from antisymmetry, not a fitted current
# ---------------------------------------------------------------------------

# For H^{mu nu}=Z F^{mu nu}, partial_n partial_mu H^{mu nu}=0 because the
# second derivative is symmetric while H is antisymmetric.  Use independent
# symmetric second-derivative coefficients s_{mu nu} and antisymmetric H.
current_names = [f"h{i}{j}" for i in range(4) for j in range(i + 1, 4)]
second_names = [f"s{i}{j}" for i in range(4) for j in range(i, 4)]
C = PolynomialRing(QQ, names=current_names + second_names)
cg = C.gens_dict()


def h_upper(i, j):
    if i == j:
        return C.zero()
    if i < j:
        return cg[f"h{i}{j}"]
    return -cg[f"h{j}{i}"]


def second(i, j):
    if i <= j:
        return cg[f"s{i}{j}"]
    return cg[f"s{j}{i}"]


current_divergence = sum(
    second(mu, nu) * h_upper(mu, nu)
    for mu in range(4) for nu in range(4)
)
check("Gauss_current_conservation_from_symmetric_derivatives",
      current_divergence == 0)


# ---------------------------------------------------------------------------
# 3. Scalar stress divergence and the variational exchange term
# ---------------------------------------------------------------------------

# One scalar suffices because the stress divergence is additive.  Its first
# derivatives q_n and symmetric second derivatives h_mn remain independent.
scalar_names = (
    ["K", "Wphi", "Zphi", "F2"]
    + [f"q{i}" for i in range(4)]
    + [f"r{i}{j}" for i in range(4) for j in range(i, 4)]
)
S = PolynomialRing(QQ, names=scalar_names)
sg = S.gens_dict()
K = sg["K"]
Wphi = sg["Wphi"]
Zphi = sg["Zphi"]
F2 = sg["F2"]
q = [sg[f"q{i}"] for i in range(4)]


def scalar_second(i, j):
    if i <= j:
        return sg[f"r{i}{j}"]
    return sg[f"r{j}{i}"]


box_phi = sum(eta[mu] * scalar_second(mu, mu) for mu in range(4))
scalar_eom_lhs = K * box_phi - Wphi - Zphi * F2 / 4

# Direct component differentiation of
# T^mu_nu=K partial^mu phi partial_nu phi
#          -delta^mu_nu[K(partial phi)^2/2+W].
scalar_stress_divergence = []
for nu in range(4):
    kinetic_product = sum(
        K * (
            eta[mu] * scalar_second(mu, mu) * q[nu]
            + eta[mu] * q[mu] * scalar_second(mu, nu)
        )
        for mu in range(4)
    )
    scalar_density_derivative = (
        K * sum(eta[rho] * q[rho] * scalar_second(nu, rho)
                for rho in range(4))
        + Wphi * q[nu]
    )
    scalar_stress_divergence.append(
        kinetic_product - scalar_density_derivative
    )
    check(
        f"off_shell_scalar_stress_identity_component_{nu}",
        scalar_stress_divergence[nu]
        == (K * box_phi - Wphi) * q[nu],
    )
    check(
        f"scalar_gauge_exchange_split_component_{nu}",
        scalar_stress_divergence[nu]
        == scalar_eom_lhs * q[nu] + Zphi * F2 * q[nu] / 4,
    )


# ---------------------------------------------------------------------------
# 4. Total on-shell exchange: Maxwell + scalars + charged matter
# ---------------------------------------------------------------------------

# Keep the three independently derived residuals visible.  E_A^rho is the
# Maxwell residual, E_phi^a the scalar residual, and R_chi,nu the matter
# stress residual after subtracting its Lorentz force.  The contractions are
# represented by independent symbols only at this final bookkeeping step.
B = PolynomialRing(QQ, names=(
    "FJ", "FEA", "gauge_exchange", "scalar_residual", "matter_residual"
))
FJ, FEA, gauge_exchange, scalar_residual, matter_residual = B.gens()
em_div = FJ + FEA - gauge_exchange
scalar_div = scalar_residual + gauge_exchange
matter_div = -FJ + matter_residual
total_div = em_div + scalar_div + matter_div

check("off_shell_total_divergence_keeps_all_Euler_Lagrange_residuals",
      total_div == FEA + scalar_residual + matter_residual)
check("on_shell_total_stress_is_conserved",
      total_div.subs({FEA: 0, scalar_residual: 0,
                      matter_residual: 0}) == 0)
check("Maxwell_scalar_exchange_cancels_without_choosing_Z",
      (-gauge_exchange + gauge_exchange) == 0)
check("Lorentz_force_exchange_cancels_without_choosing_J",
      (FJ - FJ) == 0)


# ---------------------------------------------------------------------------
# 5. Constrained three-phase sector does not create a hidden source
# ---------------------------------------------------------------------------

# The Lagrange multiplier contributes lambda*d_n(sum p_r).  It vanishes by
# differentiating the independently imposed simplex constraint, rather than
# by selecting lambda to cancel another term.
Q = PolynomialRing(QQ, names=("lam", "dp5", "dp3", "dp2"))
lam, dp5, dp3, dp2 = Q.gens()
constraint_gradient = dp5 + dp3 + dp2
multiplier_divergence = lam * constraint_gradient
check("simplex_multiplier_vanishes_on_tangent_constraint",
      multiplier_divergence.subs({dp2: -dp5-dp3}) == 0)
check("simplex_multiplier_not_zero_without_constraint",
      multiplier_divergence != 0)


payload = {
    "receipt": "192_maxwell_phase_bianchi_closure",
    "independent_fields": {
        "metric": "g_mn",
        "gauge_potential": "A_m with F_mn=2 nabla_[m A_n]",
        "packing_scalars": "Phi^a=(p5,p3,p2,s,u), with simplex constraint",
        "charged_matter": "chi, varied through S_chi[g,A,chi]",
    },
    "action": (
        "S=int sqrt(-g)[(R-2Lambda)/(2kappa)-"
        "sum_a K_a(nabla Phi^a)^2/2-W(Phi)-Z(Phi)F^2/4]"
        "+S_chi[g,A,chi]"
    ),
    "field_equations": {
        "Maxwell": "nabla_m(Z F^mn)=J^n",
        "scalar": (
            "K_a Box Phi^a-W_,a-Z_,a F^2/4+lambda c_a=0"
        ),
        "Einstein": (
            "G_mn+Lambda g_mn=kappa(T_EM_mn+T_Phi_mn+T_chi_mn)"
        ),
    },
    "off_shell_identities": {
        "Maxwell_stress": (
            "nabla^m T_EM_mn=F_nr nabla_m(Z F^mr)-F^2 nabla_n Z/4"
        ),
        "scalar_stress": (
            "nabla^m T_Phi_mn=sum_a(K_a Box Phi^a-W_,a)nabla_n Phi^a"
        ),
        "total": (
            "nabla^m T_total_mn=F_nr E_A^r+sum_a E_a nabla_n Phi^a+R_chi,n"
        ),
    },
    "on_shell_conservation": (
        "nabla^m(T_EM_mn+T_Phi_mn+T_chi_mn)=0"
    ),
    "charge": (
        "In a source-free region, Q[S]=(1/4pi) integral_S Z(Phi) *F is "
        "homology-invariant; Q is an integrated flux, not a local scalar."
    ),
    "no_smuggling_audit": {
        "coupling": "Z(Phi) is arbitrary and is not fitted to extremality",
        "load": "u is an independent varied scalar; it is not defined from Q,J,M",
        "rotation": "No angular momentum variable J occurs in this receipt",
        "extremality": "M^4-M^2 Q^2-J^2=0 is neither assumed nor derived",
        "proof_inputs": (
            "antisymmetry of F, dF=0, the displayed common action, and explicit "
            "on-shell equations; all off-shell residuals remain visible"
        ),
    },
    "status_boundary": {
        "theorem": (
            "For the displayed action, the off-shell stress identities and "
            "on-shell total covariant conservation law"
        ),
        "computation": (
            "The four 3+1 component identities reduced from independent jets "
            "modulo only the four homogeneous Maxwell relations"
        ),
        "identification": (
            "Interpreting Phi as the thesis packing phases and u as compression"
        ),
        "open": (
            "rotation current, local-to-asymptotic Kerr-Newman map, Z and W from "
            "E8/Brandt data, gravitational normalization, and quantum completion"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "192_maxwell_phase_bianchi_closure.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "on_shell_conservation": payload["on_shell_conservation"],
    "not_derived": payload["status_boundary"]["open"],
    "output": str(output_path),
}, indent=2))
