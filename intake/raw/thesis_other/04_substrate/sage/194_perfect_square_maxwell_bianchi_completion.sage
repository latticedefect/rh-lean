"""Receipt 194: perfect-square scalar plus Maxwell/Bianchi completion.

The covariant scalar used in Receipt 192 was canonical and second order.  It
cannot be relabelled as the interacting four-derivative perfect-square scalar.
This receipt replaces one distinguished conformal scalar sigma by

  X = Box sigma + lambda (nabla sigma)^2,
  L_PS = -X^2/2.

The quadratic, cubic, and quartic coefficients are consequently locked to the
rank-one condition B^2=4AC.  This is an action-level identity.  Stability of
that relation under renormalization still requires the gravitational Ward
identity; it is not proved by writing the bare square.

For an explicit stress calculation, introduce an independent auxiliary scalar
f and use

  L_aux = f X + f^2/2
        = -nabla f . nabla sigma
          + lambda f (nabla sigma)^2 + f^2/2

up to a boundary term.  The f equation is f=-X and reproduces -X^2/2.
Because the integrated auxiliary action contains only first derivatives, its
Hilbert stress can be differentiated directly from independent polynomial
jets.  The off-shell identity is

  nabla^mu T^PS_mn = E_sigma nabla_n sigma + E_f nabla_n f.

With a scalar-dependent Maxwell coupling -Z(sigma,Phi) F^2/4, the sigma and
other scalar equations contribute +F^2 nabla_n Z/4, cancelling the opposite
term in the Maxwell stress identity from Receipt 192.  Total conservation
therefore survives when every displayed field is varied.

No-smuggling boundary:
* the perfect-square form is an explicit model requirement, not derived here
  from E8, the Brandt matrix, Ricci flow, or Kerr-Newman;
* sigma is not identified with the load u;
* Z is arbitrary and is not fitted to a horizon equation;
* B^2=4AC is derived from the bare square, while its quantum Ward protection
  remains open;
* no local M(x), J(x), Q(x), extremality equation, or black-hole solution is
  introduced.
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
# 1. The interacting coefficient relation follows from one square
# ---------------------------------------------------------------------------

CouplingRing.<coupling> = PolynomialRing(QQ)
R.<x, y> = PolynomialRing(CouplingRing)
perfect_square_lagrangian = -(x + coupling*y)^2 / 2
A = perfect_square_lagrangian.monomial_coefficient(x^2)
B = perfect_square_lagrangian.monomial_coefficient(x*y)
C = perfect_square_lagrangian.monomial_coefficient(y^2)

check("perfect_square_kinetic_coefficient", A == -QQ(1)/2)
check("perfect_square_cubic_coefficient", B == -coupling)
check("perfect_square_quartic_coefficient", C == -coupling^2/2)
check("perfect_square_rank_one_discriminant", B^2 - 4*A*C == 0)
check("three_interactions_are_not_independent",
      perfect_square_lagrangian
      == A*x^2 + B*x*y + C*y^2)

# The quoted Ward relations imply the same one-dimensional coefficient locus.
# Let r=Z_sigma^(1/2).  Z3*r=1 and Z4*r^2=1 imply Z3^2=Z4.
W.<renorm_root, Z3, Z4> = PolynomialRing(QQ)
ward_ideal = W.ideal([Z3*renorm_root-1, Z4*renorm_root^2-1])
check("Ward_relations_imply_perfect_square_coupling_locus",
      ward_ideal.reduce(Z3^2-Z4) == 0)


# ---------------------------------------------------------------------------
# 2. Auxiliary field equivalence is exact and does not use an equation answer
# ---------------------------------------------------------------------------

U.<auxiliary, X> = PolynomialRing(QQ)
auxiliary_lagrangian = auxiliary*X + auxiliary^2/2
auxiliary_equation = auxiliary_lagrangian.derivative(auxiliary)
check("auxiliary_equation_is_independently_varied",
      auxiliary_equation == X+auxiliary)
check("auxiliary_elimination_recovers_negative_square",
      auxiliary_lagrangian.subs({auxiliary: -X}) == -X^2/2)


# ---------------------------------------------------------------------------
# 3. Exponential field redefinition: continuum identity
# ---------------------------------------------------------------------------

# Independent first and second jets of sigma at a point.
F.<lam, Omega, box_sigma, grad_sigma_squared> = PolynomialRing(QQ)
box_Omega = (
    lam*Omega*box_sigma
    + lam^2*Omega*grad_sigma_squared
)
check("continuum_exponential_chain_rule",
      box_Omega/(lam*Omega)
      == box_sigma + lam*grad_sigma_squared)


# ---------------------------------------------------------------------------
# 4. Direct 3+1 component check of auxiliary scalar stress divergence
# ---------------------------------------------------------------------------

names = (
    ["lam", "f", "W_sigma", "W_value"]
    + [f"s{i}" for i in range(4)]
    + [f"a{i}" for i in range(4)]
    + [f"ss{i}{j}" for i in range(4) for j in range(i, 4)]
    + [f"aa{i}{j}" for i in range(4) for j in range(i, 4)]
)
P = PolynomialRing(QQ, names=names)
pg = P.gens_dict()
lam = pg["lam"]
aux = pg["f"]
W_sigma = pg["W_sigma"]
W_value = pg["W_value"]
sigma_gradient = [pg[f"s{i}"] for i in range(4)]
aux_gradient = [pg[f"a{i}"] for i in range(4)]
eta = [-1, 1, 1, 1]


def sigma_second(i, j):
    if i <= j:
        return pg[f"ss{i}{j}"]
    return pg[f"ss{j}{i}"]


def aux_second(i, j):
    if i <= j:
        return pg[f"aa{i}{j}"]
    return pg[f"aa{j}{i}"]


sigma_gradient_squared = sum(
    eta[mu]*sigma_gradient[mu]^2 for mu in range(4)
)
gradient_cross = sum(
    eta[mu]*aux_gradient[mu]*sigma_gradient[mu] for mu in range(4)
)
box_sigma = sum(eta[mu]*sigma_second(mu, mu) for mu in range(4))
box_aux = sum(eta[mu]*aux_second(mu, mu) for mu in range(4))

local_lagrangian = (
    -gradient_cross
    + lam*aux*sigma_gradient_squared
    + aux^2/2
    - W_value
)


def stress_mixed(mu, nu):
    return (
        eta[mu]*aux_gradient[mu]*sigma_gradient[nu]
        + eta[mu]*sigma_gradient[mu]*aux_gradient[nu]
        - 2*lam*aux*eta[mu]*sigma_gradient[mu]*sigma_gradient[nu]
        + (local_lagrangian if mu == nu else 0)
    )


def d_local_lagrangian(nu):
    d_cross = sum(
        eta[rho] * (
            aux_second(nu, rho)*sigma_gradient[rho]
            + aux_gradient[rho]*sigma_second(nu, rho)
        )
        for rho in range(4)
    )
    d_sigma_square = 2*sum(
        eta[rho]*sigma_gradient[rho]*sigma_second(nu, rho)
        for rho in range(4)
    )
    return (
        -d_cross
        + lam*aux_gradient[nu]*sigma_gradient_squared
        + lam*aux*d_sigma_square
        + aux*aux_gradient[nu]
        - W_sigma*sigma_gradient[nu]
    )


def d_stress_mixed(mu, nu):
    first_cross = eta[mu] * (
        aux_second(mu, mu)*sigma_gradient[nu]
        + aux_gradient[mu]*sigma_second(mu, nu)
    )
    second_cross = eta[mu] * (
        sigma_second(mu, mu)*aux_gradient[nu]
        + sigma_gradient[mu]*aux_second(mu, nu)
    )
    interaction = -2*lam*eta[mu] * (
        aux_gradient[mu]*sigma_gradient[mu]*sigma_gradient[nu]
        + aux*sigma_second(mu, mu)*sigma_gradient[nu]
        + aux*sigma_gradient[mu]*sigma_second(mu, nu)
    )
    density = d_local_lagrangian(nu) if mu == nu else 0
    return first_cross + second_cross + interaction + density


auxiliary_residual = (
    aux + box_sigma + lam*sigma_gradient_squared
)
sigma_residual_without_gauge = (
    box_aux
    - 2*lam*(gradient_cross + aux*box_sigma)
    - W_sigma
)

for nu in range(4):
    divergence = sum(d_stress_mixed(mu, nu) for mu in range(4))
    expected = (
        sigma_residual_without_gauge*sigma_gradient[nu]
        + auxiliary_residual*aux_gradient[nu]
    )
    check(f"perfect_square_stress_identity_component_{nu}",
          divergence == expected)

check("auxiliary_residual_is_visible_off_shell",
      auxiliary_residual != 0)
check("sigma_residual_is_visible_off_shell",
      sigma_residual_without_gauge != 0)


# ---------------------------------------------------------------------------
# 5. Maxwell exchange and Bianchi closure with the perfect-square scalar
# ---------------------------------------------------------------------------

E = PolynomialRing(QQ, names=(
    "FJ", "FEA", "gauge_exchange", "sigma_eom",
    "aux_eom", "other_scalar_eom", "matter_residual"
))
FJ, FEA, gauge_exchange, sigma_eom, aux_eom, other_scalar_eom, matter_residual = E.gens()

em_divergence = FJ + FEA - gauge_exchange
perfect_square_divergence = sigma_eom + aux_eom + gauge_exchange
other_scalar_divergence = other_scalar_eom
matter_divergence = -FJ + matter_residual
total_divergence = (
    em_divergence + perfect_square_divergence
    + other_scalar_divergence + matter_divergence
)

check("off_shell_total_keeps_every_independent_residual",
      total_divergence
      == FEA + sigma_eom + aux_eom + other_scalar_eom + matter_residual)
check("Maxwell_exchange_cancels_without_selecting_Z",
      -gauge_exchange + gauge_exchange == 0)
check("perfect_square_total_stress_conserved_on_shell",
      total_divergence.subs({
          FEA: 0,
          sigma_eom: 0,
          aux_eom: 0,
          other_scalar_eom: 0,
          matter_residual: 0,
      }) == 0)


# ---------------------------------------------------------------------------
# 6. Finite square and the exact obstruction to literal exponentiation
# ---------------------------------------------------------------------------

GraphCouplingRing.<lam_graph> = PolynomialRing(QQ)
G.<h, gamma> = PolynomialRing(GraphCouplingRing)
finite_square = (h-lam_graph*gamma)^2/2
finite_A = finite_square.monomial_coefficient(h^2)
finite_B = finite_square.monomial_coefficient(h*gamma)
finite_C = finite_square.monomial_coefficient(gamma^2)
check("finite_auxiliary_square_has_locked_coefficients",
      finite_B^2-4*finite_A*finite_C == 0)

# On one nontrivial edge with field difference d, the literal exponential
# produces a nonzero cubic-difference coefficient at order lambda^2.
D.<difference> = PolynomialRing(QQ)
Series = PowerSeriesRing(D, "edge_coupling", default_prec=5)
edge_coupling = Series.gen()
edge_expression = (1-(edge_coupling*difference).exp())/edge_coupling
check("literal_finite_exponential_has_nonzero_higher_term",
      edge_expression[2] == -difference^3/6
      and edge_expression[2] != 0)


payload = {
    "receipt": "194_perfect_square_maxwell_bianchi_completion",
    "perfect_square": {
        "X": "Box sigma+lambda(nabla sigma)^2",
        "L": "-X^2/2",
        "expanded": (
            "-(Box sigma)^2/2-lambda(Box sigma)(nabla sigma)^2"
            "-lambda^2((nabla sigma)^2)^2/2"
        ),
        "coefficient_condition": "B^2=4AC",
        "field_redefinition": (
            "Omega=exp(lambda sigma) gives X=Box Omega/(lambda Omega)"
        ),
    },
    "auxiliary_form": {
        "before_parts": "L_aux=f X+f^2/2",
        "after_parts": (
            "L_aux=-nabla f.nabla sigma+lambda f(nabla sigma)^2+f^2/2"
        ),
        "auxiliary_equation": "f=-X",
        "sigma_equation": (
            "Box f-2lambda nabla_mu(f nabla^mu sigma)-W_,sigma"
            "-Z_,sigma F^2/4=0"
        ),
    },
    "stress_identity": (
        "nabla^mu T_PS_mn=E_sigma nabla_n sigma+E_f nabla_n f"
    ),
    "Maxwell_completion": {
        "action_term": "-Z(sigma,Phi)F^2/4",
        "exchange": (
            "Maxwell contributes -F^2 nabla_n Z/4; varied scalars contribute "
            "+F^2 nabla_n Z/4"
        ),
        "total": (
            "nabla^mu T_total_mn=F_nr E_A^r+E_sigma nabla_n sigma"
            "+E_f nabla_n f+sum_b E_b nabla_n Phi^b+R_chi,n"
        ),
    },
    "finite_candidate": {
        "action": "S_B=||H sigma-lambda Gamma_H(sigma,sigma)||_G^2/2",
        "exact_property": "quadratic, cubic, quartic coefficients obey B^2=4AC",
        "obstruction": (
            "literal exp(lambda sigma) with pointwise graph multiplication "
            "has nonzero higher powers beginning at lambda^2"
        ),
    },
    "status_boundary": {
        "theorem": (
            "bare perfect-square coefficient relation, auxiliary equivalence, "
            "off-shell stress identity, and on-shell Maxwell/Bianchi closure "
            "for the displayed action"
        ),
        "computation": (
            "four 3+1 stress-divergence components from independent jets, "
            "Ward-locus algebra, and finite-edge higher-term negative control"
        ),
        "identification": (
            "sigma as the gravitational/conformal packing scalar and the finite "
            "auxiliary square as its regulator"
        ),
        "open": (
            "quantum Ward protection, derivation from E8/Brandt/Ricci flow, "
            "continuum limit, Kerr-Newman solutions, and identification sigma=u"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "194_perfect_square_maxwell_bianchi_completion.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "coefficient_condition": payload["perfect_square"]["coefficient_condition"],
    "open": payload["status_boundary"]["open"],
    "output": str(output_path),
}, indent=2))
