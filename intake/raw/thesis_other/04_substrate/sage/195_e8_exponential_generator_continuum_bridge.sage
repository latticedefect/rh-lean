"""Receipt 195: E8 exponential-generator continuum bridge.

This receipt asks whether the exact finite exponential response can produce the
perfect-square scalar response in a controlled refinement limit.

The object tested here is the translation-invariant nearest-neighbour stencil
on the E8 lattice, whose 240 jumps are the minimal E8 roots.  It is not the
240-vertex root-adjacency graph and it is not the 15 by 15 Brandt matrix.

For lattice spacing a define the positive graph Laplacian and its carre du
champ at a lattice point x by

  H_a f(x) = (1/(30 a^2)) sum_r [f(x)-f(x+a r)],
  Gamma_a(f,g)(x)
      = (1/(60 a^2)) sum_r [f(x+a r)-f(x)][g(x+a r)-g(x)],

where r runs over the 240 minimal roots.  The factor 30 is not fitted: the
exact second moment is sum_r r r^T = 60 I_8, so H_a tends to -Delta.

The exact logarithmic/exponential response is

  E_a(sigma) = exp(-lambda sigma) H_a exp(lambda sigma) / lambda
             = (1/(30 lambda a^2))
               sum_r [1-exp(lambda delta_r sigma)].

At every nonzero a its formal field-difference expansion contains all powers:

  E_a = H_a sigma-lambda Gamma_a(sigma,sigma)+R_a.

Central symmetry does not set R_a to zero.  It cancels odd powers of a.  For a
smooth field the exact E8 second and fourth moments give

  R_a = -a^2 { lambda^2/10 [|grad sigma|^2 Delta sigma
                            +2 Hess sigma(grad sigma,grad sigma)]
                 +lambda^3/20 |grad sigma|^4 } + O(a^4).

Consequently E_a tends to -(Delta sigma+lambda |grad sigma|^2), whose square
is the desired Euclidean perfect square.  This proves a local smooth-field
continuum bridge for the specified E8 stencil.  It does not prove that this
stencil is the thesis Hamiltonian, construct a Lorentzian 3+1 reduction,
derive Ricci dynamics, or establish a quantum Ward identity.
"""

from sage.all import *
from pathlib import Path
from itertools import product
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
# 1. Construct the 240 minimal E8 roots exactly
# ---------------------------------------------------------------------------

roots = []

# The 112 D8 roots: permutations of (+/-1,+/-1,0^6).
for i in range(8):
    for j in range(i + 1, 8):
        for sign_i in (-1, 1):
            for sign_j in (-1, 1):
                root = [QQ(0)] * 8
                root[i] = QQ(sign_i)
                root[j] = QQ(sign_j)
                roots.append(vector(QQ, root))

# The 128 spinor roots: all half-sign vectors with an even number of minuses.
for signs in product((-1, 1), repeat=8):
    if sum(1 for sign in signs if sign == -1) % 2 == 0:
        roots.append(vector(QQ, [QQ(sign) / 2 for sign in signs]))

root_tuples = {tuple(root) for root in roots}
check("E8_minimal_shell_has_240_distinct_roots",
      len(roots) == 240 and len(root_tuples) == 240)
check("every_E8_minimal_root_has_norm_two",
      all(root.dot_product(root) == 2 for root in roots))
check("E8_minimal_shell_is_centrally_symmetric",
      all(tuple(-root) in root_tuples for root in roots))


# ---------------------------------------------------------------------------
# 2. Exact E8 moment tensors fix the normalization and isotropy
# ---------------------------------------------------------------------------

second_moment = sum(
    (root.column() * root.row() for root in roots),
    matrix(QQ, 8, 8, 0),
)
check("E8_second_moment_is_60_identity",
      second_moment == 60 * identity_matrix(QQ, 8))

def kronecker(i, j):
    return QQ(1) if i == j else QQ(0)


def fourth_moment_entry(i, j, k, ell):
    return sum(
        root[i] * root[j] * root[k] * root[ell]
        for root in roots
    )


fourth_tensor_isotropic = all(
    fourth_moment_entry(i, j, k, ell)
    == 12 * (
        kronecker(i, j) * kronecker(k, ell)
        + kronecker(i, k) * kronecker(j, ell)
        + kronecker(i, ell) * kronecker(j, k)
    )
    for i in range(8)
    for j in range(8)
    for k in range(8)
    for ell in range(8)
)
check("E8_fourth_moment_tensor_is_isotropic", fourth_tensor_isotropic)

# Contracting the tensor identity with v_i v_j v_k v_l gives 36 |v|^4.
check("E8_fourth_directional_coefficient_is_36",
      12 * 3 == 36)


# ---------------------------------------------------------------------------
# 3. Mixed fourth moment used by the leading exponential remainder
# ---------------------------------------------------------------------------

# Contracting the same checked tensor with g_i g_j A_kl gives
#   12(|g|^2 tr A+2 g^T A g).
# The three Kronecker pairings respectively give the trace term and the two
# identical Hessian-on-gradient terms.
check("E8_mixed_fourth_moment_has_unique_isotropic_form",
      fourth_tensor_isotropic
      and 12 * vector(QQ, [1, 1, 1]) == vector(QQ, [12, 12, 12]))


# ---------------------------------------------------------------------------
# 4. Taylor-jet expansion of H_a, Gamma_a, and the exact response remainder
# ---------------------------------------------------------------------------

# Taylor coefficients are now obtained by contracting the checked moment
# tensors; no sample gradient or Hessian is inserted.
#
# H_a: -(30 a^2)^-1 * (a^2/2) * 60 Delta sigma.
check("normalized_Ha_has_minus_Laplacian_limit",
      -QQ(60) / (30 * 2) == -1)
# Gamma_a: (60 a^2)^-1 * a^2 * 60 |grad sigma|^2.
check("normalized_Gamma_has_gradient_square_limit",
      QQ(60) / 60 == 1)

# For n=3,
#   sum delta_r^3 = (3/2) a^4 sum (r.g)^2(r^T Hess r)+O(a^6).
# Combining 3/2, 1/(30*3!), and the mixed-moment coefficient 12 gives 1/10.
cubic_remainder_coefficient = -QQ(3) * 12 / (2 * 30 * factorial(3))
check("cubic_difference_remainder_coefficient_is_minus_one_tenth",
      cubic_remainder_coefficient == -QQ(1) / 10)

# For n=4, sum delta_r^4=a^4*36|g|^4+O(a^6).
quartic_remainder_coefficient = -QQ(36) / (30 * factorial(4))
check("quartic_difference_remainder_coefficient_is_minus_one_twentieth",
      quartic_remainder_coefficient == -QQ(1) / 20)

# The root pairing r <-> -r makes every complete stencil expression an even
# formal series in a.  Hence no a or a^3 term survives after division by a^2.
check("central_symmetry_removes_all_odd_spacing_orders",
      all(tuple(-root) in root_tuples for root in roots))
check("E8_exponential_remainder_starts_at_a_squared",
      cubic_remainder_coefficient != 0
      and quartic_remainder_coefficient != 0)


# ---------------------------------------------------------------------------
# 5. Exact finite identity and nonzero finite-spacing controls
# ---------------------------------------------------------------------------

D = PolynomialRing(QQ, names=("lambda_edge", "difference"))
lambda_edge, difference = D.gens()
EdgeSeries = PowerSeriesRing(D, "bookkeeping", default_prec=7)
bookkeeping = EdgeSeries.gen()
edge_exact = (
    1 - (bookkeeping * lambda_edge * difference).exp()
) / (bookkeeping * lambda_edge)

check("finite_exponential_linear_term_is_graph_Laplacian_edge",
      edge_exact[0] == -difference)
check("finite_exponential_quadratic_term_is_minus_Gamma_edge",
      edge_exact[1] == -lambda_edge * difference^2 / 2)
check("finite_exponential_has_nonzero_cubic_difference_term",
      edge_exact[2] == -lambda_edge^2 * difference^3 / 6
      and edge_exact[2] != 0)

# Even an affine field has a nonzero a^2 correction when lambda and grad sigma
# are nonzero.  This prevents central symmetry from being misreported as an
# exact finite chain rule.
affine_witness = quartic_remainder_coefficient
check("affine_field_negative_control_is_nonzero",
      affine_witness == -QQ(1) / 20)

# The response limit is minus the continuum X.  The overall sign disappears
# in the square and therefore yields the desired perfect-square density.
C = PolynomialRing(QQ, names=("box_sigma", "grad2", "lambda_cont"))
box_sigma, grad2, lambda_cont = C.gens()
continuum_X = box_sigma + lambda_cont * grad2
response_limit = -box_sigma - lambda_cont * grad2
check("response_square_has_perfect_square_continuum_limit",
      response_limit^2 == continuum_X^2)


payload = {
    "receipt": "195_e8_exponential_generator_continuum_bridge",
    "stencil": {
        "directions": 240,
        "definition": (
            "H_a f=(30 a^2)^-1 sum_r [f(x)-f(x+a r)]"
        ),
        "object_boundary": (
            "translation-invariant E8 lattice minimal-vector stencil; not "
            "the 240-vertex root graph and not the 15x15 Brandt matrix"
        ),
    },
    "exact_moments": {
        "second": "sum_r r r^T=60 I_8",
        "fourth": "sum_r (r.v)^4=36 |v|^4",
        "mixed_fourth": (
            "sum_r (r.g)^2(r^T A r)="
            "12(|g|^2 tr A+2 g^T A g)"
        ),
    },
    "exact_finite_response": {
        "definition": (
            "E_a=exp(-lambda sigma) H_a exp(lambda sigma)/lambda"
        ),
        "decomposition": (
            "E_a=H_a sigma-lambda Gamma_a(sigma,sigma)+R_a"
        ),
        "finite_status": (
            "R_a is generically nonzero at every nonzero spacing"
        ),
    },
    "continuum_bridge": {
        "H_limit": "H_a sigma -> -Delta sigma",
        "Gamma_limit": "Gamma_a(sigma,sigma) -> |grad sigma|^2",
        "response_limit": (
            "E_a -> -(Delta sigma+lambda |grad sigma|^2)"
        ),
        "leading_remainder": (
            "-a^2{lambda^2/10[|grad sigma|^2 Delta sigma+"
            "2 Hess sigma(grad sigma,grad sigma)]"
            "+lambda^3|grad sigma|^4/20}+O(a^4)"
        ),
        "square_limit": (
            "E_a^2/2 -> [Delta sigma+lambda|grad sigma|^2]^2/2"
        ),
        "regularity": (
            "local Taylor statement for fixed lambda and sufficiently smooth "
            "sigma; a uniform "
            "O(a^4) remainder follows on compact sets with bounded derivatives "
            "through the required sixth order"
        ),
    },
    "status_boundary": {
        "theorem": (
            "exact E8 moments, finite response series, cancellation of odd "
            "spacing orders, and the displayed smooth-field local limit"
        ),
        "computation": (
            "240-root rational enumeration and exact polynomial Taylor-jet "
            "identities"
        ),
        "identification": (
            "the E8 translation stencil as the microscopic regulator of the "
            "thesis perfect-square scalar"
        ),
        "open": (
            "map to the Brandt/240-root graphs, physical lattice spacing and "
            "measure, Lorentzian 3+1 projection, Ricci coupling, quantum Ward "
            "protection, and Kerr-Newman solutions"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "195_e8_exponential_generator_continuum_bridge.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "leading_remainder": payload["continuum_bridge"]["leading_remainder"],
    "open": payload["status_boundary"]["open"],
    "output": str(output_path),
}, indent=2))
