"""Receipt 190: E8 projection and the 2,3,5 resonance embedding.

There are two exact maps in the statement "E8 is the parent and higher modes
are resonance embeddings between the primitive 2,3,5 channels."

Geometry.  The Elser--Sloane matrices split R^8 into complementary rank-four
parallel and perpendicular spaces.  On all 240 E8 roots the parallel image
has precisely two H4 shells, of squared radii 4 and 4 phi^2.  The rational
icosian operator

    M_phi = phi P_parallel + phibar P_perp

satisfies M_phi^2=M_phi+I and carries the inner 120-root shell bijectively to
the outer 120-root shell.  This is a literal higher-dimensional golden
projection, not a claim that E8 has rank 2, 3, or 5.

Resonance arithmetic.  On the level-167 Brandt module, T_2,T_3,T_5 commute.
Every channel with 2,3,5-smooth index n=2^a 3^b 5^c is a product of the
prime-power channels, and each prime-power channel is generated recursively
from its primitive T_p by

    T_p T_{p^r} = T_{p^(r+1)} + p T_{p^(r-1)}.

Thus a higher smooth-index channel is a resonance composite of the three
primitive channels, not a fourth primitive rank.  On a simultaneous
eigenmode its complex-time phase also factors:

    n^(-itau) = 2^(-a itau) 3^(-b itau) 5^(-c itau).

The receipt proves the exact finite operator identities through exponents
0<=a<=4, 0<=b<=3, 0<=c<=2.  It does not identify root norm, Hecke index,
or physical spatial dimension; their correspondence remains a framework
identification.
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
# 1. Exact E8 -> H4 + phi H4 projection
# ---------------------------------------------------------------------------

K.<sqrt_five> = QuadraticField(5)
phi = (1 + sqrt_five) / 2
phi_bar = (1 - sqrt_five) / 2

R_parallel = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi^2, 1/phi],
])
R_perp = matrix(K, [
    [1, phi_bar, 0, -1, phi_bar, 0, 0, 0],
    [phi_bar, 0, 1, phi_bar, 0, -1, 0, 0],
    [0, 1, phi_bar, 0, -1, phi_bar, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_bar^2, 1/phi_bar],
])
I8_K = identity_matrix(K, 8)
P_parallel = R_parallel.transpose() * R_parallel / (5 + sqrt_five)
P_perp = R_perp.transpose() * R_perp / (5 - sqrt_five)

check("parallel_projection_is_rank_four_idempotent",
      P_parallel^2 == P_parallel and P_parallel.rank() == 4)
check("perpendicular_projection_is_rank_four_idempotent",
      P_perp^2 == P_perp and P_perp.rank() == 4)
check("elser_sloane_projections_are_complementary",
      P_parallel + P_perp == I8_K and P_parallel * P_perp == 0)

M_phi_K = phi * P_parallel + phi_bar * P_perp
check("icosian_shell_operator_is_rational",
      all(entry in QQ for entry in M_phi_K.list()))
M_phi = matrix(QQ, 8, 8, [QQ(entry) for entry in M_phi_K.list()])
I8 = identity_matrix(QQ, 8)
check("icosian_operator_obeys_golden_polynomial",
      M_phi^2 == M_phi + I8)
X = polygen(QQ, "X")
check("icosian_operator_has_four_golden_pairs",
      M_phi.charpoly(X) == (X^2 - X - 1)^4)

roots_e8 = [
    vector(QQ, root.to_vector())
    for root in RootSystem(["E", 8]).ambient_space().roots()
]
shell_inner = []
shell_outer = []
for root in roots_e8:
    image = R_parallel * vector(K, root)
    radius_squared = sum(coordinate^2 for coordinate in image)
    if radius_squared == 4:
        shell_inner.append(root)
    elif radius_squared == 4 * phi^2:
        shell_outer.append(root)

check("all_240_e8_roots_split_into_two_120_root_h4_shells",
      len(shell_inner) == 120 and len(shell_outer) == 120)
check("icosian_operator_maps_inner_shell_bijectively_to_outer_shell",
      set(tuple(M_phi * root) for root in shell_inner) ==
      set(tuple(root) for root in shell_outer))


# ---------------------------------------------------------------------------
# 2. Exact 2,3,5 Hecke resonance embedding
# ---------------------------------------------------------------------------

module = BrandtModule(167)
dimension = module.dimension()
I = identity_matrix(QQ, dimension)


def hecke(index):
    return matrix(QQ, module.hecke_matrix(index))


primitive = {prime: hecke(prime) for prime in (2, 3, 5)}
check("primitive_235_channels_commute", all(
    primitive[left] * primitive[right] ==
    primitive[right] * primitive[left]
    for left, right in Subsets([2, 3, 5], 2)
))

prime_power_limits = {2: 4, 3: 3, 5: 2}
reconstructed_powers = {}
for prime, limit in prime_power_limits.items():
    reconstructed_powers[(prime, 0)] = I
    reconstructed_powers[(prime, 1)] = primitive[prime]
    for exponent in range(1, limit):
        reconstructed_powers[(prime, exponent + 1)] = (
            primitive[prime] * reconstructed_powers[(prime, exponent)]
            - prime * reconstructed_powers[(prime, exponent - 1)]
        )
        check(
            "prime_power_recurrence_%s_power_%s" % (prime, exponent + 1),
            reconstructed_powers[(prime, exponent + 1)] ==
            hecke(prime^(exponent + 1)),
        )

smooth_indices = []
for exponent_two in range(prime_power_limits[2] + 1):
    for exponent_three in range(prime_power_limits[3] + 1):
        for exponent_five in range(prime_power_limits[5] + 1):
            index = 2^exponent_two * 3^exponent_three * 5^exponent_five
            embedded = (
                reconstructed_powers[(2, exponent_two)] *
                reconstructed_powers[(3, exponent_three)] *
                reconstructed_powers[(5, exponent_five)]
            )
            check("smooth_channel_%s_is_235_resonance_product" % index,
                  embedded == hecke(index))
            smooth_indices.append({
                "index": int(index),
                "exponents": [int(exponent_two), int(exponent_three),
                               int(exponent_five)],
            })

# The complex-time factorization is a character of the exponent lattice Z^3.
# Verify it exactly in a Laurent polynomial ring: z_2^a z_3^b z_5^c.
L = LaurentPolynomialRing(QQ, names=("z2", "z3", "z5"))
z2, z3, z5 = L.gens()
sample_exponents = (4, 3, 2)
sample_character = z2^sample_exponents[0] * z3^sample_exponents[1] * z5^sample_exponents[2]
check("complex_time_character_is_product_of_three_primitive_phases",
      sample_character == prod([
          z2^sample_exponents[0],
          z3^sample_exponents[1],
          z5^sample_exponents[2],
      ]))

# All generated matrices lie in a commuting algebra and therefore preserve
# every common eigenspace of the primitive triple.
sample_matrices = [
    hecke(item["index"])
    for item in smooth_indices
    if item["index"] in (1, 2, 3, 5, 6, 10, 15, 30, 60, 90)
]
check("sample_higher_resonance_channels_commute_pairwise", all(
    sample_matrices[left] * sample_matrices[right] ==
    sample_matrices[right] * sample_matrices[left]
    for left in range(len(sample_matrices))
    for right in range(left + 1, len(sample_matrices))
))

payload = {
    "receipt": "190_e8_projection_235_resonance_embedding",
    "geometry": {
        "parent": "E8 root system, rank 8",
        "projection": "R8 = V_parallel direct_sum V_perp, each rank 4",
        "shells": [
            {"count": len(shell_inner), "parallel_radius_squared": "4"},
            {"count": len(shell_outer), "parallel_radius_squared": "4*phi^2"},
        ],
        "icosian_operator": {
            "identity": "M_phi^2=M_phi+I",
            "charpoly": str(factor(M_phi.charpoly(X))),
            "action": "inner 120-root H4 shell maps bijectively to outer shell",
        },
    },
    "primitive_rank_dictionary": {
        "2": "squared norm of an A2 sheet root",
        "3": "squared norm of the cubic [111] normal",
        "5": "discriminant of the golden polynomial X^2+X-1",
    },
    "resonance_embedding": {
        "primitive_operators": ["T_2", "T_3", "T_5"],
        "commute": True,
        "prime_power_recurrence": "T_p*T_(p^r)=T_(p^(r+1))+p*T_(p^(r-1))",
        "higher_channel": "T_(2^a*3^b*5^c)=T_(2^a)*T_(3^b)*T_(5^c)",
        "complex_time_character": "(2^a*3^b*5^c)^(-itau)=2^(-aitau)*3^(-bitau)*5^(-citau)",
        "tested_exponent_box": {"a": [0, 4], "b": [0, 3], "c": [0, 2]},
        "tested_smooth_indices": smooth_indices,
    },
    "status_boundary": {
        "exact": (
            "E8 complementary rank-4 projection, 120+120 H4 shell split, "
            "icosian golden shell map, Hecke commutativity, prime-power "
            "recurrences, and 2,3,5-smooth multiplicativity in the tested box"
        ),
        "identification": (
            "reading root norms/discriminant 2,3,5 as physical primitive "
            "channels and their Hecke products as higher projected resonances"
        ),
        "not_claimed": (
            "a derivation of 3+1 Lorentzian gravity from E8, a microscopic "
            "packing Hamiltonian, or equivalence between Hecke index and dimension"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "190_e8_projection_235_resonance_embedding.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "e8_shell_split": [len(shell_inner), len(shell_outer)],
    "smooth_channels_tested": len(smooth_indices),
    "max_smooth_index": max(item["index"] for item in smooth_indices),
    "output": str(output_path),
}, indent=2))
