"""Exact level-167 signed Kohnen coefficients on the golden Brandt eigenline.

Reads receipt 110, checks its coefficients against the actual T_2,T_3,T_5,T_7
eigenpacket, and records signed cross-discriminant Eichler pairings.  This is
a finite arithmetic calculation; the Brandt norm is not a Neron--Tate height.
"""

from sage.all import *
from pathlib import Path
import json

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
root = source.parents[2]
receipt = root / "11_qm_brandt_arithmetic" / "sage" / "_out" / "110_kohnen_coefficients_are_the_heegner_multipliers.json"
out = source.parent / "_out" / "355_signed_heegner_brandt_packet.json"

data = json.loads(receipt.read_text())
K = QuadraticField(5, "s")
s = K.gen()
phi = (1 + s) / 2
phi_conj = 1 - phi
conj = K.hom([-s])
discriminants = [-15, -20, -23, -35, -40, -43]
coeff = {D: K(sage_eval(data["c_0_to_400"][abs(D)], locals={"y": phi}))
         for D in discriminants}
assert coeff == {-15: -phi, -20: 1, -23: 1, -35: -1,
                 -40: phi, -43: 1 - phi}
assert all(kronecker(D, 167) == 1 for D in discriminants)

B = BrandtModule(167)
H = B.dimension()
identity = identity_matrix(K, H)
T = {n: B.hecke_matrix(n).change_ring(K) for n in [2, 3, 4, 5, 7, 167]}
assert T[4] == T[2] * T[2] - 2 * identity
golden = (T[2] * T[2] + T[2] - identity).right_kernel()
assert golden.dimension() == 2
for v in golden.basis():
    assert T[3] * v == (-T[2] - identity) * v
    assert T[5] * v == -v
    assert T[7] * v == (T[2] - 2 * identity) * v
    assert T[167] * v == -v
weights = [QQ(w) for w in B.monodromy_weights()]
metric = diagonal_matrix(K, [1 / w for w in weights])

expected = {2: phi - 1, 3: -phi, 5: -1, 7: phi - 3}
lines = {}
for label, conjugate in [("kohnen_phi", False),
                         ("kohnen_conjugate", True)]:
    eigen = {q: (conj(value) if conjugate else value)
             for q, value in expected.items()}
    space = (T[2] - eigen[2] * identity).right_kernel()
    assert space.dimension() == 1
    v = space.basis()[0]
    observed = {}
    pivot = next(i for i in range(H) if v[i] != 0)
    for q, value in eigen.items():
        observed[q] = (T[q] * v)[pivot] / v[pivot]
        assert T[q] * v == observed[q] * v
    assert observed == eigen
    norm = v * metric * v
    assert norm.n(100) > 0
    signed = {D: (conj(c) if conjugate else c)
              for D, c in coeff.items()}
    pair = {(D, E): signed[D] * signed[E] * norm
            for D in discriminants for E in discriminants}
    assert pair[(-15, -20)] / pair[(-20, -20)] == signed[-15]
    assert pair[(-15, -15)] / pair[(-20, -20)] == signed[-15] ** 2
    expected_height_ratio = phi ** 2 if not conjugate else phi_conj ** 2
    assert signed[-15] ** 2 == expected_height_ratio
    coherent_pair = (signed[-15] + signed[-20]) ** 2
    unsigned_pair = (abs(signed[-15].n(100)) + abs(signed[-20].n(100))) ** 2
    lines[label] = {
        "eigenvalues": {str(q): str(x) for q, x in eigen.items()},
        "brandt_norm_reference": str(norm),
        "signed_coefficients": {str(D): str(x) for D, x in signed.items()},
        "cross_minus15_minus20_over_reference": str(pair[(-15, -20)] / pair[(-20, -20)]),
        "norm_minus15_over_reference": str(pair[(-15, -15)] / pair[(-20, -20)]),
        "height_ratio_column_in_letter": "conjugate place" if not conjugate else "matter place",
        "coherent_minus15_plus_minus20_norm_over_reference": str(coherent_pair),
        "absolute_coefficient_pair_norm_over_reference_approx": str(unsigned_pair),
    }

twists = {str(D): {str(q): int(kronecker(D, q)) for q in [2, 3, 5, 7]}
          for D in discriminants}
result = {
    "level": 167,
    "dimension": int(H),
    "discriminants": discriminants,
    "split_at_level": True,
    "prime_power_T4": "T2^2-2I",
    "lines": lines,
    "golden_affine_laws": ["T3=-T2-I", "T5=-I", "T7=T2-2I"],
    "brandt_endpoint_T167_on_golden": -1,
    "quadratic_characters_at_q_2_3_5_7": twists,
    "interpretation_boundary": "Brandt norm ratios follow from multiplying one eigenvector by the signed Kohnen coefficients; identifying that vector and its scale with actual Heegner heights is not checked here.",
}
out.write_text(json.dumps(result, indent=2, default=str) + "\n")
print(json.dumps(result, indent=2, default=str))
