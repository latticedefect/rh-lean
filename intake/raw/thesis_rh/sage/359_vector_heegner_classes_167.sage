"""Exact Du--Yang vector-valued Heegner classes for the signed 167 packet.

For negative fundamental discriminants D split at 167, solve
b^2 = D (mod 4*167).  The class b mod 2*167 determines a dual-lattice
coset with Q(w) = |D|/(4*167), retaining the two oriented b choices.
Reads the signed Kohnen coefficients from receipt 110.  This checks only
indexing and lattice arithmetic, not the arithmetic Chow projection.
"""

from sage.all import *
from pathlib import Path
import json

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
thesis = source.parents[2]
coeff_path = thesis / "11_qm_brandt_arithmetic" / "sage" / "_out" / "110_kohnen_coefficients_are_the_heegner_multipliers.json"
data = json.loads(coeff_path.read_text())
Kgold = QuadraticField(5, "s")
phi = (1 + Kgold.gen()) / 2
P = 167
ds = [-15, -20, -40, -104]

def wmat(a, b, c):
    return matrix(QQ, [[QQ(b) / (2 * P), -QQ(a) / P],
                       [QQ(c), -QQ(b) / (2 * P)]])

def quadratic(w):
    return P * w.det()

def pairing(w, ell):
    return quadratic(w + ell) - quadratic(w) - quadratic(ell)

lattice_basis = [wmat(1, 0, 0), wmat(0, 2 * P, 0), wmat(0, 0, 1)]
fricke = matrix(QQ, [[0, -1], [P, 0]])
rows = []
for D in ds:
    assert QuadraticField(D).discriminant() == D
    assert kronecker(D, P) == 1
    roots = [b for b in range(2 * P) if (b * b - D) % (4 * P) == 0]
    assert len(roots) == 2 and roots[0] + roots[1] == 2 * P
    b = roots[0]
    c = ZZ((b * b - D) // (4 * P))
    w = wmat(1, b, c)
    form = BinaryQF([1, b, P * c])
    assert form.discriminant() == D
    assert gcd([1, b, P * c]) == 1
    n = QQ(-D) / (4 * P)
    assert quadratic(w) == n
    assert -4 * P * quadratic(w) == D
    assert all(pairing(w, ell) in ZZ for ell in lattice_basis)
    assert n + QQ(b * b) / (4 * P) in ZZ
    reflected = fricke * w * fricke.inverse()
    assert reflected == wmat(c, -b, 1)
    assert (-b) % (2 * P) == roots[1]
    coeff = Kgold(sage_eval(data["c_0_to_400"][abs(D)], locals={"y": phi}))
    rows.append({
        "D": int(D),
        "split_symbol": int(kronecker(D, P)),
        "b_classes_mod_334": [int(x) for x in roots],
        "a": 1,
        "b": int(b),
        "c": int(c),
        "primitive_binary_form_a_b_Pc": [1, int(b), int(P * c)],
        "vector_matrix": [[str(w[i, j]) for j in range(2)] for i in range(2)],
        "Q_index_n": str(n),
        "dual_pairings_with_L_basis": [str(pairing(w, ell)) for ell in lattice_basis],
        "fricke_transformed_a_b_c": [int(c), int(-b), 1],
        "signed_kohnen_coefficient": str(coeff),
    })

by_D = {row["D"]: row for row in rows}
assert by_D[-15]["b_classes_mod_334"] == [73, 261]
assert by_D[-20]["b_classes_mod_334"] == [100, 234]
assert (by_D[-15]["c"], by_D[-20]["c"]) == (8, 15)
c15 = Kgold(sage_eval(data["c_0_to_400"][15], locals={"y": phi}))
c20 = Kgold(sage_eval(data["c_0_to_400"][20], locals={"y": phi}))
assert c15 * c20 == -phi

result = {
    "level": P,
    "rows": rows,
    "signed_pair_D": [-15, -20],
    "signed_cross_multiplier_at_kohnen_phi": str(c15 * c20),
    "scope": "The dual-lattice cosets and indices are exact; matching their arithmetic theta divisor classes to the signed Kohnen/Heegner projections remains to be shown.",
}
out = source.parent / "_out" / "359_vector_heegner_classes_167.json"
out.write_text(json.dumps(result, indent=2, default=str) + "\n")
print(json.dumps(result, indent=2, default=str))
