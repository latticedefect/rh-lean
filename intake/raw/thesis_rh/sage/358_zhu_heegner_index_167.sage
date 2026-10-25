"""Exact arithmetic indices for the signed Heegner pair in Zhu's cycles.

For a CM point (E, pi:E->E') of level 167 and a trace-zero CM endomorphism
beta, j=pi beta satisfies Zhu's orthogonality and has degree
t=167*Norm(beta).  This script checks the discriminants, norms, splitting,
indices, and signed Kohnen coefficient pair.  The isogeny identity is proved
algebraically in the accompanying bridge note; no arithmetic Chow-class
identity is asserted by this finite receipt.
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

rows = []
for D in ds:
    K = QuadraticField(D, "r")
    beta = K.gen() / 2 if D % 4 == 0 else K.gen()
    assert beta.trace() == 0
    assert beta.is_integral()
    assert K.discriminant() == D
    assert kronecker(D, P) == 1
    norm = ZZ(beta.norm())
    expected_norm = abs(D) if D % 4 == 1 else abs(D) // 4
    assert norm == expected_norm
    t = P * norm
    conductor_factor = 2 * P if D % 4 == 1 else P
    assert 4 * P * t == abs(D) * conductor_factor ** 2
    c = Kgold(sage_eval(data["c_0_to_400"][abs(D)], locals={"y": phi}))
    rows.append({
        "D": int(D),
        "split_symbol_D_over_167": int(kronecker(D, P)),
        "trace_zero_beta": str(beta),
        "norm_beta": int(norm),
        "zhu_special_cycle_index_t": int(t),
        "order_discriminant_minus_4Pt": int(-4 * P * t),
        "conductor_factor_relative_to_D": int(conductor_factor),
        "signed_kohnen_coefficient": str(c),
    })

by_D = {row["D"]: row for row in rows}
t15, t20 = by_D[-15]["zhu_special_cycle_index_t"], by_D[-20]["zhu_special_cycle_index_t"]
assert t15 == 2505 and t20 == 835
assert not ZZ(t15 * t20).is_square()
assert QQ(t15 * t20) / P ** 2 == 75
c15 = Kgold(sage_eval(data["c_0_to_400"][15], locals={"y": phi}))
c20 = Kgold(sage_eval(data["c_0_to_400"][20], locals={"y": phi}))
assert c15 * c20 == -phi

result = {
    "level": P,
    "rows": rows,
    "signed_pair": {
        "D": [-15, -20],
        "Zhu_indices": [int(t15), int(t20)],
        "index_product_over_167_squared": 75,
        "index_product_is_square": False,
        "signed_cross_multiplier_at_kohnen_phi": str(c15 * c20),
    },
    "scope": "j=pi beta gives an incidence with Zhu Z(t); equality with a primitive signed Heegner divisor or its arithmetic Chow class is not established.",
}
out = source.parent / "_out" / "358_zhu_heegner_index_167.json"
out.write_text(json.dumps(result, indent=2, default=str) + "\n")
print(json.dumps(result, indent=2, default=str))
