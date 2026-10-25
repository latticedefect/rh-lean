"""Universal two-dimensional golden Hecke swap and the P=251 extension test.

The commutant argument applies to every Hecke tooth because all Hecke
operators commute. The finite JSON census is used to check the represented
golden blocks and displayed first teeth. P=251 tests whether that quadratic
swap extends to an automorphism of its full quartic Hecke field.
"""

from sage.all import *
from pathlib import Path
import json

source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "365_golden_swap_all_prime_algebra.json"
census = json.loads((source.parent / "_out" /
                     "364_strict_golden_brandt_matrix_census.json").read_text())

K = QuadraticField(5, "r")
r = K.gen()
phi = (1+r)/2
delta = phi*phi-2
sigma = K.hom([-r])
delta_conj = sigma(delta)
R = PolynomialRing(QQ, "x")
x = R.gen()
m = x*x+x-1
assert (x-delta)*(x-delta_conj) == m
assert delta+delta_conj == -1 and delta*delta_conj == -1

two_dimensional = []
for row in census["levels"]:
    P = row["level"]
    g = row["golden_dimension"]
    A2 = matrix(QQ, row["actions"]["2"])
    assert A2*A2+A2 == identity_matrix(QQ, g)
    if g != 2:
        continue
    assert A2.charpoly() == m
    I = identity_matrix(QQ, 2)
    span = matrix(QQ, [I.list(), A2.list()]).transpose()
    assert span.rank() == 2
    teeth = {}
    for q, raw in row["actions"].items():
        if q == "2":
            continue
        Aq = matrix(QQ, raw)
        assert Aq*A2 == A2*Aq
        coeff = span.solve_right(vector(QQ, Aq.list()))
        assert Aq == coeff[0]*I+coeff[1]*A2
        teeth[q] = [str(coeff[0]), str(coeff[1])]
    two_dimensional.append({"level": P, "teeth_affine_in_T2": teeth})

row251 = next(row for row in census["levels"] if row["level"] == 251)
T2 = matrix(QQ, row251["actions"]["2"])
T3 = matrix(QQ, row251["actions"]["3"])
assert T3*T3+T3 == identity_matrix(QQ, 4)-T2
f = T3.charpoly()
assert f.is_irreducible()
F = NumberField(f, "a")
a = F.gen()
t2 = 1-a*a-a
assert t2*t2+t2 == 1
autos = F.automorphisms()
assert len(autos) == 2 and not F.is_galois()
assert all(h(t2) == t2 for h in autos)

payload = {
    "magic_wick_gap": str(delta),
    "galois_gap": str(delta_conj),
    "trace": str(delta+delta_conj),
    "norm": str(delta*delta_conj),
    "minimal_polynomial": str(m),
    "two_dimensional_levels": two_dimensional,
    "all_q_statement": "For every commuting rational Hecke Tq on a two-dimensional golden block, Tq=a_q I+b_q T2; Galois sends its eigenvalue pair to the conjugate pair.",
    "level_251": {
        "golden_dimension": int(4),
        "T3_polynomial": str(f),
        "operator_relation": "T3^2+T3=I-T2",
        "full_hecke_field_automorphisms": len(autos),
        "full_hecke_field_is_galois": bool(F.is_galois()),
        "all_full_field_automorphisms_fix_T2": True,
        "consequence": "The nontrivial golden-field swap does not extend to an automorphism of this quartic Hecke field.",
    },
    "boundary": "No cross-level transport, physical Wick realization, same-window Polya limit, or RH proof.",
}
out.write_text(json.dumps(payload, indent=2, default=str) + "\n")
print(json.dumps(payload, indent=2, default=str))
