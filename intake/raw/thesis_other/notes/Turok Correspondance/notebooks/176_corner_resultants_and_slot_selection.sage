from sage.all import *
from itertools import permutations, combinations
from pathlib import Path
import json

output_directory = Path(__file__).resolve().parent / "_out"
output_directory.mkdir(exist_ok=True)
lines = []
receipt = {}
ring = PolynomialRing(QQ, "variable")
variable = ring.gen()


def report(label, value):
    lines.append(f"{label}: {value}")
    print(lines[-1], flush=True)


def function_values(polynomial):
    imaginary_remainder = polynomial % (variable**2+1)
    return vector(QQ, [
        polynomial(1), polynomial(-1),
        polynomial.derivative()(1), polynomial.derivative()(-1),
        imaginary_remainder[0], imaginary_remainder[1],
        sum(coefficient for degree, coefficient in enumerate(polynomial.list())
            if degree % 3 == 1),
        sum(coefficient for degree, coefficient in enumerate(polynomial.list())
            if degree % 3 == 2),
    ])


def remainder_matrix(factors, first_degree):
    dimension = sum(factor.degree() for factor in factors)
    columns = []
    for degree in range(first_degree, first_degree+dimension):
        monomial = variable**degree
        columns.append(vector(QQ, [
            (monomial % factor)[index]
            for factor in factors for index in range(factor.degree())
        ]))
    return matrix(columns).transpose()


evaluation = matrix([function_values(variable**degree)
                     for degree in range(1,9)]).transpose()
factors = [(variable-1)**2, (variable+1)**2,
           variable**2+1, variable**2+variable+1]
remainders = remainder_matrix(factors, 1)
resultants = [first.resultant(second) for first, second in combinations(factors,2)]
assert resultants == [16,4,9,4,1,1]
assert abs(remainders.det()) == prod(resultants) == 2304
assert remainders.det() == remainder_matrix(factors,0).det()
conversion = remainders*evaluation.inverse()
assert conversion in MatrixSpace(ZZ,8)
assert conversion.det() == -3
assert remainders == conversion*evaluation
assert evaluation.det() == -768
assert remainders.det() == 2304
report("Pairwise resultant factors", resultants)
report("Remainder-map determinant", remainders.det())
report("Constraint-to-remainder conversion determinant", conversion.det())
report("Analytic determinant quotient", remainders.det()/conversion.det())
receipt["crt"] = dict(
    factors=[str(factor) for factor in factors],
    pairwise_resultants=[int(value) for value in resultants],
    remainder_determinant=int(remainders.det()),
    conversion_determinant=int(conversion.det()),
    conversion=[[str(value) for value in row] for row in conversion],
    evaluation_determinant=int(evaluation.det()),
)

jet_rows = []
for plus_order, minus_order in [(1,1),(2,1),(1,2),(2,2)]:
    local_factors = [(variable-1)**plus_order,(variable+1)**minus_order,
                     variable**2+1,variable**2+variable+1]
    local_remainders = remainder_matrix(local_factors,1)
    dimension = local_remainders.nrows()
    indices = [0,1]+([2] if plus_order == 2 else [])+(
        [3] if minus_order == 2 else [])+[4,5,6,7]
    local_evaluation = matrix([
        [function_values(variable**degree)[index] for index in indices]
        for degree in range(1,dimension+1)
    ]).transpose()
    assert abs(local_remainders.det()/local_evaluation.det()) == 3
    jet_rows.append(dict(plus_order=plus_order,minus_order=minus_order,
                         magnitude=int(abs(local_evaluation.det()))))
assert [row["magnitude"] for row in jet_rows] == [8,96,32,768]
report("Corner values and added first derivatives", jet_rows)
receipt["jet_multiplicities"] = jet_rows

brandt = matrix(QQ,BrandtModule(167).hecke_matrix(2))
electron = matrix(QQ,BrandtModule(197).hecke_matrix(2))
golden = next(factor for factor,multiplicity in brandt.charpoly().factor()
              if factor.degree() == 2)
thermal = (companion_matrix(golden)**8).trace()
electron_depth = 2*(electron**2).trace()+electron.trace()
trace_two = (brandt**2).trace()
assigned_values = [-(trace_two+thermal),2*electron_depth-240]
assert assigned_values == [-97,-26]
corners = evaluation.matrix_from_rows([0,1,4,5,6,7])
corner_values = vector(QQ,[32,122,-145,-147,28,-125])
slot_rows = []
counts = dict(tested=0,full_rank=0,integer=0,balanced=0,singular_consistent=0)
for thermal_slot,electron_slot in permutations(range(8),2):
    counts["tested"] += 1
    units = identity_matrix(QQ,8)
    candidate_matrix = matrix(list(corners)+[
        units[thermal_slot],units[electron_slot]])
    row = dict(thermal_slot=thermal_slot+1,electron_slot=electron_slot+1,
               determinant=str(candidate_matrix.det()))
    if candidate_matrix.rank() != 8:
        augmented = candidate_matrix.augment(
            vector(QQ,list(corner_values)+assigned_values))
        consistent = augmented.rank() == candidate_matrix.rank()
        counts["singular_consistent"] += int(consistent)
        row["status"] = "singular_consistent" if consistent else "inconsistent"
        slot_rows.append(row)
        continue
    counts["full_rank"] += 1
    candidate = candidate_matrix.solve_right(
        vector(QQ,list(corner_values)+assigned_values))
    integral = all(value in ZZ for value in candidate)
    balanced = integral and all(-120 <= value < 120 for value in candidate)
    counts["integer"] += int(integral)
    counts["balanced"] += int(balanced)
    row.update(status="balanced" if balanced else "integer" if integral else "rational",
               digits=[str(value) for value in candidate],
               moments=[str(evaluation[index]*candidate) for index in [2,3]],
               norm_square=str(candidate.dot_product(candidate)))
    assert corners*candidate == corner_values
    if balanced:
        assert sum(candidate) % 2 == 0
    slot_rows.append(row)
canonical = next(row for row in slot_rows
                 if (row["thermal_slot"],row["electron_slot"]) == (5,8))
assert canonical["moments"] == ["243","-625"]
report("All ordered coefficient-slot placements", counts)
balanced_rows = [row for row in slot_rows if row["status"] == "balanced"]
report("Balanced slot assignments", balanced_rows)
integer_rows = [row for row in slot_rows if row["status"] in ("integer","balanced")]
ordered_norms = sorted(integer_rows,key=lambda row: QQ(row["norm_square"]))
assert counts["singular_consistent"] == 0
assert (ordered_norms[0]["thermal_slot"],ordered_norms[0]["electron_slot"]) == (5,8)
assert QQ(ordered_norms[1]["norm_square"]) > QQ(ordered_norms[0]["norm_square"])
report("Minimum norm over all 40 integer slot solutions",
       [(row["thermal_slot"],row["electron_slot"],row["norm_square"])
        for row in ordered_norms[:3]])
receipt["slot_selection"] = dict(
    assigned_values=[int(value) for value in assigned_values],
    counts=counts, rows=slot_rows,
    smallest_norm_solutions=ordered_norms[:3],
    scope="Scalar values alone leave five balanced placements. Minimum Euclidean norm selects the thesis placement among all 40 integer solutions; this is an exploratory additional hypothesis, not a derived physical principle",
)

smith = evaluation.change_ring(ZZ).smith_form()[0]
assert list(smith.diagonal()) == [1,1,1,1,2,2,8,24]
report("Smith diagonal", list(smith.diagonal()))
receipt["smith_diagonal"] = [int(value) for value in smith.diagonal()]
assert trace_two == 50 and brandt.trace()**2 == 16
report("Two-hop trace versus square of one-hop trace",
       [trace_two,brandt.trace()**2])
receipt["walk_count_distinction"] = dict(trace_square=50,square_trace=16)
receipt["status"] = "All assertions passed; no Lean certification claimed"
report("All assertions", "PASS")
(output_directory/"176_corner_resultants_and_slot_selection.json").write_text(
    json.dumps(receipt,indent=2)+"\n")
(output_directory/"176_corner_resultants_and_slot_selection.txt").write_text(
    "\n".join(lines)+"\n")
