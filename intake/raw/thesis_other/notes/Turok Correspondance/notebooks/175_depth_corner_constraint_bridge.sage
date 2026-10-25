from sage.all import *
import json
from pathlib import Path

output_directory = Path(__file__).resolve().parent / "_out"
output_directory.mkdir(exist_ok=True)
lines = []
receipt = {}


def report(label, value):
    lines.append(f"{label}: {value}")
    print(lines[-1], flush=True)


brandt = matrix(QQ, BrandtModule(167).hecke_matrix(2))
polynomial = brandt.charpoly()
golden_polynomial = next(factor for factor, multiplicity in polynomial.factor()
                         if factor.degree() == 2)
wild_polynomial = next(factor for factor, multiplicity in polynomial.factor()
                       if factor.degree() == 12)
golden_companion = companion_matrix(golden_polynomial)
thermal = (golden_companion**8).trace()
trace_one = brandt.trace()
trace_two = (brandt**2).trace()
wild_trace = -wild_polynomial[11]
electron_depth = 12*3**2-1
root_count = 240
perron = 3
fifth_digit = -(trace_two+thermal)
eighth_walk_digit = -wild_trace*(perron*trace_one+1)
eighth_depth_digit = 2*electron_depth-root_count
assert thermal == 47
assert trace_two == 50
assert eighth_walk_digit == eighth_depth_digit == -26
assert 2*electron_depth-thermal == 167

evaluation = matrix(QQ, [
    [1,1,1,1,1,1,1,1],
    [-1,1,-1,1,-1,1,-1,1],
    [1,2,3,4,5,6,7,8],
    [1,-2,3,-4,5,-6,7,-8],
    [0,-1,0,1,0,-1,0,1],
    [1,0,-1,0,1,0,-1,0],
    [1,0,0,1,0,0,1,0],
    [0,1,0,0,1,0,0,1],
])
corner_indices = [0,1,4,5,6,7]
corners = evaluation.matrix_from_rows(corner_indices)
corner_values = vector(QQ, [32,122,-145,-147,28,-125])
unit_fifth = vector(QQ, [0,0,0,0,1,0,0,0])
unit_eighth = vector(QQ, [0,0,0,0,0,0,0,1])
depth_evaluation = matrix(evaluation)
depth_evaluation.set_row(2, unit_fifth)
depth_evaluation.set_row(3, unit_eighth)
depth_values = vector(QQ, [
    corner_values[0], corner_values[1], fifth_digit, eighth_depth_digit,
    corner_values[2], corner_values[3], corner_values[4], corner_values[5],
])
solution = depth_evaluation.solve_right(depth_values)
assert corners*solution == corner_values
assert solution == vector(QQ, [1,-2,16,-8,-97,113,35,-26])
computed_moments = (evaluation*solution)[2:4]
assert list(computed_moments) == [243,-625]
row_transform = evaluation*depth_evaluation.inverse()
assert evaluation == row_transform*depth_evaluation
report("Computed depth inputs (thermal, electron, level)", [thermal,electron_depth,167])
report("Depth solve, no derivative RHS supplied", list(solution))
report("Derivative values obtained after solve", list(computed_moments))
report("det A", evaluation.det())
report("det depth evaluation", depth_evaluation.det())
report("det row transformation", row_transform.det())
report("g'(1) row in depth-system coordinates", list(row_transform[2]))
report("g'(-1) row in depth-system coordinates", list(row_transform[3]))
assert evaluation.det() == -768
assert depth_evaluation.det() == 8
assert row_transform.det() == -96

kernel_first = vector(QQ, [-1,-1,-1,0,1,1,1,0])
kernel_second = vector(QQ, [0,-1,-1,-1,0,1,1,1])
assert corners.rank() == 6
assert corners*kernel_first == 0 and corners*kernel_second == 0
assert matrix(QQ, [kernel_first,kernel_second]).rank() == 2
counts = dict(balanced=0, thermal=0, electron=0, level=0,
              level_integer_electron=0, thermal_electron=0)
for shift_first in range(-118,122):
    for shift_second in range(-94,146):
        candidate = solution+shift_first*kernel_first+shift_second*kernel_second
        if not all(-120 <= value < 120 for value in candidate):
            continue
        counts["balanced"] += 1
        thermal_matches = candidate[4] == fifth_digit
        electron_matches = candidate[7] == eighth_depth_digit
        level_matches = root_count+trace_two+candidate[4]+candidate[7] == 167
        counts["thermal"] += int(thermal_matches)
        counts["electron"] += int(electron_matches)
        counts["level"] += int(level_matches)
        counts["level_integer_electron"] += int(
            level_matches and (root_count+candidate[7])/2 in ZZ)
        counts["thermal_electron"] += int(thermal_matches and electron_matches)
        assert evaluation[2]*candidate == 1719+12*(candidate[4]+candidate[7])
        assert evaluation[3]*candidate == -341+4*(candidate[4]-candidate[7])
assert counts["balanced"] == 7645
assert counts["thermal_electron"] == 1
report("Residual-family counts", counts)
witness = solution+2*kernel_first-2*kernel_second
assert root_count+trace_two+witness[4]+witness[7] == 167
assert (root_count+witness[7])/2 == 106
assert -witness[4]-trace_two == 45
assert evaluation[2]*witness == 243
assert evaluation[3]*witness == -609
report("Level-only witness", list(witness))
report("Witness (thermal, electron, moments)", [45,106,243,-609])

assert matrix(list(corners)+[unit_fifth]).rank() == 7
assert matrix(list(corners)+[unit_eighth]).rank() == 7
assert matrix(list(corners)+[unit_fifth+unit_eighth]).rank() == 7
assert matrix(list(corners)+[unit_fifth,unit_eighth]).rank() == 8
assert matrix(list(corners)+[unit_fifth+unit_eighth,unit_eighth]).rank() == 8

orbit_rows = []
for level in [47,107,167,137]:
    module = BrandtModule(level)
    hopping = matrix(QQ, module.hecke_matrix(2))
    characteristic = hopping.charpoly()
    mirror = matrix(QQ, module.hecke_matrix(level))
    odd_space = (mirror+identity_matrix(QQ,hopping.nrows())).right_kernel()
    odd_basis = odd_space.basis_matrix().transpose()
    if odd_basis.ncols():
        restricted = odd_basis.solve_right(hopping*odd_basis)
        assert odd_basis*restricted == hopping*odd_basis
        odd_characteristic = restricted.charpoly()
    else:
        odd_characteristic = characteristic.parent()(1)
    row = dict(level=level, dimension=hopping.nrows(),
               determinant=str(hopping.det()),
               characteristic=str(characteristic.factor()),
               odd_characteristic=str(odd_characteristic),
               cm_minus_four=int(kronecker(-4,level)),
               cm_minus_three=int(kronecker(-3,level)))
    orbit_rows.append(row)
    report("Level control", row)
assert [row["dimension"] for row in orbit_rows[:3]] == [5,10,15]
assert all(row["cm_minus_four"] == row["cm_minus_three"] == -1
           for row in orbit_rows[:3])
assert orbit_rows[1]["odd_characteristic"] == orbit_rows[2]["odd_characteristic"]
assert brandt.det() == -27

electron_hopping = matrix(QQ, BrandtModule(197).hecke_matrix(2))
electron_trace_depth = 2*(electron_hopping**2).trace()+electron_hopping.trace()
assert electron_trace_depth == electron_depth
gaussian_block = matrix(ZZ, [[2,1],[1,electron_depth-(thermal-1)/2]])
weil_block = matrix(ZZ, [[84,167],[167,334]])
basis_change = matrix(ZZ, [[0,-1],[1,2]])
assert basis_change.det() == 1
assert basis_change.transpose()*gaussian_block*basis_change == weil_block
assert gaussian_block.det() == weil_block.det() == 2*electron_depth-thermal == 167
assert gaussian_block.tensor_product(identity_matrix(ZZ,2)).det() == 167**2
report("Chapter 5 electron depth from 2 tr(B197^2)+tr(B197)", electron_trace_depth)
report("Gaussian corner block", list(gaussian_block.rows()))
report("Gaussian and Weil block determinants", [gaussian_block.det(),weil_block.det()])

golden_basis = golden_polynomial(brandt).right_kernel().basis_matrix().transpose()
hecke_forty_seven = matrix(QQ, BrandtModule(167).hecke_matrix(47))
assert hecke_forty_seven*golden_basis == 7*golden_basis
assert wild_polynomial(1) == -47
electron_curve = EllipticCurve("197a1")
assert GF(167)(electron_curve.j_invariant()) == 47
report("Chapter 5: T47 on the golden subspace", "7 I")
report("Chapter 5: Qb(1), j(E197) mod 167", [-47,47])
receipt["chapter_five"] = dict(
    electron_trace_depth=int(electron_trace_depth),
    gaussian_block=[[int(value) for value in row] for row in gaussian_block],
    block_determinant=int(gaussian_block.det()),
    full_gram_determinant=int(gaussian_block.tensor_product(identity_matrix(ZZ,2)).det()),
    unimodular_change=[[int(value) for value in row] for row in basis_change],
    golden_T47_scalar=7,
    wild_polynomial_at_one=-47,
    electron_j_mod_167=47,
    scope="Exact identities; the depth parametrisation rewrites the level-p Gram block and is not independent physical selection",
)
receipt.update(
    scope="Conditional closure using the prescribed six corner values and source digit-depth assignments; no microscopic selection proof",
    inputs=dict(thermal=int(thermal), electron_depth=electron_depth,
                trace_two=int(trace_two), root_count=root_count),
    digits=[int(value) for value in solution],
    moments=[int(value) for value in computed_moments],
    determinants=dict(corner_moment=int(evaluation.det()),
                      corner_depth=int(depth_evaluation.det()),
                      row_transform=int(row_transform.det())),
    row_transform=[[str(value) for value in row] for row in row_transform],
    residual_counts=counts,
    level_only_witness=[int(value) for value in witness],
    level_controls=orbit_rows,
    lean_status="New row-transform and depth-closure identities are Sage-verified; not ported to Lean",
)
report("All assertions", "PASS")
(output_directory/"175_depth_corner_constraint_bridge.json").write_text(
    json.dumps(receipt,indent=2)+"\n")
(output_directory/"175_depth_corner_constraint_bridge.txt").write_text(
    "\n".join(lines)+"\n")
