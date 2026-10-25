from sage.all import *
from pathlib import Path
from itertools import product, combinations
import json

directory = Path(__file__).resolve().parent
output = directory / "_out"
output.mkdir(exist_ok=True)
receipt = {}
lines = []


def report(label, value):
    lines.append(f"{label}: {value}")
    print(lines[-1], flush=True)


def encode(value):
    return [[str(entry) for entry in row] for row in value]


def json_default(value):
    if isinstance(value, Integer):
        return int(value)
    raise TypeError(f"Unsupported receipt value: {type(value).__name__}")


roots = []
for first, second in combinations(range(8),2):
    for first_sign, second_sign in product([1,-1],repeat=2):
        root = [0]*8
        root[first], root[second] = first_sign, second_sign
        roots.append(vector(QQ,root))
for signs in product([1,-1],repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(vector(QQ,[QQ(sign)/2 for sign in signs]))
root_map = matrix(QQ,roots)
identity = identity_matrix(QQ,8)
assert root_map.nrows() == 240
assert root_map.transpose()*root_map == 60*identity
assert root_map.transpose()*vector(QQ,[1]*240) == 0
assert all(root*root == 2 for root in roots)
adjacency = matrix(QQ,240,240,lambda row,column: int(roots[row]*roots[column] == 1))
assert adjacency*vector(QQ,[1]*240) == vector(QQ,[56]*240)
assert adjacency*root_map == 28*root_map
laplacian = 56*identity_matrix(QQ,240)-adjacency
assert laplacian*root_map == 28*root_map
root_graph_metric = (laplacian*root_map).transpose()*(laplacian*root_map)
assert root_graph_metric == 47040*identity
report("Root-map Gram and adjacency eigenvalue", [60,28])
report("Root-graph squared-action pullback", "47040 I8")

field = QuadraticField(5,"root_five")
root_five = field.gen()
golden_ratio = (1+root_five)/2
fold = matrix(field,[
    [1,golden_ratio,0,-1,golden_ratio,0,0,0],
    [golden_ratio,0,1,golden_ratio,0,-1,0,0],
    [0,1,golden_ratio,0,-1,golden_ratio,0,0],
    [0,0,0,0,0,0,golden_ratio**2,1/golden_ratio],
])
conjugation = field.hom([-root_five],field)
mirror_fold = fold.apply_map(conjugation)
momentum_products = [(fold*root)*(fold*root)*(mirror_fold*root)*(mirror_fold*root)
                     for root in roots]
assert set(momentum_products) == {16}
momentum_metric = root_map.transpose()*diagonal_matrix(QQ,momentum_products)*root_map
assert momentum_metric == 960*identity
euclidean_momentum_metric = root_map.transpose()*diagonal_matrix(QQ,[(root*root)**2 for root in roots])*root_map
assert euclidean_momentum_metric == 240*identity
report("Existing mirror-momentum kernel pullback", "960 I8")
receipt["root_field"] = dict(
    root_map=encode(root_map), rank=int(root_map.rank()), gram_coefficient=60,
    root_norm_square=2, adjacency_degree=56, coordinate_eigenvalue=28,
    root_graph_square_coefficient=47040, euclidean_fourth_order_coefficient=240,
    mirror_momentum_product=16, mirror_kernel_coefficient=960,
    identification="Mode amplitudes are restricted to psi_r = r dot c. This is the directional derivative at q=0 of the existing exp(q dot r) structure-factor mode family, not a derived dynamical constraint on arbitrary 240 amplitudes.",
)

classes = [[] for index in range(15)]
for root_index in range(240):
    selected = False
    for members in classes:
        if len(members) < 16 and all(adjacency[root_index,other] == 0 for other in members):
            members.append(root_index)
            selected = True
            break
    assert selected
assert all(len(members) == 16 for members in classes)
class_matrix = matrix(QQ,240,15,lambda row,column:int(row in classes[column]))
average = class_matrix.transpose()/16
assert average*root_map == zero_matrix(QQ,15,8)
quotient = average*adjacency*class_matrix
assert quotient == 4*(ones_matrix(QQ,15)-identity_matrix(QQ,15))
report("Fifteen-cell average of the eight root modes", "zero matrix")
report("Root adjacency quotient", "4 (ones15 - I15), not the Brandt matrix")
receipt["coarsening"] = dict(
    classes=classes, averaged_root_map_rank=0,
    quotient=encode(quotient),
    scope="The existing greedy independent-set partition, not every possible root partition",
)

module = BrandtModule(167)
brandt = matrix(QQ,module.hecke_matrix(2))
assert quotient != brandt and quotient.trace() == 0 and brandt.trace() == 4
two_step = matrix(QQ,module.hecke_matrix(4))
full_identity = identity_matrix(QQ,15)
assert two_step == brandt**2-2*full_identity
golden_columns = (brandt**2+brandt-full_identity).right_kernel().basis_matrix().transpose()
assert golden_columns.rank() == 2
assert two_step*golden_columns == (-full_identity-brandt)*golden_columns
first_square = (3*full_identity-brandt)**2
fixed_shift_second_square = (3*full_identity-two_step)**2
ward_second_square = (7*full_identity-two_step)**2
assert (first_square+fixed_shift_second_square)*golden_columns == 27*golden_columns
assert (first_square+ward_second_square)*golden_columns == (75*full_identity+8*brandt)*golden_columns
ward_vector = vector(QQ,[1]*15)
assert two_step*ward_vector == 7*ward_vector
assert (3*full_identity-two_step)*ward_vector == -4*ward_vector
assert (7*full_identity-two_step)*ward_vector == 0
report("Existing two-step Hecke operator", "T4=B2^2-2I; golden restriction=-I-B2")
report("Ward-correct two-step square pair", "75 I + 8 M, not 27 I")
receipt["hecke"] = dict(
    golden_basis=encode(golden_columns),
    fixed_shift_pair_on_golden="27 I",
    fixed_shift_second_operator_on_constant="-4 times constant",
    ward_correct_pair_on_golden="75 I + 8 M",
    warning="T4 is the Hecke prime-square operator. Do not identify B2^2-2I with the literal non-backtracking adjacency count B2^2-3I.",
)

previous = json.loads((output/"177_perfect_square_digit_metric.json").read_text())
placement_receipt = json.loads((output/"176_corner_resultants_and_slot_selection.json").read_text())
candidates = [row for row in placement_receipt["slot_selection"]["rows"] if "digits" in row]
assert len(candidates) == 40
candidate_vectors = [(row,vector(QQ,row["digits"])) for row in candidates]
energies = {}
for name,data in previous["golden_operators"].items():
    operator = matrix(QQ,data["operator"])
    assert operator**2+operator == identity
    ward_metric = 75*identity+8*operator
    assert ward_metric == (3*identity-operator)**2+(8*identity+operator)**2
    assert ward_metric.is_positive_definite()
    ranking = sorted([(digits*ward_metric*digits,row["thermal_slot"],row["electron_slot"])
                      for row,digits in candidate_vectors])
    assert ranking[0][1:] == (5,8) and ranking[0][0] < ranking[1][0]
    energies[name] = [[str(energy),int(first),int(second)] for energy,first,second in ranking[:3]]
    report(name+" Ward pair first three", energies[name])
receipt["ward_pair_selection"] = energies
ordered_norms = sorted([(digits*digits,row["thermal_slot"],row["electron_slot"])
                       for row,digits in candidate_vectors])
assert ordered_norms[0] == (24404,5,8)
assert ordered_norms[1][0] > 24404
receipt["root_action_selection"] = dict(
    minimum_slots=[5,8], norm_square=24404, next_norm_square=int(ordered_norms[1][0]),
    mirror_twice_action=int(960*24404),
    caveat="The six corner values and two prescribed depth-derived values remain constraints. Proportionality to Euclidean norm means the corner-only failure in receipt 177 persists.",
)
report("Root-mode action minimum", receipt["root_action_selection"])
receipt["status"] = "All assertions passed; exact Sage identities, no Lean certification; physical amplitude and kinetic-kernel identifications remain explicit."
report("All assertions","PASS")
(output/"178_thesis_root_field_map.json").write_text(
    json.dumps(receipt,indent=int(2),default=json_default)+"\n")
(output/"178_thesis_root_field_map.txt").write_text("\n".join(lines)+"\n")
