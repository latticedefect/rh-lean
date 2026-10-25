from sage.all import *
from pathlib import Path
from itertools import permutations
import json

output_directory = Path(__file__).resolve().parent / "_out"
output_directory.mkdir(exist_ok=True)
receipt = {}
lines = []


def report(label, value):
    lines.append(f"{label}: {value}")
    print(lines[-1], flush=True)


def encode_matrix(value):
    return [[str(entry) for entry in row] for row in value]


corners = matrix(QQ, [
    [1,1,1,1,1,1,1,1], [-1,1,-1,1,-1,1,-1,1],
    [0,-1,0,1,0,-1,0,1], [1,0,-1,0,1,0,-1,0],
    [1,0,0,1,0,0,1,0], [0,1,0,0,1,0,0,1],
])
corner_values = vector(QQ, [32,122,-145,-147,28,-125])
identity = identity_matrix(QQ, 8)
module = BrandtModule(167)
brandt = matrix(QQ, module.hecke_matrix(2))
electron = matrix(QQ, BrandtModule(197).hecke_matrix(2))
golden_polynomial = next(factor for factor, multiplicity in brandt.charpoly().factor()
                         if factor.degree() == 2)
thermal = (companion_matrix(golden_polynomial)**8).trace()
electron_depth = 2*(electron**2).trace()+electron.trace()
assigned_values = [-(brandt**2).trace()-thermal, 2*electron_depth-240]
assert assigned_values == [-97,-26]
candidates = []
for thermal_slot, electron_slot in permutations(range(8), 2):
    constraints = matrix(list(corners)+[identity[thermal_slot], identity[electron_slot]])
    target = vector(QQ, list(corner_values)+assigned_values)
    if constraints.rank() < 8:
        assert constraints.augment(target).rank() > constraints.rank()
        continue
    digits = constraints.solve_right(target)
    assert all(entry in ZZ for entry in digits)
    candidates.append(dict(slots=[thermal_slot+1,electron_slot+1], digits=digits))
assert len(candidates) == 40
canonical = next(row for row in candidates if row["slots"] == [5,8])
assert list(canonical["digits"]) == [1,-2,16,-8,-97,113,35,-26]

field = QuadraticField(5, "root_five")
root_five = field.gen()
golden_ratio = (1+root_five)/2
conjugation = field.hom([-root_five], field)
fold = matrix(field, [
    [1,golden_ratio,0,-1,golden_ratio,0,0,0],
    [golden_ratio,0,1,golden_ratio,0,-1,0,0],
    [0,1,golden_ratio,0,-1,golden_ratio,0,0],
    [0,0,0,0,0,0,golden_ratio**2,1/golden_ratio],
])
conjugate_fold = fold.apply_map(conjugation)
assert fold*fold.transpose() == (5+root_five)*identity_matrix(field,4)
assert conjugate_fold*conjugate_fold.transpose() == (5-root_five)*identity_matrix(field,4)
assert fold*conjugate_fold.transpose() == zero_matrix(field,4)
parallel = fold.transpose()*fold/(5+root_five)
perpendicular = conjugate_fold.transpose()*conjugate_fold/(5-root_five)
assert parallel+perpendicular == identity
assert parallel**2 == parallel and perpendicular**2 == perpendicular
assert parallel*perpendicular == 0
assert parallel.rank() == perpendicular.rank() == 4
fold_operator = root_five*parallel-golden_ratio*identity
assert fold_operator**2+fold_operator == identity

simple_roots = [vector(QQ,[1,-1,-1,-1,-1,-1,-1,1])/2,
                vector(QQ,[1,1,0,0,0,0,0,0])]
simple_roots += [-identity[index]+identity[index+1] for index in range(6)]
coxeter = identity
for root in simple_roots:
    coxeter = coxeter*(identity-root.column()*root.row())
assert coxeter**30 == identity and coxeter.transpose()*coxeter == identity
coxeter_operator = coxeter**6+coxeter**(-6)
assert coxeter_operator**2+coxeter_operator == identity


def ranked(metric):
    return sorted([(AA(row["digits"]*metric*row["digits"]),
                    row["slots"], row["digits"]*metric*row["digits"])
                   for row in candidates], key=lambda row: row[0])


def weight_interval(first_metric, second_metric):
    reference = canonical["digits"]
    lower, upper = QQ(0), None
    lower_slots, upper_slots = None, None
    for row in candidates:
        if row is canonical:
            continue
        first_difference = row["digits"]*first_metric*row["digits"]-reference*first_metric*reference
        second_difference = row["digits"]*second_metric*row["digits"]-reference*second_metric*reference
        if second_difference == 0:
            assert AA(first_difference) > 0
        elif AA(second_difference) > 0:
            boundary = -first_difference/second_difference
            if AA(boundary) > AA(lower):
                lower, lower_slots = boundary, row["slots"]
        else:
            boundary = -first_difference/second_difference
            if upper is None or AA(boundary) < AA(upper):
                upper, upper_slots = boundary, row["slots"]
    assert AA(lower) < 1 and (upper is None or AA(upper) > 1)
    return dict(lower=str(lower), upper=str(upper),
                lower_tie=lower_slots, upper_tie=upper_slots)


metrics = dict(euclidean=identity, parallel=parallel, perpendicular=perpendicular)
operators = dict(explicit_fold=fold_operator, coxeter=coxeter_operator)
operator_receipts = {}
for name, operator in operators.items():
    first = 3*identity-operator
    second = 4*identity+operator
    assert first**2 == 10*identity-7*operator
    assert second**2 == 17*identity+7*operator
    assert first**2+second**2 == 27*identity
    assert first*second == 11*identity
    metrics[name+"_square"] = first**2
    metrics[name+"_conjugate_square"] = second**2
    operator_receipts[name] = dict(
        operator=encode_matrix(operator),
        square=encode_matrix(first**2),
        conjugate_square=encode_matrix(second**2),
        relative_square_weight_interval=weight_interval(first**2,second**2),
    )
receipt["golden_operators"] = operator_receipts
receipt["fold"] = dict(
    matrix=encode_matrix(fold), parallel_projector=encode_matrix(parallel),
    complementary_projector=encode_matrix(perpendicular),
    relative_projection_weight_interval=weight_interval(parallel,perpendicular),
)
report("Golden square identity", "(3I-M)^2 + (4I+M)^2 = 27 I; (3I-M)(4I+M) = 11 I")

cyclotomic = CyclotomicField(24)
root_unity = cyclotomic.gen()
fourier = matrix(cyclotomic,12,12,lambda row,column: root_unity**(-2*row*column))
phase = diagonal_matrix(cyclotomic,[root_unity**(index**2) for index in range(12)])
injection = matrix(QQ,12,8,lambda row,column: int(row == column+1))
assert fourier.conjugate_transpose()*fourier == 12*identity_matrix(cyclotomic,12)
assert injection.transpose()*injection == identity
negation_four = matrix(QQ,12,12,lambda row,column:
    int(column % 4 == (-row) % 4 and column % 3 == row % 3))
negation_three = matrix(QQ,12,12,lambda row,column:
    int(column % 4 == row % 4 and column % 3 == (-row) % 3))
identity_twelve = identity_matrix(QQ,12)
projectors = {}
for label, sign_four, sign_three in [("ee",1,1),("eo",1,-1),("oe",-1,1),("oo",-1,-1)]:
    projector = (identity_twelve+sign_four*negation_four)*(identity_twelve+sign_three*negation_three)/4
    assert projector**2 == projector
    assert fourier*projector == projector*fourier
    assert phase*projector == projector*phase
    projectors[label] = projector
assert [projector.rank() for projector in projectors.values()] == [6,3,2,1]
assert sum(projectors.values()) == identity_twelve
weil_tests = {}
for label, projector in projectors.items():
    remaining = identity_twelve-projector
    first_metric = injection.transpose()*remaining*injection
    second_metric = injection.transpose()*projector*injection
    interval = weight_interval(first_metric, second_metric)
    weil_tests[label] = interval
    for weight in [QQ(1)/10,QQ(10)]:
        metric = first_metric+weight*second_metric
        assert metric.is_positive_definite()
        metrics["weil_"+label+"_weight_"+str(weight)] = metric
receipt["weil"] = dict(
    invariant_piece_dimensions=[6,3,2,1],
    canonical_piece_norms={label:str(canonical["digits"]*injection.transpose()*projector*injection*canonical["digits"])
                           for label,projector in projectors.items()},
    varying_one_piece=weil_tests,
)

rankings = {}
for label, metric in metrics.items():
    order = ranked(metric)
    rankings[label] = [dict(slots=slots, energy=str(energy), approximate=str(approximate))
                       for approximate,slots,energy in order[:3]]
    report(label+" first three", rankings[label])
receipt["rankings"] = rankings
assert rankings["euclidean"][0]["slots"] == [5,8]
assert rankings["euclidean"][0]["energy"] == "24404"
for label in ["explicit_fold_square", "coxeter_square", "coxeter_conjugate_square"]:
    assert rankings[label][0]["slots"] == [5,8]
    assert QQ(rankings[label][0]["energy"]) < QQ(rankings[label][1]["energy"])
report("Fold projection weight interval", receipt["fold"]["relative_projection_weight_interval"])
report("Weil one-piece weight intervals", weil_tests)

first_direction = vector(QQ,[-1,-1,-1,0,1,1,1,0])
second_direction = vector(QQ,[0,-1,-1,-1,0,1,1,1])
assert corners*first_direction == 0 and corners*second_direction == 0
parameter_ring = PolynomialRing(QQ,["first_parameter","second_parameter"])
first_parameter, second_parameter = parameter_ring.gens()
affine_digits = canonical["digits"]+first_parameter*first_direction+second_parameter*second_direction
control_labels = ["euclidean","explicit_fold_square","coxeter_square","coxeter_conjugate_square"]
control_polynomials = {label:affine_digits*metrics[label]*affine_digits for label in control_labels}
control_minima = {label:None for label in control_labels}
balanced_count = 0
for first_value in range(-118,122):
    for second_value in range(-94,146):
        digits = canonical["digits"]+first_value*first_direction+second_value*second_direction
        if not all(-120 <= entry < 120 for entry in digits):
            continue
        balanced_count += 1
        for label, polynomial in control_polynomials.items():
            energy = polynomial(first_value,second_value)
            previous = control_minima[label]
            if previous is None or energy < QQ(previous["energy"]):
                control_minima[label] = dict(energy=str(energy),parameters=[first_value,second_value],
                                              digits=[str(entry) for entry in digits])
assert balanced_count == 7645
for label in control_labels:
    assert QQ(control_minima[label]["energy"]) < canonical["digits"]*metrics[label]*canonical["digits"]
receipt["corner_only_controls"] = dict(count=balanced_count,minima=control_minima,
    quadratic_polynomials={label:str(polynomial) for label,polynomial in control_polynomials.items()})
report("Corner-only controls: all four metrics reject the canonical minimum", control_minima)

weights = list(module.monodromy_weights())
metric = diagonal_matrix(QQ,[1/weight for weight in weights])
assert brandt.transpose()*metric == metric*brandt
hamiltonian = 3*identity_matrix(QQ,15)-brandt
kernel = hamiltonian.transpose()*metric*hamiltonian
assert kernel == metric*hamiltonian**2
assert kernel.is_symmetric() and kernel.rank() == 14
golden_rank = (brandt**2+brandt-identity_matrix(QQ,15)).right_kernel().dimension()
assert golden_rank == 2
receipt["brandt"] = dict(
    metric_weights=[str(value) for value in metric.diagonal()],
    scalar_kernel_rank=int(kernel.rank()), golden_eigenspace_dimension=int(golden_rank),
    full_rank_golden_intertwiner_impossible=True,
    reason="If B J = J M and M^2+M-I=0, the image of J lies in the 2-dimensional golden kernel of B^2+B-I. An injective 15-by-8 J of this kind cannot exist.",
    general_pullback="Q = J^T H^T G H J; identifying this with a multiple of I requires a field map and its normalization",
)
report("Brandt golden-kernel dimension", golden_rank)
receipt["status"] = "All assertions passed. Exact Sage computations; no Lean certification. Equal conjugate weighting is an additional physical hypothesis."
report("All assertions", "PASS")
(output_directory/"177_perfect_square_digit_metric.json").write_text(json.dumps(receipt,indent=2)+"\n")
(output_directory/"177_perfect_square_digit_metric.txt").write_text("\n".join(lines)+"\n")
