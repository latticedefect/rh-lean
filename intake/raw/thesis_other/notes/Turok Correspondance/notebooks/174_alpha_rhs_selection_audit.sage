"""Audit which alpha digit constraints are selected before solving for digits.

The six non-derivative values are granted their thesis values. Their complete
integer solution family is tested without imposing either derivative value.
This does not vary or refute the already specified eight-row system.
"""
from sage.all import *
from pathlib import Path
import json

OUT = Path(__file__).resolve().parent / "_out"
OUT.mkdir(exist_ok=True)
RING = PolynomialRing(QQ, "z")
z = RING.gen()
REAL = RealField(300)
rows = []
record = {}

def report(message):
    print(message, flush=True)
    rows.append(message)

slots = range(1, 9)
imaginary = QuadraticField(-1, "imaginary").gen()
constraints = matrix(ZZ, [
    [1 for slot in slots], [(-1)**slot for slot in slots],
    [slot for slot in slots], [slot*(-1)**(slot-1) for slot in slots],
    [ZZ((imaginary**slot)[0]) for slot in slots],
    [ZZ((imaginary**slot)[1]) for slot in slots],
    [int(slot % 3 == 1) for slot in slots],
    [int(slot % 3 == 2) for slot in slots],
])
right_hand = vector(ZZ, [32,122,243,-625,-145,-147,28,-125])
digits = constraints.change_ring(QQ).solve_right(right_hand)
assert list(digits) == [1,-2,16,-8,-97,113,35,-26]
value_indices = [0,1,4,5,6,7]
values_matrix = constraints.matrix_from_rows(value_indices)
assert values_matrix.rank() == 6
assert constraints.rank() == 8 and constraints.det() == -768
corner_factor = (z**4-1)*(z**2+z+1)
first_null = vector(ZZ, [(z*corner_factor)[slot] for slot in slots])
second_null = vector(ZZ, [(z**2*corner_factor)[slot] for slot in slots])
assert values_matrix*first_null == 0
assert values_matrix*second_null == 0
assert list(constraints*first_null) == [0,0,12,4,0,0,0,0]
assert list(constraints*second_null) == [0,0,12,-4,0,0,0,0]
smith = constraints.smith_form()[0]
record["linear_structure"] = {
    "rank_six_values":6, "rank_full":8,
    "first_null":list(map(int,first_null)), "second_null":list(map(int,second_null)),
    "smith_diagonal":[int(smith[index,index]) for index in range(8)],
    "corner_factor":str(corner_factor),
}
report("Six corner values have rank six, leaving the complete integer family c+a*v1+b*v2.")
report("v1="+str(list(first_null))+"; v2="+str(list(second_null)))
report("Derivative changes: (12(a+b), 4(a-b)); Smith diagonal "+str(record["linear_structure"]["smith_diagonal"]))

brandt = BrandtModule(167).hecke_matrix(2).change_ring(ZZ)
computed_rhs = vector(ZZ, [2**5, brandt.trace()*(brandt**3).trace()+1-brandt.nrows(),
                          3**5, -5**4, -(12**2+1), -3*7**2, brandt.trace()*7, -5**3])
assert computed_rhs == right_hand
polynomial = RING(brandt.charpoly().list())
assert all(abs(root) <= 3 for root,multiplicity in polynomial.roots(AA))
def response(argument):
    return argument*polynomial.derivative()(argument)/polynomial(argument)-15
def delta_of(coefficients):
    return sum(QQ(value)/QQ(240)**slot for slot,value in enumerate(coefficients, start=1))
def solve(correction):
    current = REAL(137)
    for iteration in range(100):
        following = REAL(137)+REAL(correction)+response(current)
        if abs(following-current) < REAL(2)**-220:
            assert abs(REAL(137)+REAL(correction)+response(following)-following)<REAL(2)**-220
            return following
        current = following
    raise ArithmeticError("Alpha iteration failed")

derivative_bound = QQ(45)/133**2
digit_bound = QQ(120)/239
response_bound = QQ(45)/133
assert derivative_bound < 1
assert 137-digit_bound-response_bound > 136
assert 137+digit_bound+response_bound < 138
target = QQ(137035999084)/10**9
uncertainty = QQ(21)/10**9
lower_beta, upper_beta = target-uncertainty,target+uncertainty
lower_delta = lower_beta-137-response(lower_beta)
upper_delta = upper_beta-137-response(upper_beta)
assert lower_delta < upper_delta
candidate_rows = []
matches = []
same_norm = []
for first in range(-118,122):
    for second in range(-94,146):
        coefficients = [int(digits[index]+first*first_null[index]+second*second_null[index]) for index in range(8)]
        if not all(-120 <= value < 120 for value in coefficients):
            continue
        norm = sum(value**2 for value in coefficients)
        correction = delta_of(coefficients)
        candidate = {"a":first,"b":second,"norm_squared":norm}
        candidate_rows.append(candidate)
        if norm == digits.dot_product(digits):
            same_norm.append(candidate)
        if lower_delta <= correction <= upper_delta:
            matches.append(candidate)
assert len(candidate_rows) == 7645
assert len(same_norm) == 6
assert matches == [{"a":0,"b":0,"norm_squared":24404}]
minimum = min(candidate_rows,key=lambda row:row["norm_squared"])
record["bounded_family"] = {
    "coefficient_interval":"-120 <= c_k < 120", "count":len(candidate_rows),
    "historical_alpha_matches":matches, "same_norm_as_thesis":same_norm,
    "minimum_norm":minimum, "delta_interval_exact":[str(lower_delta),str(upper_delta)],
    "fixed_point_interval":[136,138], "uniform_contraction_bound":str(derivative_bound),
}
report("Balanced integer vectors with the same six values: "+str(len(candidate_rows)))
report("Same norm 24404: "+str(same_norm))
report("Minimum norm: "+str(minimum))
report("Exact historical-alpha interval survivors: "+str(matches))

witnesses = []
for first,second in [(0,0),(1,0),(0,1),(minimum["a"],minimum["b"])]:
    coefficients = digits+first*first_null+second*second_null
    assert values_matrix*coefficients == values_matrix*digits
    assert sum(coefficients)%2 == 0
    correction = delta_of(coefficients)
    fixed = solve(correction)
    witness = {
        "a":int(first),"b":int(second),"digits":list(map(int,coefficients)),
        "rhs":list(map(int,constraints*coefficients)),
        "norm_squared":int(coefficients.dot_product(coefficients)),
        "delta":str(correction),"alpha_inverse":fixed.str(digits=30),
    }
    witnesses.append(witness)
    report("Witness "+str(witness))
record["witnesses"] = witnesses

ones = vector(ZZ,[1]*brandt.nrows())
assert brandt**5*ones == vector(ZZ,[243]*brandt.nrows())
icosahedron = graphs.IcosahedralGraph().adjacency_matrix()
assert icosahedron**4*vector(ZZ,[1]*12) == vector(ZZ,[625]*12)
assert icosahedron**3*vector(ZZ,[1]*12) == vector(ZZ,[125]*12)
record["walk_counts"] = {
    "brandt_five_open_per_vertex":243,"brandt_five_closed_trace":int((brandt**5).trace()),
    "icosahedron_four_open_per_vertex":625,"icosahedron_four_closed_trace":int((icosahedron**4).trace()),
    "icosahedron_three_open_per_vertex":125,
}
report("Walk magnitudes verified, with open versus closed counts distinguished: "+str(record["walk_counts"]))

positive_dimension = sum(value for value in digits if value > 0)
negative_dimension = -sum(value for value in digits if value < 0)
assert positive_dimension == 165 and negative_dimension == 133
assert abs(right_hand[1]) > right_hand[0]
assert right_hand[2] % 16 == 3
record["character_realization_controls"] = {
    "ordinary_dimension_from_g1":32, "absolute_character_at_minus1":122,
    "minimal_positive_supertrace_multiplicity":int(positive_dimension),
    "minimal_negative_supertrace_multiplicity":int(negative_dimension),
    "binary_product_first_moment_divisor":16, "actual_first_moment_remainder":3,
}
report("Ordinary positive character fails |g(-1)|<=g(1); direct Z/12 supertrace needs at least 165+133 states.")
report("Five independent binary factors with additive integer charges have g'(1) divisible by 16; 243 is not.")

coeff_weights = vector(QQ,[QQ(1)/240**slot for slot in slots])
rhs_weights = coeff_weights*constraints.inverse()
record["delta_rhs_weights"] = list(map(str,rhs_weights))
central = solve(delta_of(digits))
spectral_slope = (polynomial.derivative()(central)/polynomial(central)
    +central*(polynomial.derivative(2)(central)*polynomial(central)-polynomial.derivative()(central)**2)/polynomial(central)**2)
record["digit_step_sigma_linearized"] = {
    str(slot):float((REAL(1)/REAL(240)**slot)/(1-spectral_slope)/REAL(uncertainty)) for slot in slots
}
report("One-unit digit effects in recorded error bars: "+str(record["digit_step_sigma_linearized"]))

symbolic = PolynomialRing(QQ,["second_moment","third_moment"])
second_moment,third_moment = symbolic.gens()
walk_digits = vector(symbolic,[1,-2,16,-8,-second_moment-47,4*third_moment-23,35,-26])
walk_rhs = vector(symbolic,[32,4*third_moment-14,243,-625,-145,-147,28,-125])
differences = constraints.change_ring(symbolic)*walk_digits-walk_rhs
assert all(expression(second_moment=50,third_moment=34)==0 for expression in differences)
record["route_two_symbolic_difference"] = list(map(str,differences))
report("Two recipes agree at the actual moments; their symbolic difference is "+str(list(differences)))
report("No failure of the full eight-row solve is claimed. The two derivative values are the additional selection tested here.")
(OUT/"174_alpha_rhs_selection_audit.json").write_text(json.dumps(record,indent=2)+"\n")
(OUT/"174_alpha_rhs_selection_audit.txt").write_text("\n".join(rows)+"\n")
