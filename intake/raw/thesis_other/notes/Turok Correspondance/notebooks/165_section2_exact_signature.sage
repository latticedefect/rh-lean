from sage.all import *
from sage.version import version as sage_version


def emit_matrix(label, value):
    print(label, "shape", (value.nrows(), value.ncols()))
    print(value)


def rational_congruence(form, label, expected):
    form = matrix(QQ, form)
    assert form == form.transpose()
    dimension = form.nrows()
    diagonal = matrix(QQ, form)
    change = identity_matrix(QQ, dimension)
    for pivot_index in range(dimension):
        candidates = [index for index in range(pivot_index, dimension)
                      if diagonal[index, index] != 0]
        if not candidates:
            pairs = [(left, right)
                     for left in range(pivot_index, dimension)
                     for right in range(left + 1, dimension)
                     if diagonal[left, right] != 0]
            if not pairs:
                break
            left, right = pairs[0]
            shear = identity_matrix(QQ, dimension)
            shear[right, left] = 1
            diagonal = shear.transpose() * diagonal * shear
            change = change * shear
            candidates = [left]
        selected = candidates[0]
        permutation = identity_matrix(QQ, dimension)
        permutation.swap_columns(pivot_index, selected)
        diagonal = permutation.transpose() * diagonal * permutation
        change = change * permutation
        elimination = identity_matrix(QQ, dimension)
        pivot = diagonal[pivot_index, pivot_index]
        assert pivot != 0
        for column in range(pivot_index + 1, dimension):
            elimination[pivot_index, column] = -diagonal[pivot_index, column] / pivot
        diagonal = elimination.transpose() * diagonal * elimination
        change = change * elimination
    entries = list(diagonal.diagonal())
    assert diagonal == diagonal_matrix(QQ, entries)
    assert change.det() != 0
    assert change.transpose() * form * change == diagonal
    inertia = (sum(entry > 0 for entry in entries),
               sum(entry < 0 for entry in entries),
               sum(entry == 0 for entry in entries))
    assert inertia == expected, (label, inertia, expected)
    print(label, "inertia (+,-,0) =", inertia)
    print(label, "rational diagonal =", entries)
    emit_matrix(label + " congruence C (C^T form C = diagonal)", change)
    return inertia


def column_restriction(operator, basis):
    assert basis.rank() == basis.ncols()
    restricted = basis.solve_right(operator * basis)
    assert basis * restricted == operator * basis
    return restricted


def variations_at(sequence, endpoint):
    signs = [sign(polynomial(endpoint)) for polynomial in sequence
             if polynomial(endpoint) != 0]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def sturm_count(sequence, lower, upper):
    assert lower < upper
    assert sequence[0](lower) != 0 and sequence[0](upper) != 0
    return variations_at(sequence, lower) - variations_at(sequence, upper)


def rational_sturm_sequence(polynomial):
    sequence = [polynomial, polynomial.derivative()]
    while True:
        remainder = -(sequence[-2] % sequence[-1])
        if remainder == 0:
            break
        sequence.append(remainder)
    return sequence


def isolate_roots(sequence, lower, upper, width):
    count = sturm_count(sequence, lower, upper)
    if count == 0:
        return []
    if count == 1 and upper - lower <= width:
        return [(lower, upper)]
    middle = (lower + upper) / 2
    assert sequence[0](middle) != 0
    return (isolate_roots(sequence, lower, middle, width)
            + isolate_roots(sequence, middle, upper, width))


print("165_section2_exact_signature: fresh exact Brandt construction")
print("SageMath", sage_version)
set_random_seed(165)
level = ZZ(167)
module = BrandtModule(level)
brandt = matrix(QQ, module.hecke_matrix(2))
parity = matrix(QQ, module.hecke_matrix(level))
dimension = brandt.nrows()
identity = identity_matrix(QQ, dimension)
constant = vector(QQ, [1] * dimension)
assert dimension == 15
assert all(entry in ZZ and entry >= 0 for entry in brandt.list())
assert brandt * constant == 3 * constant
emit_matrix("B = B_2(167), column action on functions", brandt)
emit_matrix("U = B_167(167), rational coordinates", parity)

automorphism_weights = vector(QQ, module.monodromy_weights())
assert sorted(automorphism_weights) == [QQ(1)] * 13 + [QQ(2), QQ(3)]
mass = vector(QQ, [1 / weight for weight in automorphism_weights])
metric = diagonal_matrix(QQ, mass)
assert all(entry > 0 for entry in mass)
assert sum(mass) == QQ(83) / 6
stationary = mass / sum(mass)
transition = brandt / 3
assert sum(stationary) == 1
assert stationary * transition == stationary
assert metric * brandt == brandt.transpose() * metric
assert parity * parity == identity
assert parity * brandt == brandt * parity
assert metric * parity == parity.transpose() * metric
assert parity.transpose() * metric * parity == metric
assert parity * constant == constant
assert parity.trace() == 11
print("w = |Aut|/2 from monodromy_weights:", automorphism_weights)
print("G diagonal = 1/w = 2/|Aut|:", mass)
print("mass total =", sum(mass), "; normalized stationary pi =", stationary)
print("Exact checks: G B = B^T G; G U = U^T G; U^2 = I; U B = B U")

spectral_variable = polygen(QQ, 't')
characteristic = brandt.charpoly('t')
golden_polynomial = spectral_variable**2 + spectral_variable - 1
wild_polynomial = (spectral_variable**12 - 2 * spectral_variable**11
                   - 17 * spectral_variable**10 + 33 * spectral_variable**9
                   + 103 * spectral_variable**8 - 189 * spectral_variable**7
                   - 277 * spectral_variable**6 + 447 * spectral_variable**5
                   + 363 * spectral_variable**4 - 433 * spectral_variable**3
                   - 205 * spectral_variable**2 + 120 * spectral_variable + 9)
assert characteristic == (spectral_variable - 3) * golden_polynomial * wild_polynomial
assert golden_polynomial.is_irreducible() and wild_polynomial.is_irreducible()
assert characteristic.gcd(characteristic.derivative()) == 1
assert brandt.det() == -27 and brandt.trace() == 4
assert wild_polynomial(0) == 9 and wild_polynomial(3) == 8217
assert wild_polynomial.derivative()(1) == 54
print("charpoly B factorization over QQ:", characteristic.factor())
print("Q_b coefficients ascending:", wild_polynomial.list())
print("det B =", brandt.det(), "; trace B =", brandt.trace())
print("Q_b(0), Q_b(3), Q_b'(1) =", wild_polynomial(0),
      wild_polynomial(3), wild_polynomial.derivative()(1))
print("Galois group intentionally not recomputed; no new Galois certificate")

krein_form = metric * brandt
assert krein_form.det() == -QQ(9) / 2
emit_matrix("K = G B", krein_form)
rational_congruence(metric, "G", (15, 0, 0))
full_inertia = rational_congruence(krein_form, "K = G B", (8, 7, 0))
even_basis = (parity - identity).right_kernel().basis_matrix().transpose()
odd_basis = (parity + identity).right_kernel().basis_matrix().transpose()
assert even_basis.ncols() == 13 and odd_basis.ncols() == 2
assert even_basis.augment(odd_basis).det() != 0
assert parity * even_basis == even_basis
assert parity * odd_basis == -odd_basis
assert even_basis.transpose() * metric * odd_basis == zero_matrix(QQ, 13, 2)
assert even_basis.transpose() * krein_form * odd_basis == zero_matrix(QQ, 13, 2)
even_operator = column_restriction(brandt, even_basis)
odd_operator = column_restriction(brandt, odd_basis)
assert even_operator.charpoly('t') == (spectral_variable - 3) * wild_polynomial
assert odd_operator.charpoly('t') == golden_polynomial
assert even_operator.trace() == 5 and odd_operator.trace() == -1
assert (parity * brandt).trace() == 6
emit_matrix("E_plus: columns span ker(U-I)", even_basis)
emit_matrix("E_minus: columns span ker(U+I)", odd_basis)
emit_matrix("B_plus: B E_plus = E_plus B_plus", even_operator)
emit_matrix("B_minus: B E_minus = E_minus B_minus", odd_operator)
even_form = even_basis.transpose() * krein_form * even_basis
odd_form = odd_basis.transpose() * krein_form * odd_basis
emit_matrix("K_plus = E_plus^T G B E_plus", even_form)
emit_matrix("K_minus = E_minus^T G B E_minus", odd_form)
even_inertia = rational_congruence(even_form, "K restricted U=+1", (7, 6, 0))
odd_inertia = rational_congruence(odd_form, "K restricted U=-1", (1, 1, 0))
assert tuple(even_inertia[index] + odd_inertia[index] for index in range(3)) == full_inertia
joint_table = matrix(ZZ, [[even_inertia[0], odd_inertia[0]],
                          [even_inertia[1], odd_inertia[1]]])
assert joint_table == matrix(ZZ, [[7, 1], [6, 1]])
emit_matrix("Joint table: rows metric +,-; columns U +,-", joint_table)
print("Tr B_plus, Tr B_minus, Tr(U B) =", even_operator.trace(),
      odd_operator.trace(), (parity * brandt).trace())

golden_kernel = (brandt**2 + brandt - identity).right_kernel()
assert golden_kernel == (parity + identity).right_kernel()
hamiltonian = 3 * identity - brandt
kinetic_square = hamiltonian**2
golden_hamiltonian = 3 * identity_matrix(QQ, 2) - odd_operator
assert golden_hamiltonian.charpoly('t') == spectral_variable**2 - 7 * spectral_variable + 11
assert (golden_hamiltonian**2).charpoly('t') == spectral_variable**2 - 27 * spectral_variable + 121
assert (golden_hamiltonian**2).trace() == 27
assert kinetic_square * odd_basis == odd_basis * golden_hamiltonian**2
emit_matrix("H restricted golden", golden_hamiltonian)
emit_matrix("H^2 restricted golden", golden_hamiltonian**2)
print("Exact golden trace H^2 =", (golden_hamiltonian**2).trace())
constant_space = VectorSpace(QQ, dimension).span([constant])
assert hamiltonian.right_kernel() == constant_space
assert kinetic_square.right_kernel() == constant_space
assert brandt.right_kernel().dimension() == 0
for label, operator in [("H", hamiltonian), ("H^2", kinetic_square)]:
    polynomial = operator.charpoly('t')
    assert polynomial(0) == 0 and polynomial.derivative()(0) != 0
    assert operator.rank() == 14
    print(label, "zero multiplicity: algebraic 1, geometric 1; kernel = span(ones)")
assert metric * kinetic_square == hamiltonian.transpose() * metric * hamiltonian
print("Exact Gram identity: G H^2 = H^T G H")

cuspidal_polynomial = golden_polynomial * wild_polynomial
sturm_sequence = rational_sturm_sequence(cuspidal_polynomial)
assert sturm_sequence[0] == cuspidal_polynomial
assert sturm_sequence[1] == cuspidal_polynomial.derivative()
assert sturm_sequence[-1].degree() == 0
for index in range(2, len(sturm_sequence)):
    assert sturm_sequence[index] == -(sturm_sequence[index - 2] % sturm_sequence[index - 1])
assert sturm_count(sturm_sequence, QQ(-3), QQ(0)) == 7
assert sturm_count(sturm_sequence, QQ(0), QQ(3)) == 7
intervals = isolate_roots(sturm_sequence, QQ(-3), QQ(3), QQ(1) / 10000)
assert len(intervals) == 14
assert all(sturm_count(sturm_sequence, lower, upper) == 1 for lower, upper in intervals)
assert all(intervals[index][1] <= intervals[index + 1][0] for index in range(13))
assert all(lower**2 < 8 and upper**2 < 8 for lower, upper in intervals)
print("Sturm degrees:", [polynomial.degree() for polynomial in sturm_sequence])
print("Sturm variations at -3,0,3:", [variations_at(sturm_sequence, QQ(endpoint))
                                       for endpoint in [-3, 0, 3]])
print("Disjoint rational open intervals, each with exactly one cuspidal eigenvalue:")
for lower, upper in intervals:
    print((lower, upper), "endpoint variations =",
          (variations_at(sturm_sequence, lower), variations_at(sturm_sequence, upper)))
gap_lower = 3 - intervals[-1][1]
gap_upper = 3 - intervals[-1][0]
assert QQ(9) / 25 < gap_lower < gap_upper < QQ(361) / 1000
print("Exact open enclosing interval for gap(H):", (gap_lower, gap_upper))
print("Exact open enclosing interval for gap(H^2):", (gap_lower**2, gap_upper**2))
print("All cuspidal eigenvalues satisfy lambda^2 < 8 by rational endpoint checks")
print("ALL ASSERTIONS PASSED; arithmetic is exact QQ/ZZ throughout")
