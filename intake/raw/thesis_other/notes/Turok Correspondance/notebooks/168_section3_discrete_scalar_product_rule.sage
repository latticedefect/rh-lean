from sage.all import *
from sage.version import version as sage_version


def pointwise(left, right):
    return vector(left.base_ring(),
                  [left[index] * right[index] for index in range(len(left))])


def difference_coefficient(brandt, field, order):
    """Coefficient of coupling^(order-1) after division by coupling."""
    return vector(field.base_ring(), [
        -sum(brandt[row, column] *
             (field[column] - field[row])**order
             for column in range(brandt.ncols())) / factorial(order)
        for row in range(brandt.nrows())
    ])


print("168_section3_discrete_scalar_product_rule: exact finite test")
print("SageMath", sage_version)

# Reconstruct exactly the source convention used by notebook 165.
module = BrandtModule(ZZ(167))
brandt = matrix(QQ, module.hecke_matrix(2))
dimension = brandt.nrows()
identity = identity_matrix(QQ, dimension)
ones = vector(QQ, [1] * dimension)
hamiltonian = 3 * identity - brandt
monodromy_weights = vector(QQ, module.monodromy_weights())
mass = vector(QQ, [1 / weight for weight in monodromy_weights])
metric = diagonal_matrix(QQ, mass)
stationary = mass / sum(mass)

assert dimension == 15
assert all(entry in ZZ and entry >= 0 for entry in brandt.list())
assert brandt * ones == 3 * ones
assert hamiltonian * ones == 0
assert brandt != brandt.transpose()
assert monodromy_weights == vector(QQ, [2] + [1] * 10 + [3] + [1] * 3)
assert metric * brandt == brandt.transpose() * metric
assert stationary * (brandt / 3) == stationary
assert brandt.row(0) == vector(QQ, [1, 2] + [0] * 13)
assert brandt.column(0) == vector(QQ, [1, 1] + [0] * 13)

print("B = BrandtModule(167).hecke_matrix(2), column action on functions")
print(brandt)
print("row sums =", [sum(brandt.row(row)) for row in range(dimension)])
print("monodromy weights =", monodromy_weights)
print("stationary pi =", stationary)
print("EXACT: B*1=3*1, B is nonsymmetric, and diag(1/w)B=B^Tdiag(1/w)")

# Universal polynomial check of the pointwise product rule.
names = (["f%d" % index for index in range(dimension)]
         + ["q%d" % index for index in range(dimension)]
         + ["constant_shift"])
polynomials = PolynomialRing(QQ, names=names)
generators = polynomials.gens()
field_f = vector(polynomials, generators[:dimension])
field_q = vector(polynomials, generators[dimension:2 * dimension])
constant_shift = generators[-1]
brandt_polynomial = brandt.change_ring(polynomials)
hamiltonian_polynomial = hamiltonian.change_ring(polynomials)

gamma_operator = (
    pointwise(field_f, hamiltonian_polynomial * field_q)
    + pointwise(field_q, hamiltonian_polynomial * field_f)
    - hamiltonian_polynomial * pointwise(field_f, field_q)
) / 2
gamma_edges = vector(polynomials, [
    sum(brandt[row, column]
        * (field_f[row] - field_f[column])
        * (field_q[row] - field_q[column])
        for column in range(dimension)) / 2
    for row in range(dimension)
])
assert gamma_operator == gamma_edges
print("EXACT UNIVERSAL: Gamma_H(f,q) from H and from edge differences agree")

# Formal exponential calculation over an exact multivariate polynomial ring.
# Precision 7 retains numerator coefficients through coupling^6, hence the
# divided expression through coupling^5.  No floating point is used.
series = PowerSeriesRing(polynomials, "coupling", default_prec=7)
coupling = series.gen()
brandt_series = brandt.change_ring(series)
hamiltonian_series = hamiltonian.change_ring(series)
field_series = vector(series, field_f)
positive_exponential = vector(series,
                              [(coupling * value).exp() for value in field_f])
negative_exponential = vector(series,
                              [(-coupling * value).exp() for value in field_f])
conjugated_numerator = pointwise(
    negative_exponential,
    hamiltonian_series * positive_exponential,
)
edge_exponential = vector(series, [
    3 - sum(brandt[row, column]
            * (coupling * (field_f[column] - field_f[row])).exp()
            for column in range(dimension))
    for row in range(dimension)
])
assert conjugated_numerator == edge_exponential
assert all(entry[0] == 0 for entry in conjugated_numerator)

coefficients = {}
for order in range(1, 7):
    coefficients[order] = difference_coefficient(brandt_polynomial,
                                                  field_f, order)
    assert vector(polynomials,
                  [entry[order] for entry in conjugated_numerator]) \
        == coefficients[order]

gamma_square = vector(polynomials, [
    sum(brandt[row, column]
        * (field_f[row] - field_f[column])**2
        for column in range(dimension)) / 2
    for row in range(dimension)
])
assert coefficients[1] == hamiltonian_polynomial * field_f
assert coefficients[2] == -gamma_square
assert coefficients[3] == vector(polynomials, [
    -sum(brandt[row, column]
         * (field_f[column] - field_f[row])**3
         for column in range(dimension)) / 6
    for row in range(dimension)
])
print("EXACT FORMAL SERIES through coupling^5 after division by coupling:")
print("  coefficient coupling^0 = H sigma")
print("  coefficient coupling^1 = -Gamma_H(sigma,sigma)")
print("  coefficient coupling^2 = -(1/6) sum_j B_ij(sigma_j-sigma_i)^3")
print("  general coefficient coupling^(n-1) = -(1/n!) sum_j B_ij(sigma_j-sigma_i)^n")

# The complete expression and every difference coefficient are invariant under
# a constant field shift.  This also makes the cubic cross expression built
# from H sigma and Gamma shift invariant, without assigning it an action.
shifted_field = field_f + constant_shift * vector(polynomials, [1] * dimension)
assert hamiltonian_polynomial * shifted_field == hamiltonian_polynomial * field_f
for order in range(1, 7):
    assert difference_coefficient(brandt_polynomial, shifted_field, order) \
        == coefficients[order]
shifted_positive = vector(series,
                          [(coupling * value).exp() for value in shifted_field])
shifted_negative = vector(series,
                          [(-coupling * value).exp() for value in shifted_field])
shifted_numerator = pointwise(
    shifted_negative,
    hamiltonian_series * shifted_positive,
)
assert shifted_numerator == conjugated_numerator
cubic_cross = ((hamiltonian_polynomial * field_f)
               * metric.change_ring(polynomials) * gamma_square)
shifted_gamma_square = vector(polynomials, [
    sum(brandt[row, column]
        * (shifted_field[row] - shifted_field[column])**2
        for column in range(dimension)) / 2
    for row in range(dimension)
])
shifted_cubic_cross = ((hamiltonian_polynomial * shifted_field)
                       * metric.change_ring(polynomials)
                       * shifted_gamma_square)
assert shifted_cubic_cross == cubic_cross
print("EXACT: full formal expression and cubic cross pairing are constant-shift invariant")

# Concrete exact witness on the actual matrix: sigma is the indicator of
# zero-based vertex 0.  The loop B_00=1 drops out of all differences.
indicator = vector(QQ, [1] + [0] * (dimension - 1))
indicator_h = hamiltonian * indicator
indicator_gamma = vector(QQ, [
    sum(brandt[row, column]
        * (indicator[row] - indicator[column])**2
        for column in range(dimension)) / 2
    for row in range(dimension)
])
indicator_coefficients = {
    order: difference_coefficient(brandt, indicator, order)
    for order in range(1, 7)
}
assert indicator_h == vector(QQ, [2, -1] + [0] * 13)
assert indicator_gamma == vector(QQ, [1, QQ(1) / 2] + [0] * 13)
assert indicator_coefficients[1] == indicator_h
assert indicator_coefficients[2] == -indicator_gamma
assert indicator_coefficients[3] \
    == vector(QQ, [QQ(1) / 3, -QQ(1) / 6] + [0] * 13)
assert indicator_coefficients[3] != 0

print("INDICATOR sigma=e_0 exact vectors:")
print("  H sigma =", indicator_h)
print("  Gamma_H(sigma,sigma) =", indicator_gamma)
for order in range(3, 7):
    print("  coefficient coupling^%d =" % (order - 1),
          indicator_coefficients[order])
print("  exact nonzero higher coefficient at coupling^2 =",
      indicator_coefficients[3])
print("  nonzero components of the exact ratio are")
print("    row 0: 2*(1-exp(-coupling))/coupling")
print("    row 1: (1-exp(coupling))/coupling")
print("    all other rows: 0")

# Existing receipt cell_scale_ward_krein_model.sage checked only the order-two
# identity for L=I-B/3 at one rational field.  Relate its normalization exactly.
laplacian = identity - brandt / 3
gamma_laplacian = indicator_gamma / 3
assert laplacian * indicator == indicator_h / 3
assert difference_coefficient(brandt / 3, indicator, 2) == -gamma_laplacian
assert difference_coefficient(brandt / 3, indicator, 3) \
    == indicator_coefficients[3] / 3
print("PRIOR RECEIPT STATUS: exact second-order L=I-B/3 check existed;")
print("  this receipt adds the universal product rule and nonzero higher coefficients.")
print("ALL ASSERTIONS PASSED (exact QQ/polynomial/formal-power-series arithmetic)")
