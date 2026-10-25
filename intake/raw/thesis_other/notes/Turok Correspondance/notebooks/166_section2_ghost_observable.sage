from sage.all import *

set_random_seed(166)
print("166_section2_ghost_observable: exact finite Brandt-space checks", flush=True)
print("Sage version:", version())
brandt_module = BrandtModule(167)
brandt = matrix(QQ, brandt_module.hecke_matrix(2))
dimension = brandt.nrows()
identity = identity_matrix(QQ, dimension)
assert dimension == 15
assert brandt * vector(QQ, [1] * dimension) == vector(QQ, [3] * dimension)
stationary_space = (brandt.transpose() - 3 * identity).right_kernel()
assert stationary_space.dimension() == 1
stationary = stationary_space.basis()[0]
stationary = stationary / sum(stationary)
assert all(entry > 0 for entry in stationary)
positive_metric = diagonal_matrix(stationary)
krein_metric = positive_metric * brandt
assert krein_metric == krein_metric.transpose()
assert krein_metric.det() != 0
krein_inverse = krein_metric.inverse()
print("B, acting on column vectors in the returned Brandt basis:")
print(brandt)
print("pi =", stationary)
print("G = diag(pi); K = G*B is the rational indefinite metric")

polynomial_ring = PolynomialRing(QQ, "spectral_parameter")
spectral_parameter = polynomial_ring.gen()
characteristic = polynomial_ring(brandt.charpoly())
golden_polynomial = spectral_parameter**2 + spectral_parameter - 1
wild_polynomial, remainder = characteristic.quo_rem((spectral_parameter - 3) * golden_polynomial)
assert remainder == 0
assert wild_polynomial.degree() == 12 and wild_polynomial.is_irreducible()
assert characteristic.gcd(characteristic.derivative()) == 1
roots = characteristic.roots(AA, multiplicities=False)
assert len(roots) == dimension
assert all(characteristic(root) == 0 for root in roots)
assert sum(root > 0 for root in roots) == 8
assert sum(root < 0 for root in roots) == 7
print("Characteristic polynomial:", characteristic.factor())
print("Certified inertia: (8, 7, 0)")
print("Certified root enclosures, for identification only:")
for root in roots:
    print(RealIntervalField(80)(root))

golden_field = QuadraticField(5, "sqrt5", embedding=AA(5).sqrt())
sqrt5 = golden_field.gen()
positive_golden = (sqrt5 - 1) / 2
negative_golden = -(sqrt5 + 1) / 2
selected_eigenvalues = [golden_field(3), positive_golden, negative_golden]
raw_vectors = []
raw_norms = []
for eigenvalue in selected_eigenvalues:
    eigenspace = (brandt.change_ring(golden_field) - eigenvalue * identity).right_kernel()
    assert eigenspace.dimension() == 1
    eigenvector = eigenspace.basis()[0]
    first_nonzero = next(entry for entry in eigenvector if entry != 0)
    eigenvector = eigenvector / first_nonzero
    norm = eigenvector * krein_metric * eigenvector
    assert norm != 0
    raw_vectors.append(eigenvector)
    raw_norms.append(norm)
    print("Exact eigenvalue:", eigenvalue)
    print("Exact unnormalised column v:", eigenvector)
    print("Exact indefinite norm v^T K v:", norm)

embedding = matrix(AA, [vector(AA, eigenvector) / abs(AA(norm)).sqrt()
                        for eigenvector, norm in zip(raw_vectors, raw_norms)]).transpose()
signature = diagonal_matrix(AA, [1, 1, -1])
restricted_operator = diagonal_matrix(AA, selected_eigenvalues)
assert embedding.transpose() * krein_metric * embedding == signature
assert brandt * embedding == embedding * restricted_operator
left_inverse = signature * embedding.transpose() * krein_metric
assert left_inverse * embedding == identity_matrix(AA, 3)
support = embedding * left_inverse
assert support**2 == support and support.trace() == 3
assert support * brandt == brandt * support
assert support == support.change_ring(QQ)
support = support.change_ring(QQ)
complement = identity - support
assert complement * embedding == 0 and left_inverse * complement == 0
assert wild_polynomial(brandt) * complement == 0
assert ((brandt - 3 * identity) * golden_polynomial(brandt)) * support == 0
restricted_sign = embedding * signature * left_inverse
assert restricted_sign**2 == support
assert restricted_sign * embedding == embedding * signature
print("E columns = v/sqrt(abs(v^T K v)); E^T K E = diag(1,1,-1)")
print("L = diag(1,1,-1) E^T K; R = E L has rank 3; wild complement rank 12")
print("Full J_B = sum_{lambda: charpoly(lambda)=0} sign(lambda) P_lambda(B)")
print("P_lambda(B) = (charpoly(t)/(t-lambda))(B)/charpoly'(lambda)")
print("Exact restriction J_B R = E diag(1,1,-1) L; no wild splitting field constructed")

def lift(block):
    return embedding * matrix(AA, block) * left_inverse

def sharp(operator):
    return krein_inverse * operator.conjugate_transpose() * krein_metric

def trace_weight(operator):
    return (sharp(operator) * operator).trace()

def commutator(left, right):
    return left * right - right * left

def certify_supported(operator):
    assert operator * complement == 0 and complement * operator == 0

def ghost_commutator(operator):
    certify_supported(operator)
    return commutator(operator, restricted_sign)

def matrix_unit(row_index, column_index):
    block = zero_matrix(QQ, 3)
    block[row_index, column_index] = 1
    return block

photon_projection = lift(matrix_unit(0, 0))
golden_projection = lift(matrix_unit(1, 1))
negative_projection = lift(matrix_unit(2, 2))
for projection in [photon_projection, golden_projection, negative_projection, complement]:
    assert projection**2 == projection and sharp(projection) == projection
assert photon_projection + golden_projection + negative_projection + complement == identity
assert photon_projection.trace() == golden_projection.trace() == negative_projection.trace() == 1

observable = lift(matrix_unit(0, 1) + matrix_unit(1, 0))
assert sharp(observable) == observable
assert ghost_commutator(observable) == 0
assert commutator(observable, brandt) != 0
assert trace_weight(observable) == 2
assert observable**2 == photon_projection + golden_projection
observable_plus = (observable**2 + observable) / 2
observable_minus = (observable**2 - observable) / 2
observable_zero = identity - observable**2
for projection in [observable_plus, observable_minus, observable_zero]:
    assert projection**2 == projection and sharp(projection) == projection
assert observable_plus * observable_minus == 0
assert observable_plus + observable_minus + observable_zero == identity
print("Observable O = E (e_01 + e_10) L: O^sharp=O, [O,J_B]=0, [O,B]!=0")
print("tr(O^sharp O) = 2: a weight, NOT a normalized probability")
print("O has exact spectral projections (O^2+O)/2, (O^2-O)/2, I-O^2")

rotation_block = matrix(QQ, [[4/5, -3/5, 0], [3/5, 4/5, 0], [0, 0, 1]])
assert rotation_block.transpose() * signature * rotation_block == signature
rotation = complement + lift(rotation_block)
assert sharp(rotation) * rotation == identity
assert commutator(rotation, restricted_sign) == 0
assert commutator(rotation, brandt) != 0
transition = golden_projection * rotation * photon_projection
assert transition == lift((3/5) * matrix_unit(1, 0))
assert sharp(transition) != transition
assert ghost_commutator(transition) == 0
assert commutator(transition, brandt) == (AA(3) - AA(positive_golden)) * transition
assert commutator(transition, brandt) != 0
assert trace_weight(transition) == 9/25
assert trace_weight(photon_projection) == 1
outgoing_weights = [trace_weight(projection * rotation * photon_projection)
                    for projection in [photon_projection, golden_projection, negative_projection, complement]]
assert outgoing_weights == [16/25, 9/25, 0, 0]
assert sum(outgoing_weights) == 1
print("Chosen finite gate W = (I-R)+E Rot L; W^sharp W = I, [W,J_B]=0, [W,B]!=0")
print("Rot =", rotation_block.rows())
print("A = P_golden+ W P_photon = (3/5) E e_10 L")
print("tr(A^sharp A) =", trace_weight(transition), "; tr(P_in) = 1")
print("Complete outgoing weights =", outgoing_weights, "; sum = 1")

coordinate_map = diagonal_matrix(AA, [AA(entry).sqrt() for entry in stationary])
coordinate_inverse = diagonal_matrix(AA, [1/AA(entry).sqrt() for entry in stationary])
symmetric_operator = coordinate_map * brandt * coordinate_inverse
symmetric_inverse = coordinate_map * brandt.inverse() * coordinate_inverse
assert symmetric_operator == symmetric_operator.transpose()
assert coordinate_map.transpose() * symmetric_operator * coordinate_map == krein_metric
transition_symmetric = coordinate_map * transition * coordinate_inverse
sharp_symmetric = symmetric_inverse * transition_symmetric.conjugate_transpose() * symmetric_operator
assert sharp_symmetric == coordinate_map * sharp(transition) * coordinate_inverse
assert (sharp_symmetric * transition_symmetric).trace() == 9/25
assert transition_symmetric.conjugate_transpose() != sharp_symmetric
euclidean_weight = (transition_symmetric.conjugate_transpose() * transition_symmetric).trace()
assert euclidean_weight == (9/25) * AA(3) / AA(positive_golden)
assert euclidean_weight != 9/25 and euclidean_weight > 1
print("In letter coordinates S=G^(1/2) B G^(-1/2), A_S=G^(1/2) A G^(-1/2)")
print("A_S^sharp = S^(-1) A_S^* S verified, and is NOT A_S^*")
print("Incorrect Euclidean weight = (9/25)*3/lambda_plus > 1; correct weight = 9/25")

boost_block = matrix(QQ, [[5/4, 0, 3/4], [0, 1, 0], [3/4, 0, 5/4]])
assert boost_block.transpose() * signature * boost_block == signature
boost = complement + lift(boost_block)
assert sharp(boost) * boost == identity
negative_transition = negative_projection * boost * photon_projection
assert negative_transition == lift((3/4) * matrix_unit(2, 0))
assert ghost_commutator(negative_transition) != 0
assert trace_weight(negative_transition) == -9/16
bad_weights = [trace_weight(projection * boost * photon_projection)
               for projection in [photon_projection, golden_projection, negative_projection, complement]]
assert bad_weights == [25/16, 0, -9/16, 0]
assert sum(bad_weights) == 1
negative_observable = lift(matrix_unit(2, 0) - matrix_unit(0, 2))
assert sharp(negative_observable) == negative_observable
assert trace_weight(negative_observable) == -2
print("Opposite-sign gate Z: Z^sharp Z=I, but outgoing weights =", bad_weights)
print("Negative transition weight -9/16: pseudo-unitarity alone does NOT give positivity")
print("Opposite-sign self-adjoint O_bad = E(e_20-e_02)L has weight -2")

null_remainder = lift(matrix_unit(0, 1) + matrix_unit(2, 1))
assert null_remainder != 0
assert sharp(null_remainder) * null_remainder == 0
assert trace_weight(null_remainder) == 0
assert (sharp(transition) * null_remainder).trace() == 0
assert (sharp(null_remainder) * transition).trace() == 0
weak_transition = transition + null_remainder
assert ghost_commutator(weak_transition) != 0
assert trace_weight(weak_transition) == 9/25
even_part = (weak_transition + restricted_sign * weak_transition * restricted_sign) / 2
odd_part = weak_transition - even_part
assert trace_weight(even_part) == 34/25
assert trace_weight(odd_part) == -1
print("Weak example: A_weak=A+C, C=E(e_01+e_21)L != 0, C^sharp C=0, tr(A^sharp C)=0")
print("[A_weak,J_B]!=0 but tr(A_weak^sharp A_weak)=9/25")
print("Canonical even/odd weights are 34/25 and -1: C is not purely ghost-odd")
print("A_weak is an algebraic weak-symmetry example, NOT an identified physical transition")

complex_signature = signature.change_ring(QQbar)
relative_phase = diagonal_matrix(QQbar, [QQbar(-1).sqrt(), 1, 1])
assert relative_phase[0, 0] == QQbar.gen()
assert relative_phase.conjugate_transpose() * complex_signature * relative_phase == complex_signature
input_superposition = vector(QQbar, [1, 1, 0]) / QQbar(2).sqrt()
output_superposition = vector(QQbar, [1, -1, 0]) / QQbar(2).sqrt()
input_block = input_superposition.column() * input_superposition.conjugate().row() * complex_signature
output_block = output_superposition.column() * output_superposition.conjugate().row() * complex_signature
phase_transition = output_block * relative_phase * input_block
assert input_block**2 == input_block and input_block.trace() == 1
assert output_block**2 == output_block and output_block.trace() == 1
assert (complex_signature * phase_transition.conjugate_transpose() * complex_signature * phase_transition).trace() == 1/2
assert commutator(phase_transition, restricted_operator.change_ring(QQbar)) != 0
assert commutator(phase_transition, complex_signature) == 0
print("Conditional on V(t)=exp(-itB), +/- positive superposition transition weight")
print("is sin^2((3-lambda_plus)*t/2), exactly 1/2 at t=3*pi/(2*(3-lambda_plus))")
print("The block diag(i,1) checks the relative phase; common phase cancels in the trace")
print("No physical measurement/state selection or interacting QFT has been derived")
print("ALL ASSERTIONS PASSED", flush=True)
