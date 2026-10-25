from sage.all import *
import numpy as np


def pointwise(left, right):
    return vector(left.base_ring(),
                  [left[index] * right[index] for index in range(len(left))])


def gamma_h(brandt, left, right):
    """Carre du champ of H=3I-B in the column-function convention."""
    ring = left.base_ring()
    return vector(ring, [
        sum(ring(brandt[row, column])
            * (left[row] - left[column])
            * (right[row] - right[column])
            for column in range(brandt.ncols())) / 2
        for row in range(brandt.nrows())
    ])


def inner(metric, left, right):
    return (left * metric * right)


def exponential_coefficient(brandt, field, order):
    """Coefficient of coupling^(order-1) in e^-gsigma H e^gsigma/g."""
    return vector(field.base_ring(), [
        -sum(brandt[row, column]
             * (field[column] - field[row])**order
             for column in range(brandt.ncols())) / factorial(order)
        for row in range(brandt.nrows())
    ])


print("finite_auxiliary_square_vertex_audit")
print("Candidate: E(sigma)=H sigma-g Gamma_H(sigma,sigma), H=3I-B_2(167)")

module = BrandtModule(ZZ(167))
B = matrix(QQ, module.hecke_matrix(2))
n = B.nrows()
I = identity_matrix(QQ, n)
H = 3 * I - B
ones = vector(QQ, [1] * n)
monodromy_weights = vector(QQ, module.monodromy_weights())
mass = vector(QQ, [1 / value for value in monodromy_weights])
G = diagonal_matrix(QQ, mass)

assert n == 15
assert B * ones == 3 * ones
assert H * ones == 0
assert G * B == B.transpose() * G
assert G * H == H.transpose() * G
print("EXACT CONVENTION: B*1=3*1 and G H=H^T G, G=diag(1/monodromy_weight)")

# Check the product rule on every pair of coordinate basis vectors.  Receipt 168
# proved it universally; this is a fresh convention guard for this candidate.
basis = [vector(QQ, [1 if index == j else 0 for index in range(n)])
         for j in range(n)]
for left in basis:
    for right in basis:
        operator_form = (
            pointwise(left, H * right)
            + pointwise(right, H * left)
            - H * pointwise(left, right)
        ) / 2
        assert operator_form == gamma_h(B, left, right)
print("EXACT: all 225 basis-pair product-rule checks passed")

# The first-order auxiliary action is
#   S_1=<F,E>-1/2<F,F>_G.
# Its algebraic equation is F=E and S_1|_{F=E}=1/2<E,E>.
R = PolynomialRing(QQ, names=("coupling", "shift"))
coupling, shift = R.gens()
BR = B.change_ring(R)
HR = H.change_ring(R)
GR = G.change_ring(R)
field = vector(R, [R(index - 4) / 3 for index in range(n)])
shifted = field + shift * vector(R, [1] * n)


def response(candidate_field):
    return HR * candidate_field - coupling * gamma_h(BR, candidate_field,
                                                       candidate_field)


E = response(field)
E_shifted = response(shifted)
assert E_shifted == E
F = E
first_order_on_shell = inner(GR, F, E) - inner(GR, F, F) / 2
square_action = inner(GR, E, E) / 2
assert first_order_on_shell == square_action
print("EXACT: auxiliary elimination gives 1/2 <E,E> and constant shifts leave E fixed")

# Exact Frechet derivative.  It is the ghost/Jacobian operator in the
# cohomological completion: J_E[sigma] eta=H eta-2g Gamma(sigma,eta).
epsilon_ring = PolynomialRing(R, "epsilon")
epsilon = epsilon_ring.gen()
field_eps = vector(epsilon_ring, field)
direction = vector(epsilon_ring,
                   [R((2 * index + 1) % 7 - 3) for index in range(n)])
BE = BR.change_ring(epsilon_ring)
HE = HR.change_ring(epsilon_ring)
response_eps = (HE * (field_eps + epsilon * direction)
                - epsilon_ring(coupling)
                * gamma_h(BE, field_eps + epsilon * direction,
                          field_eps + epsilon * direction))
jacobian_direction = (HE * direction
                      - 2 * epsilon_ring(coupling)
                      * gamma_h(BE, field_eps, direction))
assert vector(R, [entry[1] for entry in response_eps]) \
    == vector(R, jacobian_direction)
assert (H * ones
        - 2 * QQ(1) * gamma_h(B, vector(QQ, field.subs({coupling: 1, shift: 0})),
                              ones)) == 0
print("EXACT: J_E[sigma]eta=H eta-2g Gamma(sigma,eta); J_E[sigma]1=0")

# Concrete counterexample from receipt 168, now pushed through the action.
# The exponential transcription has the same quadratic and cubic terms, but its
# cubic-difference response changes the quartic action coefficient already.
indicator = basis[0]
indicator_response_coefficients = {
    order: exponential_coefficient(B, indicator, order)
    for order in range(1, 8)
}
A = H * indicator
Gamma = gamma_h(B, indicator, indicator)
assert indicator_response_coefficients[1] == A
assert indicator_response_coefficients[2] == -Gamma

auxiliary_action_coefficients = {
    0: inner(G, A, A) / 2,
    1: -inner(G, A, Gamma),
    2: inner(G, Gamma, Gamma) / 2,
}
exponential_action_coefficients = {}
for power in range(0, 7):
    total = QQ(0)
    for left_power in range(power + 1):
        right_power = power - left_power
        # Response coefficient at g^k has order k+1.
        total += inner(G,
                       indicator_response_coefficients[left_power + 1],
                       indicator_response_coefficients[right_power + 1])
    exponential_action_coefficients[power] = total / 2

assert auxiliary_action_coefficients == {0: QQ(3) / 2,
                                         1: -QQ(1) / 2,
                                         2: QQ(3) / 8}
assert exponential_action_coefficients[0] == QQ(3) / 2
assert exponential_action_coefficients[1] == -QQ(1) / 2
assert exponential_action_coefficients[2] == QQ(7) / 8
assert exponential_action_coefficients[3] == -QQ(1) / 8
print("INDICATOR EXACT auxiliary S coefficients g^0..g^2 =",
      [auxiliary_action_coefficients[k] for k in range(3)])
print("INDICATOR EXACT exponential S coefficients g^0..g^6 =",
      [exponential_action_coefficients[k] for k in range(7)])
print("EXACT COUNTEREXAMPLE: exponential and auxiliary squares first differ at quartic order,")
print("  coefficient 7/8 versus 3/8; exponential quintic coefficient is -1/8")

# Spectral vertices in the actual reversible level-167 basis.  If psi_a is a
# G-orthonormal H eigenmode with eigenvalue mu_a, define
#   C_abc=<psi_a,psi_b psi_c>_G,
#   T_abc=<psi_a,Gamma(psi_b,psi_c)>_G.
# Self-adjointness gives T_abc=(mu_b+mu_c-mu_a) C_abc/2.
mass_np = np.array([float(value) for value in mass], dtype=float)
D = np.diag(np.sqrt(mass_np))
D_inv = np.diag(1.0 / np.sqrt(mass_np))
B_np = np.array(B, dtype=float)
H_np = np.array(H, dtype=float)
h_np = D @ H_np @ D_inv
assert np.linalg.norm(h_np - h_np.T, ord=np.inf) < 1e-12
mu, y_modes = np.linalg.eigh(h_np)
order = np.argsort(mu)
mu = mu[order]
y_modes = y_modes[:, order]
psi = D_inv @ y_modes
assert np.linalg.norm(psi.T @ np.diag(mass_np) @ psi - np.eye(n), ord=np.inf) < 1e-11
assert abs(mu[0]) < 1e-12


def gamma_np(left, right):
    return np.array([
        0.5 * sum(B_np[row, column]
                  * (left[row] - left[column])
                  * (right[row] - right[column])
                  for column in range(n))
        for row in range(n)
    ])


C = np.zeros((n, n, n))
T = np.zeros((n, n, n))
for a in range(n):
    for b in range(n):
        for c in range(n):
            C[a, b, c] = np.dot(mass_np * psi[:, a], psi[:, b] * psi[:, c])
            T[a, b, c] = np.dot(mass_np * psi[:, a],
                                gamma_np(psi[:, b], psi[:, c]))

T_formula = np.zeros_like(T)
for a in range(n):
    for b in range(n):
        for c in range(n):
            T_formula[a, b, c] = 0.5 * (mu[b] + mu[c] - mu[a]) * C[a, b, c]
assert np.max(np.abs(T - T_formula)) < 2e-12


def kinematic(a, b, c):
    return (mu[a] * mu[b] + mu[a] * mu[c] + mu[b] * mu[c]
            - 0.5 * (mu[a]**2 + mu[b]**2 + mu[c]**2))


V3_direct = np.zeros_like(T)
V3_formula = np.zeros_like(T)
for a in range(n):
    for b in range(n):
        for c in range(n):
            V3_direct[a, b, c] = -2 * (mu[a] * T[a, b, c]
                                        + mu[b] * T[b, a, c]
                                        + mu[c] * T[c, a, b])
            V3_formula[a, b, c] = -2 * kinematic(a, b, c) * C[a, b, c]
assert np.max(np.abs(V3_direct - V3_formula)) < 2e-10
assert np.max(np.abs(V3_formula[0, :, :])) < 2e-10
print("NUMERICAL SPECTRAL IDENTITY: V3_abc=-2 A(mu_a,mu_b,mu_c) C_abc")
print("  max identity residual = %.3e" % np.max(np.abs(V3_direct - V3_formula)))
print("  max cubic vertex with one constant leg = %.3e" %
      np.max(np.abs(V3_formula[0, :, :])))

# Find an actual nonconstant coupled triple whose eigenvalue factor cannot be
# the Euclidean conserved-momentum Gram factor: for p+q+r=0 and mu=p^2,
# A=2[p^2 q^2-(p.q)^2] is nonnegative.
negative_candidates = []
all_candidates = []
for a in range(1, n):
    for b in range(a, n):
        for c in range(b, n):
            record = (abs(V3_formula[a, b, c]), a, b, c,
                      kinematic(a, b, c), C[a, b, c],
                      V3_formula[a, b, c])
            all_candidates.append(record)
            if kinematic(a, b, c) < -1e-8 and abs(C[a, b, c]) > 1e-8:
                negative_candidates.append(record)
assert negative_candidates
negative_candidates.sort(reverse=True)
all_candidates.sort(reverse=True)

record = negative_candidates[0]
_, a_neg, b_neg, c_neg, A_neg, C_neg, V_neg = record
print("EUCLIDEAN-GRAM COUNTEREXAMPLE (zero-based spectral indices):")
print("  (a,b,c)=(%d,%d,%d), mu=(%.12g, %.12g, %.12g)" %
      (a_neg, b_neg, c_neg, mu[a_neg], mu[b_neg], mu[c_neg]))
print("  A=%.12g < 0, C=%.12g, V3=%.12g" % (A_neg, C_neg, V_neg))

record = all_candidates[0]
_, a_max, b_max, c_max, A_max, C_max, V_max = record
print("LARGEST |V3| unordered nonconstant triple:")
print("  (a,b,c)=(%d,%d,%d), mu=(%.12g, %.12g, %.12g)" %
      (a_max, b_max, c_max, mu[a_max], mu[b_max], mu[c_max]))
print("  A=%.12g, C=%.12g, V3=%.12g" % (A_max, C_max, V_max))

# The square of the lowest nonconstant eigenmode spreads over several spectral
# channels.  There is no Brandt analogue of a unique p+q product mode.
product_coefficients = [(abs(C[m, 1, 1]), m, C[m, 1, 1]) for m in range(n)]
product_coefficients.sort(reverse=True)
active_product_channels = [entry for entry in product_coefficients if entry[0] > 1e-8]
assert len(active_product_channels) > 1
print("PRODUCT-CLOSURE TEST: psi_1^2 has %d spectral components above 1e-8" %
      len(active_product_channels))
for _, mode, coefficient in active_product_channels:
    print("  mode %2d mu=% .12g coefficient=% .12g" %
          (mode, mu[mode], coefficient))

# Quartic contact vertex.  With W_ab,cd=<Gamma(a,b),Gamma(c,d)>, the fourth
# derivative of (g^2/2)||Gamma(sigma,sigma)||^2 is
# 4g^2(W_ab,cd+W_ac,bd+W_ad,bc).
W = np.zeros((n, n, n, n))
for a in range(n):
    for b in range(n):
        gamma_ab = gamma_np(psi[:, a], psi[:, b])
        for c in range(n):
            for d in range(n):
                gamma_cd = gamma_np(psi[:, c], psi[:, d])
                W[a, b, c, d] = np.dot(mass_np * gamma_ab, gamma_cd)


def quartic_vertex(a, b, c, d):
    return 4 * (W[a, b, c, d] + W[a, c, b, d] + W[a, d, b, c])


assert max(abs(quartic_vertex(0, b, c, d))
           for b in range(n) for c in range(n) for d in range(n)) < 2e-9
print("QUARTIC: V4(1,1,1,1)=%.12g; max vertex with constant leg=%.3e" %
      (quartic_vertex(1, 1, 1, 1),
       max(abs(quartic_vertex(0, b, c, d))
           for b in range(n) for c in range(n) for d in range(n))))

# The Chapter-10 FCC spatial symbol.  For the 12 face diagonals d, define the
# normalized Laplacian symbol h_a(p)=sum_d[1-cos(a p.d)]/(4a^2), since the
# chapter has 12-E(k)=4|k|^2+O(k^4).  The limit is p^2.
fcc_directions = []
for zero_coordinate in range(3):
    other = [index for index in range(3) if index != zero_coordinate]
    for sign_left in (-1, 1):
        for sign_right in (-1, 1):
            direction = [0, 0, 0]
            direction[other[0]] = sign_left
            direction[other[1]] = sign_right
            fcc_directions.append(vector(ZZ, direction))
assert len(fcc_directions) == 12
second_moment = sum((d.column() * d.row()) for d in fcc_directions)
assert second_moment == 8 * identity_matrix(ZZ, 3)

p1, p2, p3 = SR.var("p1 p2 p3")
p = vector(SR, [p1, p2, p3])
fourth_moment = expand(sum((p * d)**4 for d in fcc_directions))
expected_fourth = 8 * (p1**4 + p2**4 + p3**4) \
    + 24 * (p1**2 * p2**2 + p1**2 * p3**2 + p2**2 * p3**2)
assert expand(fourth_moment - expected_fourth) == 0
print("FCC EXACT MOMENTS: sum d d^T=8I and")
print("  sum(p.d)^4 =", fourth_moment)
print("  h_a(p)=p^2-a^2 sum(p.d)^4/96+O(a^4)")
print("  Hence the inversion-symmetric FCC exponential response differs from")
print("  H_a sigma-g Gamma only by O(a^2) for a fixed smooth field.")

print("ALL ASSERTIONS PASSED")

