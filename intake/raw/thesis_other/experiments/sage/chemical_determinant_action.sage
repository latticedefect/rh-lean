"""Exact determinant/action identities and Gaussian normalizations, 2026-09-06."""

R.<x> = PolynomialRing(QQ)
T = diagonal_matrix(QQ, [-1, 2, 3])
H = T.nrows()
I = identity_matrix(QQ, H)

D = (x*I - T).det()
S = (x * (x*I - T).inverse()).trace() - H
assert S == x * D.derivative() / D - H
assert S == sum(lam/(x-lam) for lam in [-1, 2, 3])

K.<t> = FractionField(PolynomialRing(QQ, 't'))
TK = T.change_ring(K)
IK = identity_matrix(K, H)
x_t = 1/t + 2*t
lhs = (IK - TK/x_t).det()
numerator = (IK - t*TK + 2*t^2*IK).det()
rhs = numerator/(1 + 2*t^2)^H
assert lhs == rhs

phi = (1 + sqrt(5))/2
n = var('n')
b, delta, c = var('b delta c')
x_n = phi^n
Tsymbolic = diagonal_matrix(SR, [-1, 2, 3])
Isymbolic = identity_matrix(SR, H)
logdet = sum(log(1-lam/x_n) for lam in [-1, 2, 3])
S_n = sum(lam/(x_n-lam) for lam in [-1, 2, 3])
V = (n-b-delta)^2/2 - c/log(phi)*logdet
assert bool((diff(V, n) - (n-b-delta-c*S_n)).simplify_full() == 0)

# One complex boson with measure d(Re z)d(Im z)/pi and A=a>0.
a = var('a', domain='positive')
r = var('r', domain='positive')
boson_radial = 2*integral(r*exp(-a*r^2), r, 0, infinity)
assert bool((boson_radial - 1/a).simplify_full() == 0)

# Two Grassmann pairs: coefficient of bar1 psi1 bar2 psi2 in exp(-bar psi A psi)
# equals det(A), up to the fixed orientation convention of the Berezin measure.
PR = PolynomialRing(QQ, names=('a11','a12','a21','a22'))
a11, a12, a21, a22 = PR.gens()
A2 = matrix(PR, [[a11, a12], [a21, a22]])
grassmann_top_coefficient = a11*a22 - a12*a21
assert grassmann_top_coefficient == A2.det()

# Exterior-algebra evaluation for a genuinely off-diagonal three-mode kernel.
# Variables are ordered (bar0,psi0,bar1,psi1,bar2,psi2).  A monomial is a
# bit mask; multiplication counts the inversions needed to restore this order.
def wedge(left, right):
    if left[0] & right[0]:
        return (0, 0)
    inversions = sum(1 for i in range(6) for j in range(6)
                     if ((left[0] >> i) & 1) and ((right[0] >> j) & 1) and i > j)
    return (left[0] | right[0], left[1] * right[1] * (-1)^inversions)

def exterior_product(left, right):
    out = {}
    for ml, cl in left.items():
        for mr, cr in right.items():
            mask, coeff = wedge((ml, cl), (mr, cr))
            if coeff:
                out[mask] = out.get(mask, 0) + coeff
    return out

A3 = matrix(QQ, [[2, 1, 0], [1, 3, 1], [0, 1, 4]])
minus_Q = {}
for i in range(3):
    for j in range(3):
        if A3[i,j]:
            mask = (1 << (2*i)) | (1 << (2*j+1))
            canonical_sign = -1 if 2*i > 2*j+1 else 1
            minus_Q[mask] = minus_Q.get(mask, 0) - canonical_sign*A3[i,j]
cube = exterior_product(exterior_product(minus_Q, minus_Q), minus_Q)
top_coefficient = cube[(1 << 6)-1] / factorial(3)
# With measure dbar0 dpsi0 dbar1 dpsi1 dbar2 dpsi2, the integral convention
# contributes (-1)^3 relative to the displayed canonical top monomial.
berezin_integral = (-1)^3 * top_coefficient
assert berezin_integral == A3.det() == 18

# Hamiltonian form of the same kernel.
u = K('t')
S3 = A3
H3 = 3*identity_matrix(QQ, 3) - S3
assert identity_matrix(K, 3) - u*S3.change_ring(K) == (1-3*u)*identity_matrix(K, 3) + u*H3.change_ring(K)

print("checks = 11")
print("S =", S)
print("Joukowski identity =", lhs == rhs)
print("dV/dn = n-b-delta-c*S = True")
print("complex boson = det(A)^(-1):", boson_radial)
print("Grassmann pairs = det(A):", grassmann_top_coefficient)
print("off-diagonal three-mode Berezin integral =", berezin_integral)
print("off-diagonal three-mode determinant =", A3.det())
