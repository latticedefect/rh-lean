"""Exact local-moment control for a compact centered E8 cut-and-project window."""

from sage.all import AA, QQ, QuadraticField, RootSystem, matrix, vector

K = QuadraticField(5, "s5")
s5 = K.gen()
phi = (1+s5)/2
phi_bar = (1-s5)/2
R = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi**2, 1/phi],
])
P = matrix(K, [
    [1, phi_bar, 0, -1, phi_bar, 0, 0, 0],
    [phi_bar, 0, 1, phi_bar, 0, -1, 0, 0],
    [0, 1, phi_bar, 0, -1, phi_bar, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_bar**2, 1/phi_bar],
])
roots = [vector(K, r) for r in RootSystem(["E", 8]).ambient_space().roots()]
r0 = vector(K, [1, 1, 0, 0, 0, 0, 0, 0])
assert r0 in roots
assert AA((P*r0)*(P*r0)) < 3

def local_moments(vertex):
    w = P*vertex
    assert all((w+P*r)*(w+P*r) != 3 for r in roots)
    chosen = [r for r in roots if AA((w+P*r)*(w+P*r)) < 3]
    y = [R*r for r in chosen]
    m1 = sum(y, vector(K, [0]*4))
    m2 = sum((v.column()*v.row() for v in y), matrix(K, 4, 4))
    m40000 = sum(v[0]**4 for v in y)
    m40011 = sum(v[0]**2*v[1]**2 for v in y)
    return len(chosen), m1, m2, m40000-3*m40011

origin = vector(K, [0]*8)
n0, drift0, m20, defect40 = local_moments(origin)
n1, drift1, m21, defect41 = local_moments(r0)
assert n0 == 120 and drift0 == vector(K, [0]*4)
assert m20 == (180+60*s5)*matrix.identity(K, 4)
assert defect40 == 0
assert n1 == 58
assert drift1[0] == 4*s5-7 and drift1 != vector(K, [0]*4)
assert m21[0, 0] == 87+28*s5
assert m21[1, 1] == (161+45*s5)/2
assert m21[0, 1] == (13+11*s5)/2
assert defect41 == (139+69*s5)/2

print("centered ball accepts 120 isotropic root neighbors at origin: PASS")
print("accepted off-center root has 58 neighbors and nonzero drift: PASS")
print("off-center second and fourth projected moments are anisotropic: PASS")
