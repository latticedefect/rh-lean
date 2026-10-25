"""Exact finite Dirichlet corrector energy on the E8 ball-window patch."""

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
origin = vector(K, [0]*8)
r0 = vector(K, [1, 1, 0, 0, 0, 0, 0, 0])

def accepted(v):
    return AA((P*v)*(P*v)) < 3

def neighbors(v):
    return [v+r for r in roots if accepted(v+r)]

assert accepted(origin) and accepted(r0)
n0 = neighbors(origin)
n1 = neighbors(r0)
assert len(n0) == 120 and len(n1) == 58
assert r0 in n0 and origin in n1

m10 = sum((R*(u-origin) for u in n0), vector(K, [0]*4))
m11 = sum((R*(u-r0) for u in n1), vector(K, [0]*4))
assert m10 == vector(K, [0]*4)
d = m11[0]
assert d == 4*s5-7 and AA(d) > 0

# Only the two marked vertices vary. Every other neighbor is fixed
# to the affine coordinate u_aff(v)=(Rv)_0. The shared edge is
# counted once in the exact Dirichlet energy difference.
S = K['x0','x1']
x0,x1 = S.gens()
interior = [(origin,x0,n0),(r0,x1,n1)]
delta_energy = S(0)
for v, xv, nbs in interior:
    for u in nbs:
        if v == r0 and u == origin:
            continue
        xu = x0 if u == origin else (x1 if u == r0 else S(0))
        base = (R*v)[0]-(R*u)[0]
        delta_energy += ((base+xv-xu)**2-base**2)/2
assert delta_energy == 60*x0**2-x0*x1+29*x1**2-d*x1

Lii = matrix(K, [[120,-1],[-1,58]])
optimal = Lii.solve_right(vector(K,[0,d]))
assert optimal[0] == d/6959 and optimal[1] == 120*d/6959
reduction = 60*d**2/6959
assert delta_energy(x0=optimal[0],x1=optimal[1]) == -reduction
assert AA(reduction) > 0

print("actual 120/58-neighbor patch has nonstationary affine coordinate: PASS")
print("two-vertex corrector lowers Dirichlet energy by 60*d^2/6959: PASS")
