"""Exact shell formulas for internal-window-averaged projected moments."""

from sage.all import QQ, QuadraticField, RootSystem, matrix, vector, identity_matrix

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
inner = [R*r for r in roots if (R*r)*(R*r) == 4]
outer = [R*r for r in roots if (R*r)*(R*r) == 4*phi**2]
assert len(inner) == len(outer) == 120
assert all((P*r)*(P*r) == 4 for r in roots if (R*r)*(R*r)==4)
assert all((P*r)*(P*r) == 6-2*s5 for r in roots
           if (R*r)*(R*r)==4*phi**2)
assert sum(inner, vector(K, [0]*4)) == vector(K, [0]*4)
assert sum(outer, vector(K, [0]*4)) == vector(K, [0]*4)
M2in = sum((v.column()*v.row() for v in inner),matrix(K,4,4))
M2out = sum((v.column()*v.row() for v in outer),matrix(K,4,4))
assert M2in == 120*identity_matrix(K,4)
assert M2out == 120*phi**2*identity_matrix(K,4)

def fourth(vectors,i,j,k,l):
    return sum(v[i]*v[j]*v[k]*v[l] for v in vectors)
for i in range(4):
    for j in range(4):
        for k in range(4):
            for l in range(4):
                iso = (int(i==j and k==l)+int(i==k and j==l)
                       +int(i==l and j==k))
                assert fourth(inner,i,j,k,l)==80*iso
                assert fourth(outer,i,j,k,l)==80*phi**4*iso

# p_in and p_out are overlap-volume probabilities for a radial
# internal window; the averaged moments are shell-weighted.
S = K['p_in','p_out']
pin,pout = S.gens()
assert pin*M2in+pout*M2out == 120*(pin+phi**2*pout)*identity_matrix(S,4)
assert 60*(1+phi**2) == 30*(5+s5)

print("perpendicular displacement length is constant on each 120-root shell: PASS")
print("each shell has zero odd and isotropic second/fourth moments: PASS")
print("radial-window average has isotropic, window-dependent normalization: PASS")
