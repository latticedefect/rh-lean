"""Exact local positive-weight moment repair for a 58-neighbor window set."""

from itertools import combinations_with_replacement
from sage.all import AA, QQ, QuadraticField, RootSystem, matrix, vector, identity_matrix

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
r0 = vector(K, [1, 1, 0, 0, 0, 0, 0, 0])
roots = [vector(K, r) for r in RootSystem(["E", 8]).ambient_space().roots()]
y = [R*r for r in roots if AA((P*(r0+r))*(P*(r0+r))) < 3]
N = len(y)
assert N == 58

inner = [v for v in y if v*v == 4]
outer = [v for v in y if v*v == 6+2*s5]
assert (len(inner), len(outer)) == (13, 45)
drift_inner = sum(inner, vector(K, [0]*4))
drift_outer = sum(outer, vector(K, [0]*4))
shell_ratio = (1+37*s5)/58
assert shell_ratio*drift_inner+drift_outer == vector(K, [0]*4)
shell_M2 = shell_ratio*sum((v.column()*v.row() for v in inner),matrix(K,4,4))
shell_M2 += sum((v.column()*v.row() for v in outer),matrix(K,4,4))
assert shell_M2[0, 1] == (669+161*s5)/58
shell_M4_defect = shell_ratio*sum(v[0]**4-3*v[0]**2*v[1]**2 for v in inner)
shell_M4_defect += sum(v[0]**4-3*v[0]**2*v[1]**2 for v in outer)
assert shell_M4_defect == (2215+871*s5)/29

# Unknowns are 58 nonnegative direction weights, second-moment
# scalar b, and fourth-moment scalar a. Build all independent
# symmetric-tensor component equations over Q(sqrt(5)).
rows = [[K(1)]*N+[K(0),K(0)]]
rhs = [K(1)]
for i in range(4):
    rows.append([v[i] for v in y]+[0,0]); rhs.append(K(0))
for i in range(4):
    for j in range(i,4):
        rows.append([v[i]*v[j] for v in y]+[-K(i==j),0])
        rhs.append(K(0))
for i,j,k,l in combinations_with_replacement(range(4),4):
    iso = K((i==j and k==l)+(i==k and j==l)+(i==l and j==k))
    rows.append([v[i]*v[j]*v[k]*v[l] for v in y]+[0,-iso])
    rhs.append(K(0))
A = matrix(K, rows)
b = vector(K, rhs)
assert A.nrows() == 50 and A.ncols() == 60 and A.rank() == 50
pivots = list(A.echelon_form().pivots())
free = [i for i in range(N+2) if i not in pivots]
assert free == [48,49,50,51,52,53,55,56,57,59]

# A rational choice of the ten free coordinates, found from a
# numerical interior point and then verified entirely exactly.
free_values = vector(K, [
    QQ(23189)/1000000, QQ(6409)/500000,
    QQ(6409)/1000000, QQ(6409)/1000000,
    QQ(21497)/500000, QQ(7317)/200000,
    QQ(6409)/1000000, QQ(6409)/1000000,
    QQ(6409)/1000000, QQ(841481)/200000,
])
pivot_values = A.matrix_from_columns(pivots).solve_right(
    b-A.matrix_from_columns(free)*free_values
)
solution = [K(0)]*(N+2)
for i, value in zip(pivots,pivot_values): solution[i] = value
for i, value in zip(free,free_values): solution[i] = value
assert A*vector(K,solution) == b
assert all(AA(weight) > QQ(1)/200 for weight in solution[:N])
assert AA(solution[N]) > 0 and AA(solution[N+1]) > 0

print("two-shell positive ratio cancels drift but not anisotropy: PASS")
print("58 strictly positive local weights solve all 50 exact moment equations: PASS")
print("every certified direction weight exceeds 1/200: PASS")
