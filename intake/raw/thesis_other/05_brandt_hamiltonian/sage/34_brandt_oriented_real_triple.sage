"""
Minimal oriented Brandt-graph real spectral triple
==================================================

This receipt upgrades the 53-dimensional complex graph triple to a real even
KO-dimension-zero triple.  The key is to use both orientations of every
non-loop support edge:

  * pi(a) evaluates a at the source of an edge;
  * pi^o(b)=J pi(b)^* J^-1 evaluates b at the target;
  * J fixes vertices and sends an edge (i,j) to -(j,i), with conjugation;
  * gamma is +1 on vertices and -1 on oriented edges.

The minus sign in J on edges compensates the sign reversal of the incidence
differential.  The order-one condition then holds coefficient by coefficient:
each incidence coefficient preserves either its left/source label or its
right/target label.  The represented Hochschild zero-cycle

  sum_i p_i tensor p_i^o - sum_(i,j in E) p_i tensor p_j^o

is exactly gamma.  The finite intersection matrix is checked for
nondegeneracy.  No Standard Model algebra or fermion representation is
claimed.

Engine: SageMath >= 10
Tier: exact finite-dimensional construction
"""

B = matrix(QQ, BrandtModule(167).hecke_matrix(2))
n = B.nrows()
I = identity_matrix(QQ, n)
L = 3*I-B

# Reversible vertex measure and weighted oriented incidence differential.
r = [None]*n
r[0] = QQ(1)
changed = True
while changed:
    changed = False
    for i in range(n):
        for j in range(n):
            if r[i] is not None and r[j] is None and B[i,j] and B[j,i]:
                r[j] = r[i]*B[j,i]/B[i,j]
                changed = True
rmin = min(r)
r = [x/rmin for x in r]
mu = [1/x for x in r]
Gv = diagonal_matrix(QQ, mu)

edges = [(i,j) for i in range(n) for j in range(n)
         if i != j and B[i,j] != 0]
m = len(edges)
edge_index = {edge:q for q,edge in enumerate(edges)}
assert all((j,i) in edge_index for i,j in edges)

d = matrix(QQ, m, n, 0)
ge = []
for e,(i,j) in enumerate(edges):
    cij = mu[i]*B[i,j]
    assert cij == mu[j]*B[j,i]
    d[e,i] = -1
    d[e,j] = 1
    ge.append(cij/2)
Ge = diagonal_matrix(QQ, ge)
dstar = Gv.inverse()*d.transpose()*Ge
assert dstar*d == L
assert d.rank() == n-1
dirac_kernel_dimension = (n+m)-2*d.rank()
assert dirac_kernel_dimension == 25

basis = [("V",i) for i in range(n)] + [("E",i,j) for i,j in edges]
assert len(basis) == n+m == 53

def left_label(state):
    return state[1]

def right_label(state):
    if state[0] == "V":
        return state[1]
    return state[2]

def weight(state):
    if state[0] == "V":
        return mu[state[1]]
    return ge[edge_index[(state[1],state[2])]]

def jmap(state):
    if state[0] == "V":
        return state
    return ("E",state[2],state[1])

def jsign(state):
    return 1 if state[0] == "V" else -1

def gamma(state):
    return 1 if state[0] == "V" else -1

assert all(jmap(jmap(x)) == x for x in basis)
assert all(jsign(x)*jsign(jmap(x)) == 1 for x in basis)
assert all(weight(jmap(x)) == weight(x) for x in basis)

# Nonzero coefficients D[target,source].
transitions = {}
def put(target, source, coeff):
    if coeff:
        transitions[(target,source)] = coeff

for e,(i,j) in enumerate(edges):
    edge = ("E",i,j)
    for v in range(n):
        put(edge, ("V",v), d[e,v])
        put(("V",v), edge, dstar[v,e])

# D is self-adjoint for the weighted inner product.
for (target,source),coeff in transitions.items():
    reverse = transitions.get((source,target), 0)
    assert weight(target)*coeff == weight(source)*reverse

# J is antiunitary, J^2=+1, JD=DJ, J gamma=gamma J.
for (target,source),coeff in transitions.items():
    jt,js = jmap(target),jmap(source)
    assert transitions.get((jt,js), 0) == jsign(target)*jsign(source)*coeff
assert all(gamma(jmap(x)) == gamma(x) for x in basis)

# D is odd.
for (target,source),coeff in transitions.items():
    assert gamma(target) == -gamma(source)

# Order zero is automatic for diagonal source/target evaluation.  Order one is
# equivalent to preservation of at least one label at each nonzero D entry.
for (target,source),coeff in transitions.items():
    assert (left_label(target) == left_label(source)
            or right_label(target) == right_label(source))

# Orientability in metric dimension zero.  The displayed 0-cycle gives +1 on
# diagonal (vertex) pairs and -1 on every oriented non-loop edge pair.
cycle_value = {}
for i in range(n):
    cycle_value[(i,i)] = cycle_value.get((i,i),0) + 1
for i,j in edges:
    cycle_value[(i,j)] = cycle_value.get((i,j),0) - 1
for state in basis:
    assert cycle_value[(left_label(state),right_label(state))] == gamma(state)

# Poincare duality: Q_ij=Tr(gamma pi(p_i)pi^o(p_j)).
Q = matrix(ZZ, n, n, 0)
for state in basis:
    Q[left_label(state),right_label(state)] += gamma(state)
assert Q == I - matrix(ZZ, n, n,
                       lambda i,j: 1 if i != j and B[i,j] != 0 else 0)
assert Q.rank() == n
assert Q.det() != 0

print("="*72)
print("MINIMAL ORIENTED BRANDT REAL TRIPLE: EXACT CHECK")
print("="*72)
print("A_B                              : C(V) = C^15")
print("vertices / oriented edges        : %d / %d" % (n,m))
print("Hilbert dimension                :", n+m)
print("D^2 on vertex sector            : 3I-B exactly")
print("rank(d) / dim ker(D)             : %d / %d" %
      (d.rank(),dirac_kernel_dimension))
print("faithful source representation   : PASS")
print("opposite action at edge targets  : PASS")
print("J^2 = +1 and J antiunitary       : PASS")
print("J D = D J                        : PASS")
print("J gamma = gamma J                : PASS")
print("order-zero condition             : PASS")
print("order-one condition              : PASS")
print("Hochschild 0-cycle = gamma       : PASS")
print("intersection rank / determinant  : %d / %s" % (Q.rank(),Q.det()))
print("Poincare duality                 : PASS")
print("KO-sign pattern                  : 0 = (+,+,+)")
print("SM algebra and fermion module    : NOT CLAIMED")
print("ALL STATED REAL-TRIPLE CHECKS PASSED")
