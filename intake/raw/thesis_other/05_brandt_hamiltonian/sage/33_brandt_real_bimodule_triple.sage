"""
Brandt graph: real bimodule spectral-triple amplification
==========================================================

The earlier tests of J=W used only one copy of the vertex representation and
found that the order-one condition failed.  This receipt tests the standard
bimodule cure: keep separate left and opposite algebra indices, and double for
particle/antiparticle and chirality.

The algebra is still A_B=C(V), not the Standard Model algebra.  The resulting
finite real triple is deliberately reducible and amplified; it is a proof that
the graph order-one obstruction is representational, not a proof of an SM
finite geometry.

Particle sectors:
    P+ = H_V tensor H_V,     P- = H_E tensor H_V.
Antiparticle sectors:
    A+ = H_V tensor H_E,     A- = H_V tensor H_V.

D changes the first graph coordinate on P and the second graph coordinate on
A.  J conjugates and exchanges the two tensor coordinates/sectors.  Thus every
matrix element of [D,pi(a)] holds the opposite index fixed, proving
[[D,pi(a)],pi^o(b)]=0 for all a,b in C(V).

Two gradings are possible on this amplified module:
  gamma_6: J gamma = -gamma J  (KO-sign pattern 6 when J^2=JD=+1),
  gamma_0: J gamma = +gamma J  (KO-sign pattern 0 when J^2=JD=+1).
The receipt also tests the metric-dimension-zero orientability and Poincare
duality conditions.  Both gradings fail orientability for this algebra/module:
states with the same left/right algebra labels occur with opposite chirality.
The KO6 intersection form is necessarily degenerate (and is checked exactly).
Irreducibility and Standard Model representation content are not asserted.

Engine: SageMath >= 10
Tier: exact finite-dimensional construction
"""

B = matrix(QQ, BrandtModule(167).hecke_matrix(2))
n = B.nrows()
I = identity_matrix(QQ, n)
L = 3*I-B

# Detailed balance and the exact weighted incidence operator.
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

# Basis labels.  Each state carries a left algebra label, an opposite/right
# label, a Hilbert weight, and one of four sector names.
basis = []

for i in range(n):
    for k in range(n):
        basis.append(("P+", i, k))
for e,(i,j) in enumerate(edges):
    for k in range(n):
        basis.append(("P-", e, k))
for k in range(n):
    for e,(i,j) in enumerate(edges):
        basis.append(("A+", k, e))
for k in range(n):
    for i in range(n):
        basis.append(("A-", k, i))

index = {state:q for q,state in enumerate(basis)}
dim = len(basis)
assert dim == 2*n*(n+m) == 1590

def left_label(state):
    s,x,y = state
    if s == "P+":
        return x
    if s == "P-":
        return edges[x][0]  # source action on an oriented edge
    return x                # spectator coordinate on antiparticles

def weight(state):
    s,x,y = state
    if s == "P+":
        return mu[x]*mu[y]
    if s == "P-":
        return ge[x]*mu[y]
    if s == "A+":
        return mu[x]*ge[y]
    return mu[x]*mu[y]

def jmap(state):
    s,x,y = state
    if s == "P+":
        return ("A-", y, x)
    if s == "P-":
        return ("A+", y, x)
    if s == "A+":
        return ("P-", y, x)
    return ("P+", y, x)

def right_label(state):
    # pi^o(b)=J pi(b)^* J^-1 is evaluation at this label.
    return left_label(jmap(state))

assert all(jmap(jmap(x)) == x for x in basis)
assert all(weight(jmap(x)) == weight(x) for x in basis)
assert set(left_label(x) for x in basis) == set(range(n))

# Store all nonzero matrix coefficients D[target,source].
transitions = {}
def put(target, source, coeff):
    if coeff:
        transitions[(target,source)] = coeff

for e,(i,j) in enumerate(edges):
    for k in range(n):
        for v in range(n):
            put(("P-",e,k), ("P+",v,k), d[e,v])
            put(("P+",v,k), ("P-",e,k), dstar[v,e])
            put(("A+",k,e), ("A-",k,v), d[e,v])
            put(("A-",k,v), ("A+",k,e), dstar[v,e])

# Weighted self-adjointness: G D = D^T G, checked coefficient by coefficient.
for (target,source),coeff in transitions.items():
    reverse = transitions.get((source,target), 0)
    assert weight(target)*coeff == weight(source)*reverse

# J is antiunitary, real on this basis, and commutes with D.
for (target,source),coeff in transitions.items():
    assert transitions.get((jmap(target),jmap(source)), 0) == coeff

# Exact order-zero and order-one conditions.  Diagonal left and right actions
# commute.  For every nonzero D coefficient, either its left labels or its
# right labels agree; this is equivalent to
# (a_s-a_t)(b^o_s-b^o_t)D_ts=0 for every a,b in C(V).
for (target,source),coeff in transitions.items():
    assert (left_label(target) == left_label(source)
            or right_label(target) == right_label(source))

# D is odd for either grading.  The two J-gamma signs give KO0 or KO6.
gamma6 = {"P+":1, "P-":-1, "A+":1, "A-":-1}
gamma0 = {"P+":1, "P-":-1, "A+":-1, "A-":1}
for grading in [gamma6,gamma0]:
    for (target,source),coeff in transitions.items():
        assert grading[target[0]] == -grading[source[0]]
assert all(gamma6[jmap(x)[0]] == -gamma6[x[0]] for x in basis)
assert all(gamma0[jmap(x)[0]] ==  gamma0[x[0]] for x in basis)

# In metric dimension zero an orienting Hochschild cycle has represented form
# sum pi(a_q) pi^o(b_q), hence its diagonal value can depend only on the pair
# (left_label,right_label).  Opposite gamma signs at the same pair are an exact
# obstruction.  Here every one of the n^2 label pairs conflicts.
def orientability_conflicts(grading):
    signs = {}
    for state in basis:
        pair = (left_label(state), right_label(state))
        signs.setdefault(pair, set()).add(grading[state[0]])
    return sorted(pair for pair,values in signs.items() if len(values) > 1)

conflicts6 = orientability_conflicts(gamma6)
conflicts0 = orientability_conflicts(gamma0)
assert len(conflicts6) == n^2
assert len(conflicts0) == n^2

# K_0(C^n)=Z^n.  For minimal projections p_i the finite intersection matrix is
# Q_ij=Tr(gamma pi(p_i) pi^o(p_j)).  Degeneracy violates Poincare duality.
def intersection_matrix(grading):
    Q = matrix(ZZ, n, n, 0)
    for state in basis:
        Q[left_label(state),right_label(state)] += grading[state[0]]
    return Q

Q6 = intersection_matrix(gamma6)
Q0 = intersection_matrix(gamma0)
assert Q6.transpose() == -Q6
assert Q6.rank() < n

# On every spectator k, D^2 on P+ is exactly L; likewise D^2 on A-.
assert dstar*d == L

print("="*72)
print("BRANDT REAL BIMODULE TRIPLE: EXACT CHECK")
print("="*72)
print("A_B                              : C(V) = C^15")
print("vertices / oriented edges        : %d / %d" % (n,m))
print("total amplified Hilbert dimension:", dim)
print("faithful left representation     : PASS")
print("J^2 = +1 and J antiunitary       : PASS")
print("J D = D J                        : PASS")
print("order-zero condition             : PASS")
print("order-one condition              : PASS")
print("gamma D = -D gamma               : PASS")
print("KO6 signs (+,+,-)                : PASS")
print("KO0 signs (+,+,+)                : PASS")
print("D^2 on particle vertex sector   : (3I-B) tensor I_15")
print("orientability, KO6 / KO0          : FAIL (%d / %d conflicting label pairs)" %
      (len(conflicts6),len(conflicts0)))
print("intersection ranks, KO6 / KO0    : %d / %d (matrix size %d)" %
      (Q6.rank(),Q0.rank(),n))
print("Poincare duality, KO6            : FAIL (degenerate intersection form)")
print("SM algebra and fermion module    : NOT CLAIMED")
print("ALL CORE REAL-TRIPLE CHECKS PASSED")
