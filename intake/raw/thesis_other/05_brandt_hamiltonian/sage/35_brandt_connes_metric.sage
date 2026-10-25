"""
Numerical Connes metric of the minimal oriented Brandt real triple
=================================================================

For a real vertex function a, the source representation gives

  ||[D,pi(a)]||^2 = max_j 1/2 sum_{i != j} B[j,i](a_j-a_i)^2.

This receipt solves the resulting finite convex optimization problem for every
pair of vertices.  The spectral-triple construction itself is exact in receipt
34; the distances here are numerical SLSQP solutions and are labelled as such.

Engine: SageMath >= 10 with SciPy
Tier: numerical exploration
"""

import numpy as np
from scipy.optimize import minimize

Bq = matrix(QQ, BrandtModule(167).hecke_matrix(2))
n = Bq.nrows()
B = np.array(Bq, dtype=float)

# Exact shortest-edge certificate.  Vertex 11 has only the multiplicity-three
# non-loop neighbor 2, so its local constraint gives
# |a_11-a_2| <= sqrt(2/3).  Setting only a_11 to sqrt(2/3) is feasible, hence
# equality is attained.
K.<sqrt6> = QuadraticField(6)
shortest_exact = sqrt6/3
assert shortest_exact^2 == QQ(2)/3
exact_witness = [K(0)]*n
exact_witness[11] = shortest_exact
exact_energies = [
    sum(QQ(1)/2*Bq[j,i]*(exact_witness[j]-exact_witness[i])^2
        for i in range(n) if i != j)
    for j in range(n)
]
assert max(exact_energies) == 1

def local_energy(x):
    return np.array([
        0.5*sum(B[j,i]*(x[j]-x[i])**2 for i in range(n) if i != j)
        for j in range(n)
    ])

def constraint_jacobian(x):
    jac = np.zeros((n,n))
    for j in range(n):
        for i in range(n):
            if i != j and B[j,i]:
                delta = x[j]-x[i]
                jac[j,j] -= B[j,i]*delta
                jac[j,i] += B[j,i]*delta
    return jac

def distance(p,q):
    # Translation invariance is removed by a_q=0.
    bounds = [(-100.0,100.0)]*n
    bounds[q] = (0.0,0.0)
    cons = {"type":"ineq", "fun":lambda x: 1.0-local_energy(x),
            "jac":constraint_jacobian}
    objective = lambda x: -(x[p]-x[q])
    objective_jac = np.zeros(n)
    objective_jac[p] = -1
    objective_jac[q] = 1
    start = np.zeros(n)
    start[p] = 0.1
    result = minimize(objective, start, jac=lambda x:objective_jac, method="SLSQP",
                      bounds=bounds, constraints=cons,
                      options={"ftol":1e-9, "maxiter":5000, "disp":False})
    if not result.success:
        raise RuntimeError("distance optimization failed for (%d,%d): %s" %
                           (p,q,result.message))
    if max(local_energy(result.x)) > 1+2e-7:
        raise RuntimeError("infeasible distance solution for (%d,%d)" % (p,q))
    return -result.fun

dist = np.zeros((n,n))
for p in range(n):
    for q in range(p):
        dist[p,q] = dist[q,p] = distance(p,q)

# Triangle inequalities are a useful numerical consistency check.
max_triangle_defect = max(
    dist[i,k]-dist[i,j]-dist[j,k]
    for i in range(n) for j in range(n) for k in range(n)
)
assert max_triangle_defect < 2e-6

pairs = [(dist[i,j],i,j) for i in range(n) for j in range(i)]
nearest = min(pairs)
diameter = max(pairs)
assert abs(nearest[0]-float(shortest_exact)) < 2e-8
support = [d for d,i,j in pairs if Bq[i,j] or Bq[j,i]]
nonsupport = [d for d,i,j in pairs if not (Bq[i,j] or Bq[j,i])]

print("="*72)
print("BRANDT CONNES METRIC: NUMERICAL EXPLORATION")
print("="*72)
print("seminorm formula                 : max_j 1/2 sum_i B_ji |a_j-a_i|^2")
print("translation kernel               : constants only (connected graph)")
print("minimum nonzero distance         : sqrt(2/3) = %.12f at pair (%d,%d)" % nearest)
print("metric diameter                  : %.12f at pair (%d,%d)" % diameter)
print("mean support-edge distance       : %.12f" % np.mean(support))
print("mean non-edge distance           : %.12f" % np.mean(nonsupport))
print("max triangle defect              : %.3e" % max_triangle_defect)
print("distance matrix (12 digits):")
for row in dist:
    print(" ".join("%.12f" % x for x in row))
