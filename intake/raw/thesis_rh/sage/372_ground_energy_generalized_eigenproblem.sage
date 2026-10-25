"""
groundEnergy as a generalized eigenvalue problem. 2026-09-21.

Both quadratic forms are graph Laplacians on the same grid:
  E(f)   = sum_{i<j} Phi_i Phi_j nu_ij (f_i - f_j)^2,  nu = kappa*h^2 + atoms*h
  Var(f) = sum_{i<j} rho_i rho_j h^2 (f_i - f_j)^2
f is supported in [-a,a] (Dirichlet outside), a = log(x)/2.
The sharp constant is  min_f E(f)/Var(f)  =  smallest generalized eigenvalue.
RH in Polya form needs this >= 1/8 for every level x.
"""
import json, time, math
import numpy as np
from scipy.linalg import eigh

RR = RealField(80); PI = RR(pi)
H = float(0.01); W = float(3.0)
N = int(round(2*W/H)) + 1
grid = np.array([-W + i*H for i in range(N)])

def Phi_exact(u):
    u = abs(RR(u)); s = RR(0)
    e2=(2*u).exp(); e9=(9*u/2).exp(); e5=(5*u/2).exp()
    for n in range(1,61):
        n2=RR(n)**2; n4=RR(n)**4
        s += (2*PI**2*n4*e9 - 3*PI*n2*e5)*(-(PI*n2*e2)).exp()
    return s

t0=time.time()
PHI = np.array([float(Phi_exact(w)) for w in grid])
RHO = 4*np.cosh(grid/2)*PHI
print("Phi table %.1fs; int rho = %.12f (must be 1)"%(time.time()-t0, RHO.sum()*H))

# nu as a function of grid offset k>=1
def kappa(u): return math.exp(-u/2)/(1-math.exp(-2*u))
NU = np.zeros(N)
for k in range(1, N):
    NU[k] = kappa(k*H)*H*H

def add_atoms(x):
    nu = NU.copy()
    n = 2
    while n <= x and math.log(n) < 2*W:
        m = Integer(n)
        if m.is_prime_power():
            L = float(RR(m.prime_factors()[0]).log())
            k = int(round(math.log(n)/H))
            if 1 <= k < N:
                nu[k] += (L/math.sqrt(n))*H
        n += 1
    return nu

OFF = np.abs(np.subtract.outer(np.arange(N), np.arange(N)))

def laplacian(weight):
    Dg = np.diag(weight.sum(axis=1))
    return Dg - weight

rows=[]
for x in [float(1.5), float(2.0), float(3.0), float(5.0), float(10.0), float(20.0)]:
    t1=time.time()
    a = math.log(x)/2
    nu = add_atoms(x)
    Kw = np.outer(PHI, PHI) * nu[OFF]      # energy weights
    np.fill_diagonal(Kw, 0.0)
    Bw = np.outer(RHO, RHO) * (H*H)        # variance weights
    np.fill_diagonal(Bw, 0.0)
    A = laplacian(Kw); B = laplacian(Bw)
    free = np.where(np.abs(grid) < a)[0]
    if len(free) < 3:
        print("x", x, "too few free nodes"); continue
    Af = A[np.ix_(free, free)]; Bf = B[np.ix_(free, free)]
    # symmetrize for numerical safety
    Af = 0.5*(Af+Af.T); Bf = 0.5*(Bf+Bf.T)
    vals = eigh(Af, Bf, eigvals_only=True)
    lam = float(vals[0])
    rows.append(dict(x=float(x), a=float(a), n_free=int(len(free)),
                     lam_min=lam, ge_eighth=bool(lam >= 0.125),
                     secs=float(round(time.time()-t1,1))))
    print("x %6.2f  a %.4f  free %4d   lam_min = %.8f   >= 1/8 : %s  (%.1fs)"
          % (x, a, len(free), lam, lam >= 0.125, time.time()-t1))

json.dump(dict(H=float(H), W=float(W), rows=rows),
          open("sage/_out/372_ground_energy_generalized_eigenproblem.json","w"), indent=1)
print("WROTE sage/_out/372_ground_energy_generalized_eigenproblem.json")
