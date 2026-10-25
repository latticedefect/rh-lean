"""
groundEnergy generalized eigenproblem, conditioned. 2026-09-21.
Same forms as 372, but the free set is restricted to where rho is above a
relative floor, so the variance matrix B is not numerically singular.
Reports the conditioning of B and lam_min against several floors, so the
dip below 1/8 seen in 372 can be attributed or confirmed.
"""
import json, time, math
import numpy as np
from scipy.linalg import eigh, eigvalsh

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

PHI = np.array([float(Phi_exact(w)) for w in grid])
RHO = 4*np.cosh(grid/2)*PHI
print("int rho = %.12f" % (RHO.sum()*H))

def kappa(u): return math.exp(-u/2)/(1-math.exp(-2*u))
NU = np.zeros(N)
for k in range(1, N): NU[k] = kappa(k*H)*H*H
OFF = np.abs(np.subtract.outer(np.arange(N), np.arange(N)))

def add_atoms(x):
    nu = NU.copy(); n = 2
    while n <= x and math.log(n) < 2*W:
        m = Integer(n)
        if m.is_prime_power():
            L = float(RR(m.prime_factors()[0]).log())
            k = int(round(math.log(n)/H))
            if 1 <= k < N: nu[k] += (L/math.sqrt(n))*H
        n += 1
    return nu

def lap(w):
    return np.diag(w.sum(axis=1)) - w

rows=[]
for x in [float(2.0), float(3.0), float(5.0), float(10.0), float(20.0)]:
    a = math.log(x)/2
    nu = add_atoms(x)
    Kw = np.outer(PHI, PHI)*nu[OFF]; np.fill_diagonal(Kw, 0.0)
    Bw = np.outer(RHO, RHO)*(H*H);   np.fill_diagonal(Bw, 0.0)
    A = lap(Kw); B = lap(Bw)
    for floor in [1e-8, 1e-10, 1e-12, 1e-14]:
        free = np.where((np.abs(grid) < a) & (RHO > floor*RHO.max()))[0]
        if len(free) < 4: continue
        Af = A[np.ix_(free,free)]; Bf = B[np.ix_(free,free)]
        Af = 0.5*(Af+Af.T); Bf = 0.5*(Bf+Bf.T)
        bev = eigvalsh(Bf)
        cond = float(bev[-1]/bev[0]) if bev[0] > 0 else float('inf')
        try:
            lam = float(eigh(Af, Bf, eigvals_only=True)[0])
        except Exception as e:
            lam = float('nan')
        rows.append(dict(x=float(x), floor=float(floor), n_free=int(len(free)),
                         condB=cond, lam_min=lam, ge_eighth=bool(lam >= 0.125)))
        print("x %5.1f floor %.0e free %4d  cond(B) %.3e  lam_min %.8f  >=1/8 %s"
              % (x, floor, len(free), cond, lam, lam >= 0.125))
    print()

json.dump(dict(H=float(H), rows=rows),
          open("sage/_out/373_ground_energy_conditioned.json","w"), indent=1)
print("WROTE sage/_out/373_ground_energy_conditioned.json")
