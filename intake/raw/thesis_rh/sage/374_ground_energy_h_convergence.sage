"""
h-convergence of the groundEnergy generalized eigenvalue. 2026-09-21.
373 gave lam_min -> 0.124194 at h = 0.01, which is 0.65% below 1/8.
The grid omits the jump energy for |u| < h, and kappa(u) ~ 1/(2u) there,
so E is systematically under-counted at order h^2. This run varies h and
reports lam_min(h) plus a Richardson estimate of the h -> 0 limit.
"""
import json, time, math
import numpy as np
from scipy.linalg import eigh

RR = RealField(80); PI = RR(pi)

def Phi_exact(u):
    u = abs(RR(u)); s = RR(0)
    e2=(2*u).exp(); e9=(9*u/2).exp(); e5=(5*u/2).exp()
    for n in range(1,61):
        n2=RR(n)**2; n4=RR(n)**4
        s += (2*PI**2*n4*e9 - 3*PI*n2*e5)*(-(PI*n2*e2)).exp()
    return s

def kappa(u): return math.exp(-u/2)/(1-math.exp(-2*u))

def lam_min(x, H, W=float(2.4), floor=1e-12):
    N = int(round(2*W/H)) + 1
    grid = np.array([-W + i*H for i in range(N)])
    PHI = np.array([float(Phi_exact(w)) for w in grid])
    RHO = 4*np.cosh(grid/2)*PHI
    NU = np.zeros(N)
    for k in range(1, N): NU[k] = kappa(k*H)*H*H
    n = 2
    while n <= x and math.log(n) < 2*W:
        m = Integer(n)
        if m.is_prime_power():
            L = float(RR(m.prime_factors()[0]).log())
            k = int(round(math.log(n)/H))
            if 1 <= k < N: NU[k] += (L/math.sqrt(n))*H
        n += 1
    OFF = np.abs(np.subtract.outer(np.arange(N), np.arange(N)))
    Kw = np.outer(PHI,PHI)*NU[OFF]; np.fill_diagonal(Kw,0.0)
    Bw = np.outer(RHO,RHO)*(H*H);   np.fill_diagonal(Bw,0.0)
    A = np.diag(Kw.sum(axis=1)) - Kw
    B = np.diag(Bw.sum(axis=1)) - Bw
    a = math.log(x)/2
    free = np.where((np.abs(grid) < a) & (RHO > floor*RHO.max()))[0]
    Af = A[np.ix_(free,free)]; Bf = B[np.ix_(free,free)]
    Af = 0.5*(Af+Af.T); Bf = 0.5*(Bf+Bf.T)
    return float(eigh(Af,Bf,eigvals_only=True)[0]), len(free), float(RHO.sum()*H)

rows=[]
for x in [float(3.0), float(5.0), float(10.0)]:
    seq=[]
    for H in [float(0.04), float(0.02), float(0.01), float(0.005)]:
        t=time.time()
        lam, nf, mass = lam_min(x, H)
        seq.append((H, lam))
        print("x %5.1f  h %.4f  free %4d  mass %.10f  lam_min %.8f  (%.1fs)"
              % (x, H, nf, mass, lam, time.time()-t))
    # Richardson on the last three assuming lam(h) = lam0 - c h^p
    (h1,l1),(h2,l2),(h3,l3) = seq[-3], seq[-2], seq[-1]
    try:
        p = math.log(abs((l2-l1)/(l3-l2)))/math.log(h1/h2)
        lam0 = l3 + (l3-l2)/((h2/h3)**p - 1)
    except Exception:
        p, lam0 = float('nan'), float('nan')
    rows.append(dict(x=float(x), seq=[(float(a),float(b)) for a,b in seq],
                     p=float(p), lam0=float(lam0), lam0_ge_eighth=bool(lam0>=0.125)))
    print("   -> order p = %.3f   Richardson limit = %.8f   >= 1/8 : %s\n"
          % (p, lam0, lam0>=0.125))

json.dump(dict(rows=rows), open("sage/_out/374_ground_energy_h_convergence.json","w"), indent=1)
print("WROTE sage/_out/374_ground_energy_h_convergence.json")
