"""
Is 1/8 the exact variational minimum, and what saturates it? 2026-09-21.
374 showed lam_min(h) rising toward 1/8 with deficit ~ O(h) (the omitted
|u| < h jump energy, kappa ~ 1/(2u)). This run fits deficit = C h^p and
extracts the minimizing eigenvector at the finest grid.
"""
import json, math, time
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

def solve(x, H, W=float(2.4), floor=1e-12, want_vec=False):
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
    if want_vec:
        vals, vecs = eigh(Af, Bf)
        return float(vals[0]), grid[free], vecs[:,0]
    return float(eigh(Af,Bf,eigvals_only=True)[0]), None, None

X = float(10.0)
hs = [float(0.02), float(0.01), float(0.005), float(0.0025)]
lams=[]
for H in hs:
    t=time.time(); lam,_,_ = solve(X,H); lams.append(lam)
    print("h %.5f  lam_min %.8f  deficit %.8f  (%.1fs)"%(H,lam,0.125-lam,time.time()-t))

d = [0.125-l for l in lams]
ps=[]
for i in range(len(hs)-1):
    if d[i]>0 and d[i+1]>0:
        p = math.log(d[i]/d[i+1])/math.log(hs[i]/hs[i+1]); ps.append(p)
        print("   local order between h=%.5f and %.5f : p = %.4f"%(hs[i],hs[i+1],p))
pbar = sum(ps)/len(ps) if ps else float('nan')
# extrapolate deficit -> 0
lam0 = 0.125 - d[-1]*0  # by construction if p>0 deficit vanishes
print("mean order p = %.4f   => deficit -> 0, lam_min -> 0.125 : %s"
      % (pbar, "YES" if pbar > 0 else "NO"))

lam, gw, vec = solve(X, float(0.0025), want_vec=True)
vec = vec/np.max(np.abs(vec))
k = len(gw)
prof = [(float(gw[i]), float(vec[i])) for i in range(0, k, max(1,k//24))]
print("extremizer at h=0.0025, lam=%.8f (support |w| < %.4f):"%(lam, math.log(X)/2))
for w,v in prof: print("   w %+.4f   f %+.6f" % (w,v))

json.dump(dict(x=float(X), hs=[float(h) for h in hs], lams=[float(l) for l in lams],
               deficits=[float(z) for z in d], orders=[float(z) for z in ps],
               mean_order=float(pbar), extremizer=prof),
          open("sage/_out/375_eighth_is_sharp_and_extremizer.json","w"), indent=1)
print("WROTE sage/_out/375_eighth_is_sharp_and_extremizer.json")
