#!/usr/bin/env sage
# 063: THE STIFFNESS FLOW — kappa(lambda): does the crease's spring constant
# grow as the window admits more arithmetic? (The dynamics' measured face:
# the window flow IS the framework's attractor flow; if the spring tightens
# monotonically as primes enter, the Lyapunov story has its monotonicity.)
# REGISTERED: kappa(gamma_1; lambda^2) at lambda^2 in {2.5, 4.5, 6.5, 12, 25},
# same construction as 062 (half-weight quartet swap, quadratic fit on
# beta in [0.52, 0.60]). Honest scope note: 062/063 measure the RIGIDITY of
# the explicit-formula correspondence (how fast wrong configurations are
# rejected, per window); the proof-grade forcing still needs the positivity/
# symmetry input — stated, not blurred.
import numpy as np
from numpy.fft import rfft, irfft
import json, os
from scipy.interpolate import CubicSpline
OUT = os.path.join(os.path.dirname(__file__), "_out")
EULER_GAMMA = float(euler_gamma)
ZS = np.array(json.load(open(os.path.join(OUT, "zeros_cache.json"))))
GLN, GLW = np.polynomial.legendre.leggauss(12)
KTRIG = 12; NM = 2*KTRIG+1
def modes_on(y, ell):
    t = y/ell
    bu = np.where(np.abs(t) < 1.0, np.exp(1.0-1.0/np.maximum(1.0-t*t,1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG+1):
        out.append(bu*np.cos(k*np.pi*y/ell)); out.append(bu*np.sin(k*np.pi*y/ell))
    return np.array(out)
def ppow(X):
    out = []
    for p in prime_range(2, int(X)+1):
        n = p
        while n <= X: out.append((int(n), float(np.log(p)))); n *= p
    return sorted(out)
print("063: THE STIFFNESS FLOW — kappa(gamma_1) vs window\n")
print("  lam^2 | #primes in reach | kappa(gamma_1) | misfit(beta=0.6)")
res = {}
for lam2 in [2.5, 4.5, 6.5, 12.0, 25.0]:
    ell = float(np.log(np.sqrt(lam2)))
    NG = 16001
    y = np.linspace(-ell, ell, NG); dy = y[1]-y[0]
    Mg = modes_on(y, ell)*np.exp(0.5*y)[None,:]
    wtr = np.full(NG, dy); wtr[0]=wtr[-1]=dy/2
    G = (Mg*wtr)@Mg.T; G=(G+G.T)/2
    NF = int(2**np.ceil(np.log2(2*NG))); FT = rfft(Mg, NF)
    CORR = np.empty((NM,NM,NG))
    for i in range(NM):
        cci = irfft(np.conj(FT[i])[None,:]*FT, NF, axis=1)*dy
        CORR[i] = cci[:,:NG]
    upos = np.arange(NG)*dy
    spl = [[CubicSpline(upos, CORR[i,j]) for j in range(NM)] for i in range(NM)]
    fh0 = (Mg*wtr)@np.exp(-0.5*y); fh1 = (Mg*wtr)@np.exp(0.5*y)
    MB = np.outer(fh0,fh1)+np.outer(fh1,fh0)
    MP = np.zeros((NM,NM)); nch = 0
    for (n, ln) in ppow(lam2*(1-1e-12)):
        u = np.log(n)
        if u >= 2*ell-1e-14: continue
        Cu = np.array([[spl[i][j](u) for j in range(NM)] for i in range(NM)])
        MP += ln*(n**-0.5)*(Cu+Cu.T); nch += 1
    MA = (np.log(4*np.pi)+EULER_GAMMA)*G - 2*np.arctanh(np.exp(-2*ell))*G
    NPAN = max(40, int(np.ceil(2*ell/0.05)))
    e = np.linspace(0.0, 2*ell, NPAN+1)
    m=(e[1:]+e[:-1])/2; h=(e[1:]-e[:-1])/2
    xn=(m[:,None]+h[:,None]*GLN[None,:]).ravel(); wn=(h[:,None]*GLW[None,:]).ravel()
    den=1-np.exp(-2*xn); e2=np.exp(-0.5*xn); e1=np.exp(-xn)
    for i in range(NM):
        for j in range(i, NM):
            cs = spl[i][j](xn)+spl[j][i](xn)
            v = float(np.sum(wn*(e2*cs-2*e1*G[i,j])/den))
            MA[i,j]+=v
            if j>i: MA[j,i]+=v
    MA=(MA+MA.T)/2
    A = MB - MP - MA
    def Vt(gam, eps):
        om = gam + KTRIG*np.pi/ell + 2.0
        NP = max(8, int(np.ceil(2*ell*om/np.pi)))
        ed = np.linspace(-ell, ell, NP+1)
        mm=(ed[1:]+ed[:-1])/2; hh=(ed[1:]-ed[:-1])/2
        yn=(mm[:,None]+hh[:,None]*GLN[None,:]).ravel()
        wl=(hh[:,None]*GLW[None,:]).ravel()
        M = modes_on(yn, ell)
        base = wl*np.exp((0.5+eps)*yn)
        return (M@(base*np.cos(gam*yn))) + 1j*(M@(base*np.sin(gam*yn)))
    Agr = np.zeros((NM,NM)); quiet=0; terms=[]
    sc = max(1.0, np.max(np.abs(A)))
    for k in range(len(ZS)):
        Vk = Vt(ZS[k], 0.0)
        T = 2.0*np.real(np.outer(np.conj(Vk),Vk))
        terms.append(T); Agr += T
        quiet = quiet+1 if np.max(np.abs(T))<1e-13*sc else 0
        if quiet>=8: break
    assert np.max(np.abs(A-Agr)) < 3e-6*sc
    gam = float(ZS[0])
    mis = []
    for b in [0.52, 0.55, 0.60]:
        eps = b-0.5
        Vp = Vt(gam, eps); Vm = Vt(gam, -eps)
        Q = np.real(np.outer(np.conj(Vp),Vm)+np.outer(np.conj(Vm),Vp))
        mis.append(float(np.max(np.abs(Agr - terms[0] + Q - A))))
    eps2 = np.array([0.02**2, 0.05**2, 0.10**2])
    kap = float(np.polyfit(eps2, np.array(mis), 1)[0])
    res[lam2] = (nch, kap, mis[-1])
    print("  %5.1f |       %2d         |    %.4f    |   %.2e" % (lam2, nch, kap, mis[-1]))
print("\nREADING: the spring constant vs the window — if kappa grows as")
print("arithmetic enters, the rejection of off-line configurations")
print("STIFFENS along the flow (the Lyapunov monotonicity, measured).")
json.dump({str(k): list(v) for k,v in res.items()},
          open(os.path.join(OUT,"063_stiffness_flow.json"),"w"), indent=1, default=float)
