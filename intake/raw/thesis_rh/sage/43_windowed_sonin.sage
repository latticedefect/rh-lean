"""
43_windowed_sonin.sage  --  DATA ONLY (SAGE)
The ASSEMBLY, windowed: archimedean prolate W=J^2+N (|Gamma|^2, positive) + Deligne-bounded
primes, but with the primes WINDOWED (m*log p <= L_cut) so the nodes stay inside the support
and nothing diverges. Test: does dim(Sonin) stabilize at N_- = 2 = dim(orbit-a)?
"""
import numpy as np
from scipy.special import gamma as Gamma_func
from scipy.linalg import eigh
from sage.all import prime_range, Newforms

f = Newforms(167, 2, names='a')[1]
K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]
def ap(p):
    try: return float(sig(f.coefficient(p)))
    except: return float(f.coefficient(p))
def sm(s):
    g = Gamma_func(complex(0.25, s/2)); return abs(g)**2/(4*np.pi**2)

def lanczos(Nj, gp=4000, gm=80):
    s = np.linspace(-gm, gm, gp); ds = s[1]-s[0]; w = np.array([sm(x) for x in s])
    mu0 = np.sum(w)*ds; q0 = np.ones_like(s)/np.sqrt(mu0); ql=[q0]; ac=[]; bc=[0.0]
    for n in range(Nj):
        sq = s*ql[-1]; a = np.sum(sq*ql[-1]*w)*ds; ac.append(a)
        r = sq - a*ql[-1] - (bc[-1]*ql[-2] if n>0 else 0.0)
        for qq in ql: r -= (np.sum(r*qq*w)*ds)*qq
        b = np.sqrt(np.sum(r**2*w)*ds); bc.append(b)
        if b < 1e-12: break
        ql.append(r/b)
    return ac, bc, mu0

def pe(u, ac, bc, mu0, M):
    p = np.zeros(M); p[0] = 1.0/np.sqrt(mu0)
    if M > 1: p[1] = (u-ac[0])*p[0]/bc[1]
    for n in range(1, M-1): p[n+1] = ((u-ac[n])*p[n] - bc[n]*p[n-1])/bc[n+1]
    return p

def count(Nj, L_cut, P_max=100000):
    ac, bc, mu0 = lanczos(Nj); M = len(ac)
    J = np.zeros((M, M))
    for i in range(M):
        J[i, i] = ac[i]
        if i+1 < M: J[i, i+1] = J[i+1, i] = bc[i+1]
    Wa = J@J + np.diag(np.arange(M, dtype=float))
    Qp = np.zeros((M, M)); npr = 0
    for p in prime_range(2, P_max):
        if np.log(float(p)) > L_cut: break
        a = ap(p); bnd = 2*np.sqrt(float(p))
        if abs(a) > bnd+0.01: continue
        th = np.arccos(min(max(a/bnd, -1), 1)); npr += 1
        for m in range(1, 4):
            u = m*np.log(float(p))
            if u > L_cut: continue
            c = 2*np.cos(m*th)*np.log(float(p))/float(p)**(m/2.0)/np.pi
            v = pe(u, ac, bc, mu0, M); Qp -= c*np.outer(v, v)
    ea = sorted(eigh(Wa, eigvals_only=True)); es = sorted(eigh(Wa+Qp, eigvals_only=True))
    return M, npr, ea[0], es[0], int(sum(1 for e in es if e < -1e-9))

print("="*72)
print(" WINDOWED SONIN ASSEMBLY: dim(Sonin) vs (Nj, L_cut).  N_- = 2 = orbit-a")
print("="*72)
print(f"  {'Nj':>4} {'L_cut':>6} {'#primes':>8} {'arch_min':>10} {'semi_min':>12} {'dim(Sonin)':>11}")
print("  " + "-"*56)
for L_cut in [3.0, 4.0, 5.0]:
    for Nj in [15, 20, 30, 40]:
        M, npr, am, sm_, nn = count(Nj, L_cut)
        print(f"  {Nj:>4} {L_cut:>6.1f} {npr:>8} {am:>10.4f} {sm_:>12.4f} {nn:>11}")
    print()
