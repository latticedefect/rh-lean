"""
44_sonin_is_orbita.sage  --  DATA ONLY (SAGE)
The identification: is the dim-2 Sonin space the ORBIT-A sector?
Build the windowed semilocal prolate SEPARATELY with each newform orbit's Hecke data at level 167
(orbit-a = deg-2 golden pair {1/phi,-phi}; orbit-b = deg-12), at the framework window L_cut=log(169)=5.13.
If orbit-a is the sector that creates the dim-2 Sonin (the negativity), that IS the identification.
"""
import numpy as np
from scipy.special import gamma as Gamma_func
from scipy.linalg import eigh
from sage.all import prime_range, Newforms

L_CUT = float(np.log(169))                              # the framework window lambda^2 = 169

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

def sonin(orbit_f, Nj):
    K = orbit_f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]
    def ap(p):
        try: return float(sig(orbit_f.coefficient(p)))
        except: return float(orbit_f.coefficient(p))
    ac, bc, mu0 = lanczos(Nj); M = len(ac)
    J = np.zeros((M, M))
    for i in range(M):
        J[i, i] = ac[i]
        if i+1 < M: J[i, i+1] = J[i+1, i] = bc[i+1]
    Wa = J@J + np.diag(np.arange(M, dtype=float))
    Qp = np.zeros((M, M))
    for p in prime_range(2, 100000):
        if np.log(float(p)) > L_CUT: break
        a = ap(p); bnd = 2*np.sqrt(float(p))
        if abs(a) > bnd+0.01: continue
        th = np.arccos(min(max(a/bnd, -1), 1))
        for m in range(1, 4):
            u = m*np.log(float(p))
            if u > L_CUT: continue
            c = 2*np.cos(m*th)*np.log(float(p))/float(p)**(m/2.0)/np.pi
            v = pe(u, ac, bc, mu0, M); Qp -= c*np.outer(v, v)
    es = sorted(eigh(Wa+Qp, eigvals_only=True))
    return int(sum(1 for e in es if e < -1e-9)), es[0]

forms = Newforms(167, 2, names='a')
print("="*66)
print(f" SONIN = ORBIT-A?  windowed prolate per orbit, L_cut=log(169)={L_CUT:.3f}")
print("="*66)
print(f"  level-167 newform orbits: degrees {[f.hecke_eigenvalue_field().degree() for f in forms]}")
print(f"  {'orbit':>10} {'deg':>4} {'Nj':>4} {'dim(Sonin)':>11} {'min_eig':>12}")
print("  " + "-"*46)
labels = ["a (golden)", "b"]
for j, fo in enumerate(forms):
    deg = fo.hecke_eigenvalue_field().degree()
    for Nj in [15, 30]:
        ns, me = sonin(fo, Nj)
        print(f"  {labels[j]:>10} {deg:>4} {Nj:>4} {ns:>11} {me:>12.4f}")
