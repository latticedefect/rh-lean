"""
42_sonin_dimension_sweep.sage  --  DATA ONLY (SAGE: needs Newforms)
The real swing (ch13 §13.1.9, open:sonin-equals-orbit-a), with STABLE prime evaluation.

  archimedean prolate W_arch = J^2 + N (from |Gamma(1/4+is/2)|^2 via Lanczos) is ALL-POSITIVE.
  Adding the Deligne-bounded prime terms (level-167 orbit-b Hecke a_p) creates the SONIN space.
  Claim: dim(Sonin) = N_- = 2 = dim(orbit-a), Deligne-controlled -> RH.

FIX vs the crude version: the orthonormal polynomials p_n(u) are evaluated at u = m*log p by the
EXACT three-term recurrence  b_{n+1} p_{n+1}(u) = (u - a_n) p_n(u) - b_n p_{n-1}(u),  p_0 = 1/sqrt(mu_0),
NOT by nearest-grid-point lookup (which blows up for high n). Sweep Nj to test dim(Sonin) stability.
Data only.
"""
import numpy as np
from scipy.special import gamma as Gamma_func
from scipy.linalg import eigh
from sage.all import prime_range, Newforms

N_level = 167
f = Newforms(N_level, 2, names='a')[1]                 # orbit-b (deg 12)
K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]
def ap(p):
    try: return float(sig(f.coefficient(p)))
    except: return float(f.coefficient(p))

def spectral_measure(s):
    g = Gamma_func(complex(0.25, s/2)); return abs(g)**2 / (4*np.pi**2)

def lanczos(Nj, grid_pts=4000, grid_max=80):
    s = np.linspace(-grid_max, grid_max, grid_pts); ds = s[1]-s[0]
    w = np.array([spectral_measure(x) for x in s])
    mu0 = np.sum(w)*ds
    q0 = np.ones_like(s)/np.sqrt(mu0)
    q_list=[q0]; a_c=[]; b_c=[0.0]
    for n in range(Nj):
        sq = s*q_list[-1]; a_n = np.sum(sq*q_list[-1]*w)*ds; a_c.append(a_n)
        r = sq - a_n*q_list[-1] - (b_c[-1]*q_list[-2] if n>0 else 0.0)
        for qq in q_list:
            r -= (np.sum(r*qq*w)*ds)*qq                 # re-orthogonalize
        b = np.sqrt(np.sum(r**2*w)*ds); b_c.append(b)
        if b < 1e-12: break
        q_list.append(r/b)
    return a_c, b_c, mu0

def p_eval(u, a_c, b_c, mu0, M):
    """orthonormal polys p_0..p_{M-1} at scalar u, by exact 3-term recurrence."""
    p = np.zeros(M); p[0] = 1.0/np.sqrt(mu0)
    if M > 1: p[1] = (u - a_c[0])*p[0]/b_c[1]
    for n in range(1, M-1):
        p[n+1] = ((u - a_c[n])*p[n] - b_c[n]*p[n-1])/b_c[n+1]
    return p

def build_and_count(Nj, P_max=200):
    a_c, b_c, mu0 = lanczos(Nj)
    M = len(a_c)
    J = np.zeros((M, M))
    for i in range(M):
        J[i, i] = a_c[i]
        if i+1 < M: J[i, i+1] = J[i+1, i] = b_c[i+1]
    W_arch = J@J + np.diag(np.arange(M, dtype=float))
    Qp = np.zeros((M, M))
    for p in prime_range(2, P_max):
        a = ap(p); bnd = 2*np.sqrt(float(p))
        if abs(a) > bnd+0.01: continue
        theta = np.arccos(min(max(a/bnd, -1), 1))
        for m in range(1, 4):
            u = m*np.log(float(p)); coeff = 2*np.cos(m*theta)*np.log(float(p))/float(p)**(m/2.0)/np.pi
            pv = p_eval(u, a_c, b_c, mu0, M)             # EXACT recurrence, not grid-lookup
            Qp -= coeff*np.outer(pv, pv)
    ea = sorted(eigh(W_arch, eigvals_only=True))
    es = sorted(eigh(W_arch+Qp, eigvals_only=True))
    n_neg = int(sum(1 for e in es if e < -1e-9))
    return M, ea[0], es[0], n_neg

print("=" * 70)
print(" SONIN DIMENSION SWEEP (stable recurrence):  does dim(Sonin) stay = N_- = 2?")
print("=" * 70)
print(f"  {'Nj':>4} {'M':>4} {'arch_min':>12} {'semilocal_min':>14} {'dim(Sonin)':>11}")
print("  " + "-"*52)
for Nj in [15, 20, 25, 30, 40, 50]:
    M, am, sm, nn = build_and_count(Nj)
    print(f"  {Nj:>4} {M:>4} {am:>12.4f} {sm:>14.6f} {nn:>11}")
print("\n  N_- = 2 = dim(orbit-a). dim(Sonin) staying at 2 as Nj grows = the RH signal.")
