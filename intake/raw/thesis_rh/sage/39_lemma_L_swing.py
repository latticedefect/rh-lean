#!/usr/bin/env python3.12
"""
39_lemma_L_swing.py  --  DATA ONLY
The swing at Lemma L: A_lambda >= 0.

21 used the GENERIC Weil archimedean density D_gen(r) = (1/2pi)[Re psi(1/4+ir/2) - log pi],
which is NEGATIVE near r=0 -> mu_lambda < 0. The framework's foundation gives a DIFFERENT
archimedean: the metaplectic autocorrelation {a,a†}, spectral density |Gamma(1/4+ir/2)|^2 >= 0
(x-space kernel 1/sqrt(cosh x), the throat; proof_classical_rh sec 9). Swap the signed kernel
for the framework's positive one and re-measure mu_lambda.

  A_lambda = ARCH + POLE - PRIME,  mu_lambda = min generalized eigenvalue vs GRAM.
  D_gen(r)   = (1/2pi)[Re psi(1/4+ir/2) - log pi]       (21, signed)   -> control
  D_frame(r) = |Gamma(1/4+ir/2)|^2  (normalized)         (foundation, >=0) -> the swing
"""
import numpy as np
from scipy.linalg import eigh
from scipy.special import digamma, loggamma

X_LIST = [13, 17, 19, 23, 29, 37, 53]
N_MODES = 30; NT = 4000; R_MAX = 120.0; NR = 6000; PI = np.pi

def prime_powers_upto(X):
    s = np.ones(X+1, bool); s[:2] = False
    for i in range(2, int(X**0.5)+1):
        if s[i]: s[i*i::i] = False
    out = []
    for p in np.nonzero(s)[0]:
        m, n = 1, int(p)
        while n <= X: out.append((int(p), m, n)); m += 1; n *= int(p)
    return out

def s_int(a, L):
    a = np.asarray(a, float); o = np.empty_like(a); nz = np.abs(a) > 1e-12
    o[nz] = 2*np.sin(a[nz]*L/2)/a[nz]; o[~nz] = L; return o

def D_gen(rr):
    return (1/(2*PI))*(np.real(digamma(0.25+0.5j*rr)) - np.log(PI))

def D_frame(rr):
    # |Gamma(1/4+i r/2)|^2 = exp(2 Re logGamma(1/4+i r/2)); normalize to unit mass on [0,R]
    g = np.exp(2*np.real(loggamma(0.25+0.5j*rr)))
    return g

def solve(X, Darch):
    L = np.log(X); om = 2*PI*np.arange(N_MODES)/L
    tt = np.linspace(-L/2, L/2, NT); dt = tt[1]-tt[0]
    Phi = np.cos(np.outer(om, tt))
    GRAM = (Phi*dt) @ Phi.T
    b = (Phi*dt) @ np.cosh(tt/2); POLE = 2*np.outer(b, b)
    PRIME = np.zeros((N_MODES, N_MODES))
    for (p, m, n) in prime_powers_upto(X):
        s = m*np.log(p); w = np.log(p)/p**(m/2.0); ts = tt+s
        mask = np.abs(ts) <= (L/2+1e-12)
        PhiS = np.where(mask, np.cos(np.outer(om, ts)), 0.0)
        PRIME += 2.0*w*((Phi*dt) @ PhiS.T)
    rr = np.linspace(1e-6, R_MAX, NR); dr = rr[1]-rr[0]
    Dv = Darch(rr)
    PhiHat = 0.5*(np.array([s_int(rr-w, L) for w in om]) + np.array([s_int(rr+w, L) for w in om]))
    ARCH = 2.0*(PhiHat*Dv*dr) @ PhiHat.T
    M = ARCH + POLE - PRIME; M = 0.5*(M+M.T)
    ev = eigh(M, GRAM, eigvals_only=True)
    return ev[0]

print("="*70)
print(" SWING AT LEMMA L:  mu_lambda with GENERIC vs FRAMEWORK archimedean")
print("="*70)
print(f"  {'X':>5} {'mu (generic D, =21)':>22} {'mu (framework |Gamma|^2)':>26}")
for X in X_LIST:
    mg = solve(X, D_gen)
    mf = solve(X, D_frame)
    print(f"  {X:>5} {mg:>22.6e} {mf:>26.6e}")
print("\n  D_gen(0)   =", f"{D_gen(np.array([1e-6]))[0]:+.4f}", " (signed -> 21's negativity)")
print("  D_frame>=0 :", bool(np.all(D_frame(np.linspace(1e-6,120,2000)) >= 0)),
      " (|Gamma|^2, positive by construction)")
