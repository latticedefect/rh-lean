#!/usr/bin/env python3.12
"""
21_connes_weil_convergence.py   --  DATA ONLY (no conclusions in this file)

Connes / Weil-quadratic-form convergence experiment for RH.

Question being measured: when the Weil explicit-formula quadratic form is
restricted to test functions whose multiplicative support uses only primes
<= X, its minimal eigenvector eta_X has a Fourier-Mellin transform whose real
zeros are claimed to converge to the imaginary parts gamma_n of the nontrivial
zeros of zeta as X -> infinity.  This script BUILDS that quadratic form for a
list of prime bounds X, finds eta_X, locates the real zeros of its transform,
and tabulates them against the true gamma_n.  It prints numbers only; all
interpretation belongs in a working document.

Construction (additive variable t = log u, even functions on [-L/2, L/2],
L = log X), following Connes 2026 (arXiv:2602.04022) sec.5-6 and the
Riemann-Weil explicit formula:

    Q(g) = sum_gamma  ghat(gamma)^2                      (Weil functional, >=0 iff RH)
         = ARCH(g) + POLE(g) - PRIME(g)                 (explicit-formula RHS)

  ghat(r)   = \int_{-L/2}^{L/2} g(t) e^{i r t} dt        (g real even => ghat real even)
  D(r)      = (1/2pi)[ Re psi(1/4 + i r/2) - log pi ]    (archimedean zero-density kernel)
  ARCH[j,k] = \int ghat_j(r) ghat_k(r) D(r) dr
  PRIME[j,k]= 2 sum_{p^m <= X} (log p / p^{m/2}) (phi_j * phi_k)(m log p)
  POLE[j,k] = 2 b_j b_k,   b_k = \int phi_k(t) cosh(t/2) dt   (poles of zeta*zeta(s-1) at s=0,1)

Basis: phi_k(t) = cos(omega_k t), omega_k = 2 pi k / L, k = 0 .. N-1, on
[-L/2, L/2].  Minimal generalized eigenpair of  M v = mu * GRAM v  gives eta_X.

Run:  python3.12 21_connes_weil_convergence.py
(standalone numpy/scipy/mpmath; does not import sage)
"""

import numpy as np
from scipy.linalg import eigh
from scipy.special import digamma          # complex-capable digamma (= psi)
from scipy.optimize import brentq
from mpmath import zetazero

# ----------------------------------------------------------------------
# parameters
# ----------------------------------------------------------------------
X_LIST   = [13, 17, 19, 23, 29]            # prime bounds (Connes' headline case is 13)
N_MODES  = 30                              # number of even cosine basis functions
NT       = 4000                            # t-grid points for real-space integrals
R_MAX    = 120.0                           # r-integration / zero-search ceiling
NR       = 6000                            # r-grid points
N_GAMMA  = 8                               # how many true zeta zeros to compare against
PI       = np.pi

# true nontrivial-zero ordinates gamma_n  (Re = 1/2 assumed; high precision)
GAMMA = np.array([float(zetazero(n).imag) for n in range(1, N_GAMMA + 1)])


def prime_powers_upto(X):
    """All prime powers p^m (p prime, m>=1) with p^m <= X, as (p, m, p^m)."""
    sieve = np.ones(X + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(X**0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0]
    out = []
    for p in primes:
        m, n = 1, p
        while n <= X:
            out.append((int(p), m, int(n)))
            m += 1
            n *= p
    return out


def s_integral(a, L):
    """\int_{-L/2}^{L/2} cos(a t) dt  =  2 sin(a L/2)/a  (a!=0),  L (a=0)."""
    a = np.asarray(a, dtype=float)
    out = np.empty_like(a)
    nz = np.abs(a) > 1e-12
    out[nz] = 2.0 * np.sin(a[nz] * L / 2.0) / a[nz]
    out[~nz] = L
    return out


def build_and_solve(X, N=N_MODES, Nt=NT, Rmax=R_MAX, Nr=NR):
    L = np.log(X)
    omega = 2.0 * PI * np.arange(N) / L                # mode frequencies

    # --- real-space t-grid ---
    tt = np.linspace(-L / 2.0, L / 2.0, Nt)
    dt = tt[1] - tt[0]
    Phi = np.cos(np.outer(omega, tt))                  # (N, Nt)  phi_k(t_i)

    # GRAM[j,k] = \int phi_j phi_k dt
    GRAM = (Phi * dt) @ Phi.T

    # POLE: b_k = \int phi_k(t) cosh(t/2) dt ; POLE = 2 b b^T
    b = (Phi * dt) @ np.cosh(tt / 2.0)
    POLE = 2.0 * np.outer(b, b)

    # PRIME: 2 sum_{p^m<=X} (log p / p^{m/2}) * (phi_j * phi_k)(m log p)
    PRIME = np.zeros((N, N))
    for (p, m, n) in prime_powers_upto(X):
        s = m * np.log(p)                              # = log(p^m) <= L
        w = np.log(p) / p**(m / 2.0)
        ts = tt + s
        mask = np.abs(ts) <= (L / 2.0 + 1e-12)         # g(t+s)=0 outside support
        PhiShift = np.where(mask, np.cos(np.outer(omega, ts)), 0.0)   # (N,Nt)
        S = (Phi * dt) @ PhiShift.T                    # S[j,k] = \int phi_j(t) phi_k(t+s) dt
        PRIME += 2.0 * w * S

    # ARCH: \int ghat_j(r) ghat_k(r) D(r) dr  (even => 2 \int_0^Rmax)
    rr = np.linspace(1e-6, Rmax, Nr)
    dr = rr[1] - rr[0]
    D = (1.0 / (2.0 * PI)) * (np.real(digamma(0.25 + 0.5j * rr)) - np.log(PI))
    # ghat_k(r) = 1/2 [ s(r-omega_k) + s(r+omega_k) ]
    PhiHat = 0.5 * (np.array([s_integral(rr - w, L) for w in omega])
                    + np.array([s_integral(rr + w, L) for w in omega]))   # (N, Nr)
    ARCH = 2.0 * (PhiHat * D * dr) @ PhiHat.T

    # Weil form matrix and minimal generalized eigenpair
    M = ARCH + POLE - PRIME
    M = 0.5 * (M + M.T)
    evals, evecs = eigh(M, GRAM)                       # ascending
    mu0 = evals[0]
    c = evecs[:, 0]

    # transform of eta_X and its positive real zeros
    def ghat(r):
        sk = 0.5 * (s_integral(np.atleast_1d(r - omega), L)
                    + s_integral(np.atleast_1d(r + omega), L)).reshape(-1)
        # for scalar r this is length-N; for array use the grid below instead
        return float(np.dot(c, sk))

    g_on_grid = c @ PhiHat                              # ghat_eta on rr
    zeros = []
    for i in range(len(rr) - 1):
        if g_on_grid[i] == 0.0:
            zeros.append(rr[i])
        elif g_on_grid[i] * g_on_grid[i + 1] < 0:
            try:
                zeros.append(brentq(lambda r: ghat(r), rr[i], rr[i + 1]))
            except Exception:
                zeros.append(0.5 * (rr[i] + rr[i + 1]))
    zeros = np.array(sorted(z for z in zeros if z > 0.5))
    return L, mu0, zeros


# ----------------------------------------------------------------------
# run + print DATA
# ----------------------------------------------------------------------
print("=" * 72)
print(" CONNES/WEIL QUADRATIC-FORM CONVERGENCE  (zeros of eta_X transform)")
print("=" * 72)
print(f"  basis modes N = {N_MODES}, t-grid = {NT}, r-grid = {NR}, R_max = {R_MAX}")
print(f"  true zeta zeros gamma_1..gamma_{N_GAMMA}:")
print("   " + ", ".join(f"{g:.6f}" for g in GAMMA))

first_zero_err = {}
for X in X_LIST:
    L, mu0, zeros = build_and_solve(X)
    print("\n" + "-" * 72)
    print(f"  X = {X}   L = log X = {L:.6f}   min eigenvalue mu0 = {mu0:.6e}")
    print(f"  {'n':>3s} {'gamma_true':>14s} {'r_eta(X)':>14s} {'|diff|':>12s}")
    nshow = min(N_GAMMA, len(zeros))
    for n in range(nshow):
        g = GAMMA[n]
        r = zeros[n]
        print(f"  {n+1:>3d} {g:>14.6f} {r:>14.6f} {abs(r-g):>12.6e}")
    if len(zeros) >= 1:
        first_zero_err[X] = abs(zeros[0] - GAMMA[0])
    if len(zeros) < N_GAMMA:
        print(f"  (only {len(zeros)} transform zeros found below R_max)")

print("\n" + "=" * 72)
print(" FIRST-ZERO ERROR vs X   (gamma_1 = %.6f)" % GAMMA[0])
print("=" * 72)
print(f"  {'X':>5s} {'log X':>10s} {'|r_1 - gamma_1|':>18s}")
for X in X_LIST:
    if X in first_zero_err:
        print(f"  {X:>5d} {np.log(X):>10.6f} {first_zero_err[X]:>18.6e}")
