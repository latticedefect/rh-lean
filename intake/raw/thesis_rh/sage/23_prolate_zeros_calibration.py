#!/usr/bin/env python3.12
"""
23_prolate_zeros_calibration.py   --  DATA ONLY (no conclusions in this file)

Phase B: calibration that the prolate/Hermite/E-map route (the live RH frontier)
reproduces the nontrivial zeros of zeta -- the test the cosine attempt (script 21)
failed, and the direct contrast with script 12 (the Brandt/Ihara object, which is
blind to zeta's zeros).

Connes 2026 (arXiv:2602.04022), Fact 6.2:  the Riemann Xi function is the Fourier
transform of  k = E(h), where
    h(u)   = (pi/2) u^2 (2 pi u^2 - 3) e^{-pi u^2}      (the h_0, h_4 Hermite
                                                         combination, vanishing integral)
    E(f)(u)= u^{1/2} sum_{n>=1} f(n u)                  (the summation map)
    k(u)   = E(h)(u),   k(u) = k(1/u)                   (theta functional equation)
    Xi(t)  = \int_0^\infty k(u) u^{it} du/u = 2 \int_0^\infty k(e^w) cos(t w) dw.

We compute k by the theta-derivative sum (NOT by plugging in zeta), transform it by
quadrature, and locate the real zeros of Xi(t).  DATA out: the located zeros vs the
true gamma_n (mpmath), and the k(u)=k(1/u) check.

Run:  python3.12 23_prolate_zeros_calibration.py
"""

import numpy as np
from scipy.optimize import brentq
from mpmath import zetazero

PI = np.pi


def h(u):
    return (PI / 2.0) * u**2 * (2.0 * PI * u**2 - 3.0) * np.exp(-PI * u**2)


def k_of_u(u, Nmax=60):
    """k(u) = E(h)(u) = u^{1/2} sum_{n>=1} h(n u).  Fast: e^{-pi n^2 u^2} decay."""
    n = np.arange(1, Nmax + 1)
    return np.sqrt(u) * np.sum(h(np.outer(n, np.atleast_1d(u))), axis=0)


def Xi(t, Wmax=5.0, dW=2e-3):
    """Xi(t) = 2 \int_0^\infty k(e^w) cos(t w) dw  (k even in w = log u)."""
    w = np.arange(0.0, Wmax, dW)
    u = np.exp(w)
    kvals = k_of_u(u)                       # k(e^w)
    integ = kvals[None, :] * np.cos(np.outer(np.atleast_1d(t), w))
    return 2.0 * np.trapezoid(integ, dx=dW, axis=1)


print("=" * 74)
print(" PHASE B: prolate-route endpoint k=E(h) -> Xi -> zeros  (Connes Fact 6.2)")
print("=" * 74)

# --- k(u) = k(1/u) check (theta functional equation) ---
print("\n[1] k(u) = k(1/u) check (Poisson / theta functional equation)")
print("-" * 70)
for u in (1.2, 1.5, 2.0, 3.0):
    ku, kinv = float(k_of_u(np.array([u]))), float(k_of_u(np.array([1.0/u])))
    print(f"    u={u:<4}: k(u)={ku:+.8f}, k(1/u)={kinv:+.8f}, diff={abs(ku-kinv):.2e}")

# --- true zeta zeros ---
NG = 8
gamma = np.array([float(zetazero(n).imag) for n in range(1, NG + 1)])

# --- locate zeros of Xi(t) ---
print("\n[2] zeros of Xi(t) (theta-sum -> quadrature) vs true gamma_n")
print("-" * 70)
tg = np.linspace(1.0, 56.0, 4000)
Xg = Xi(tg)
zeros = []
for i in range(len(tg) - 1):
    if Xg[i] * Xg[i + 1] < 0:
        zeros.append(brentq(lambda t: float(Xi(np.array([t]))[0]), tg[i], tg[i + 1]))
zeros = np.array(zeros)

print(f"  {'n':>3s} {'gamma_true':>14s} {'zero of Xi(t)':>16s} {'|diff|':>12s}")
m = min(NG, len(zeros))
for i in range(m):
    print(f"  {i+1:>3d} {gamma[i]:>14.6f} {zeros[i]:>16.6f} {abs(zeros[i]-gamma[i]):>12.2e}")
if len(zeros) < NG:
    print(f"  (located {len(zeros)} zeros up to t=56)")
print(f"\n  max |Xi-zero - gamma| over first {m}: {np.max(np.abs(zeros[:m]-gamma[:m])):.2e}")
