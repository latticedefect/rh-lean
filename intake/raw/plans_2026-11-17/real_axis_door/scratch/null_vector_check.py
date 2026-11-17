"""Quick test (scratch; no proposal, no receipt; float64). Run from the repository root:
  sage -python intake/raw/plans_2026-11-17/real_axis_door/scratch/null_vector_check.py

Is the kernel of xi a null vector of the whole-line form, in the normalisation of the Lean definitions
(RH.Thesis.poleMoment, cosTransform, archKernel, RH.ConnectWeil.crossAutocorr; LocalisedLimit.weilBInf)?
  Phi(u) = 2 sum_n (2 pi^2 n^4 e^(9|u|/2) - 3 pi n^2 e^(5|u|/2)) exp(-pi n^2 e^(2|u|)),  xi(1/2 + z) = int Phi(u) e^(z u) du.
For a window h:  weilBInf f h = 2 M0(f) M0(h) + (1/pi) int_0^inf f^(tau) h^(tau) k(tau) dtau
                               - sum_n Lambda(n) n^(-1/2) (C_{f,h} + C_{h,f})(log n).
Printed: weilBInf Phi h (expected 0) with its three parts, for two windows; then the same with Phi cut smoothly to the
window of level X (f = Phi * cutoff), for growing X: the pairing left by the tail.
"""
import numpy as np
from numpy.polynomial import legendre as Lg
from scipy.special import digamma

def Phi(u):
    u = np.abs(np.asarray(u, dtype=float))
    s = np.zeros_like(u)
    for n in range(1, 12):
        s += 2 * (2 * np.pi ** 2 * n ** 4 * np.exp(4.5 * u) - 3 * np.pi * n ** 2 * np.exp(2.5 * u)) * np.exp(-np.pi * n ** 2 * np.exp(2 * u))
    return s

def gl(a, b, n):
    x, w = Lg.leggauss(n)
    return 0.5 * (b - a) * x + 0.5 * (b + a), 0.5 * (b - a) * w

def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return np.log(p) if m == 1 else 0.0
    return 0.0

TAU, WT = gl(0.0, 70.0, 4000)
K = np.real(digamma(0.25 + 0.5j * TAU)) - np.log(np.pi)
U, WU = gl(0.0, 3.0, 1200)

def data(f):
    """pole moment and cosine transform (on TAU) of an even f given as a function on u >= 0."""
    fu = f(U)
    M0 = 2 * np.sum(WU * fu * np.cosh(U / 2))
    fhat = 2 * (np.cos(np.outer(TAU, U)) @ (WU * fu))
    return M0, fhat

def pairing(f, h, a):
    M0f, fhat = data(f)
    W, WW = gl(-a, a, 600)
    hw = h(W)
    M0h = np.sum(WW * hw * np.exp(-W / 2))
    hhat = np.cos(np.outer(TAU, W)) @ (WW * hw)
    arch = np.sum(WT * fhat * hhat * K) / np.pi
    comb = 0.0
    for n in range(2, 400):
        L = mangoldt(n)
        if L == 0.0: continue
        c = np.sum(WW * hw * f(W + np.log(n)))            # C_{h,f}(log n) = C_{f,h}(log n) for even f, h
        comb += L / np.sqrt(n) * 2 * c
    return 2 * M0f * M0h, arch, comb, 2 * M0f * M0h + arch - comb

M0, Xi = data(Phi)
print(f"C0  int Phi e^(-w/2) = {M0:.15f} (xi(0) = 1/2);  cosTransform Phi(0) = {np.interp(0.0, TAU, Xi):.12f} (xi(1/2) = 0.497120778188)")
for xlev, p in ((3.0, 6), (10.0, 4), (40.0, 8)):
    a = np.log(xlev) / 2
    h = lambda w, a=a, p=p: np.where(np.abs(w) < a, (1 - (np.asarray(w) / a) ** 2) ** p, 0.0)
    pole, arch, comb, tot = pairing(Phi, h, a)
    print(f"level {xlev:g}, h = (1-(w/a)^2)^{p}: pole {pole:+.12f}  arch {arch:+.12f}  comb {comb:+.12f}  weilBInf Phi h = {tot:+.2e}")
    for X in (xlev, 2 * xlev, 4 * xlev):
        b = np.log(X) / 2
        def f(u, b=b):
            t = np.clip((b - np.abs(u)) / (0.25 * b), 0.0, 1.0)            # smooth step on the outer quarter of the window
            return Phi(u) * (t * t * (3 - 2 * t))
        _, _, _, tt = pairing(f, h, a)
        print(f"     Phi cut to level {X:g} (Phi(edge)/Phi(0) = {float(Phi(b) / Phi(0.0)):.1e}): weilBInf f h = {tt:+.3e}")
