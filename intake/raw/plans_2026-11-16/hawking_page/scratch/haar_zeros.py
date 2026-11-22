# Quick test (scratch, not a receipt): the Hawking-Page paper's zero-temperature action against the zeta zeros.
# Tom 2026-11-22 (reading 2611.00175 again). At z = 0 the free action (13) is N^2 sum |u_n|^2/n, the Haar measure, so
# E|tr U^n|^2 = n (exactly min(n, N), Diaconis-Shahshahani). The zeros' counterpart is Montgomery's form factor
# F(alpha) = (2 pi/(T log T)) sum_{0<g,g'<=T} T^{i alpha (g - g')} 4/(4 + (g - g')^2): F = |alpha| + T^{-2|alpha|} log T for
# |alpha| <= 1 (a theorem under RH), conjecturally 1 for |alpha| >= 1 (the analogue of min(n, N) with n/N = alpha).
# Part A: random Haar unitaries (QR of complex Gaussians), N = 40, 2000 samples, E|tr U^n|^2 for n = 1..80.
# Part B: zeta zeros up to height T from PARI (lfunzeros), F(alpha) on a grid, against |alpha| + T^{-2|alpha|} log T and 1.
import math, numpy as np
from sage.all import pari
rng = np.random.default_rng(1)
N, S = 40, 2000
acc = np.zeros(81)
for _ in range(S):
    Z = (rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))) / math.sqrt(2)
    Q, R = np.linalg.qr(Z)
    Q = Q * (np.diag(R) / np.abs(np.diag(R)))
    ev = np.linalg.eigvals(Q)
    for n in range(1, 81):
        acc[n] += abs(np.sum(ev ** n)) ** 2
acc /= S
print(f"Part A: Haar U(N), N = {N}, {S} samples: E|tr U^n|^2 against min(n, N)")
print("  " + ", ".join(f"n={n}: {acc[n]:.1f} ({min(n, N)})" for n in [1, 5, 10, 20, 30, 40, 50, 60, 80]))
T = 5000.0
g = np.array([float(x) for x in pari(f'lfunzeros(lfuncreate(1), {T})')])
print(f"\nPart B: {len(g)} zeta zeros up to T = {T:.0f} (PARI), first {g[0]:.6f}")
d = g[:, None] - g[None, :]
w = 4 / (4 + d ** 2)
L = math.log(T)
for a in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0, 1.25, 1.5, 2.0]:
    F = (2 * math.pi / (T * L)) * np.real(np.sum(np.exp(1j * a * L * d) * w))
    pred = (abs(a) + T ** (-2 * abs(a)) * L) if abs(a) <= 1 else 1.0
    print(f"  alpha = {a:4.2f}: F = {F:7.4f}   Montgomery {'(RH theorem)' if abs(a) <= 1 else '(conjecture)'} {pred:7.4f}   Haar min(alpha, 1) = {min(abs(a), 1):.2f}")

# Part C: Part B's plateau sits at N(T)/(T log T/2 pi) = 0.667 because log T stands in for the local density log(g/2 pi).
# Unfold instead: x_j = (g_j/2 pi) log(g_j/(2 pi e)) + 7/8 (mean spacing 1), taper h_j = sin^2(pi j/n), and
# K(tau) = |sum_j h_j e^{2 pi i tau x_j}|^2 / sum_j h_j^2, averaged over tau in [tau - 0.05, tau + 0.05] (41 points).
# Haar prediction (the spectral form factor of U(N), from E|tr U^n|^2 = min(n, N)): K(tau) = min(tau, 1).
x = (g / (2 * math.pi)) * np.log(g / (2 * math.pi * math.e)) + 7 / 8
n = len(x); j = np.arange(n); h = np.sin(math.pi * (j + 0.5) / n) ** 2
H2 = np.sum(h ** 2)
print(f"\nPart C: {n} unfolded zeros, tapered spectral form factor K(tau), window-averaged, against Haar min(tau, 1)")
for tau in [0.1, 0.2, 0.3, 0.5, 0.7, 0.9, 1.0, 1.1, 1.3, 1.5, 2.0, 3.0]:
    ts = np.linspace(tau - 0.05, tau + 0.05, 41)
    K = np.mean([abs(np.sum(h * np.exp(2j * math.pi * t * x))) ** 2 / H2 for t in ts])
    print(f"  tau = {tau:4.2f}: K = {K:6.3f}   Haar {min(tau, 1):5.2f}")
