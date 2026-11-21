# Quick test (not a receipt): the kernel of xi, xiKernel(u) = 2 * Phi(|u|), against the values the skeleton uses.
# Run: /usr/bin/python3 intake/raw/plans_2026-11-21/hodge_kernel/scratch/kernel_moments.py
import math
def Phi2(u):
    a = abs(u); s = 0.0
    for n in range(1, 40):
        t = math.pi * n * n * math.exp(2 * a)
        if t > 700: break
        s += (2 * math.pi**2 * n**4 * math.exp(4.5 * a) - 3 * math.pi * n * n * math.exp(2.5 * a)) * math.exp(-t)
    return 2 * s
def integ(f, a, b, N=200000):
    h = (b - a) / N; s = 0.5 * (f(a) + f(b))
    for i in range(1, N): s += f(a + i * h)
    return s * h
print("pole moment of the kernel  int Phi e^{-u/2} =", integ(lambda u: Phi2(u) * math.exp(-u / 2), -6, 6), " (xi(0) = 1/2)")
print("int Phi =", integ(Phi2, -6, 6), " (xi(1/2) = 0.4971207782)")
print("int Phi^2 =", integ(lambda u: Phi2(u) ** 2, -6, 6), " (record: 0.319752)")
