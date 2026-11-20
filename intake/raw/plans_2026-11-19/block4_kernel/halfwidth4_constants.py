"""Constants for KernelBlock4/HalfWidth.lean: a = halfWidth 4 = log 2 = log(1 + 1^-1) between sLog(1/3, K) and
sLog(1/3, K) + tLog(1/3, K), rounded outward to the 2^-PB grid. Run: sage -python intake/raw/plans_2026-11-19/block4_kernel/halfwidth4_constants.py"""
from sage.all import QQ, floor, ceil, RealField
K, PB = 140, 420
x = QQ(1) / 3
s = sum(2 * (1 / (2 * QQ(k) + 1)) * x ** (2 * k + 1) for k in range(K))
t = 2 * (1 / (2 * QQ(K) + 1)) * x ** (2 * K + 1) / (1 - x ** 2)
lo = floor(s * 2 ** PB); hi = ceil((s + t) * 2 ** PB)
print("K =", K, "PB =", PB); print("aLo numerator =", lo); print("aHi numerator =", hi)
print("width", RealField(60)((hi - lo) / QQ(2) ** PB), " log 2 in:", RealField(500)(QQ(lo) / 2 ** PB) <= RealField(500)(2).log() <= RealField(500)(QQ(hi) / 2 ** PB))
