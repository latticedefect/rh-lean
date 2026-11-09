"""The dyadic enclosure of a = log(7/2)/2 used by KernelBlock/HalfWidth.lean (exact Fractions, standard library).
log 2 = log(1 + 1/1), log(7/4) = log(1 + (4/3)^(-1)); the series sum_{k<K} 2/(2k+1) x^(2k+1), x = 1/(2a+1), and its tail
2/(2K+1) x^(2K+1)/(1 - x^2) (FarFloor.sum_le_log_one_add_inv, log_one_add_inv_le)."""
from fractions import Fraction as F
from math import floor, ceil
def S(x, K): return sum(F(2, 2 * k + 1) * x ** (2 * k + 1) for k in range(K))
def Tl(x, K): return F(2, 2 * K + 1) * x ** (2 * K + 1) / (1 - x * x)
K2, K74, P = 70, 60, 220
x2, x74 = F(1, 3), F(3, 11)
lo = (S(x2, K2) + S(x74, K74)) / 2
hi = (S(x2, K2) + Tl(x2, K2) + S(x74, K74) + Tl(x74, K74)) / 2
loN = floor(lo * 2 ** P); hiN = ceil(hi * 2 ** P)
print("aLoN =", loN); print("aHiN =", hiN)
print("width =", float(F(hiN - loN, 2 ** P)))
import decimal; decimal.getcontext().prec = 80
print("aLo ~", decimal.Decimal(loN) / decimal.Decimal(2 ** P))
