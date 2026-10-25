"""
rule_gen.sage (2026-09-27)
18-point rule on [-1,1]: Gauss-Legendre nodes/weights (mpmath Newton, 60 digits) rounded to integers at scale 2^64,
exactly symmetric (y_{17-j} = -y_j, w_{17-j} = w_j). Reports the exact moment defects
|int y^k - sum w_j y_j^k| for k <= 35 (exact rationals) and S36 = sum |w_j| |y_j|^36. Writes rule18.json.
"""
import mpmath as mp, json
from fractions import Fraction as F
mp.mp.dps = 60
n = 18; SC = 2 ** 64
def legP(n, x):
    p0, p1 = mp.mpf(1), x
    for m in range(1, n):
        p0, p1 = p1, ((2*m+1)*x*p1 - m*p0)/(m+1)
    return p1, n*(x*p1 - p0)/(x*x - 1)
xs, ws = [], []
for j in range(n // 2):
    x = mp.cos(mp.pi*(j+mp.mpf(3)/4)/(n+mp.mpf(1)/2))
    for _ in range(200):
        p, dp = legP(n, x); dx = p/dp; x -= dx
        if abs(dx) < mp.mpf(10)**-55: break
    p, dp = legP(n, x)
    xs.append(x); ws.append(2/((1-x*x)*dp*dp))
Y = [int(mp.nint(x * SC)) for x in xs]; W = [int(mp.nint(w * SC)) for w in ws]
Yall = Y + [-y for y in reversed(Y)]; Wall = W + list(reversed(W))
ys = [F(y, SC) for y in Yall]; wts = [F(w, SC) for w in Wall]
worst = F(0)
for k in range(36):
    exact = F(2, k + 1) if k % 2 == 0 else F(0)
    mom = sum(w * y ** k for w, y in zip(wts, ys))
    d = abs(exact - mom); worst = max(worst, d)
    print(f"k={k} defect={float(d):.3e}")
S36 = sum(abs(w) * abs(y) ** 36 for w, y in zip(wts, ys))
print("max defect", float(worst), "vs 2^-60 =", 2.0 ** -60, "S36", float(S36), "max|y|", float(max(abs(y) for y in ys)))
json.dump({"Y": [str(v) for v in Yall], "W": [str(v) for v in Wall], "scale_bits": 64}, open("rule18.json", "w"), indent=1)
