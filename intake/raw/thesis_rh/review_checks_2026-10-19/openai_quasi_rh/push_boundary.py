"""How far can OpenAI's 7/8 move under their own constraints, with the geometry free?

Geometry (paper eq. old-eq:5.1, generalized): l_y = l_x + b, ell = 1 - 2 l_x - b, h = 2 - 3 l_x - b.
Boundary from the low estimate (old-eq:5.11): sigma0 = 1 - h/6 + b/12 = 2/3 + l_x/2 + b/4.
High exponent at d = h (eq:common-high-exponent, generalized):
  E = -1 + l_x/2 - b/12 + q*ell + h*R + delta*(3 - 4 l_x - 2 b)/2,
with the balanced row exponent R_* of Prop. detector-counts (alpha = 5/6; D_x, P_x as stated,
derived at kappa ~ 3/4, conservative for smaller boundaries).
Constraints kept: endpoint certificate -E_* > 0 on 1/50 <= delta <= alpha, 0 <= x <= 1/2;
small rows h(17/50 - 1/6) < l_y/2; central h < sigma0; low-side lengths ell > 0,
l_y - ell - 11 b / 6 >= 0, l_x - ell >= 0, b > 0.
"""
from fractions import Fraction as F

ALPHA = 5 / 6


def geometry(lx, b):
    ly = lx + b
    ell = 1 - 2 * lx - b
    h = 2 - 3 * lx - b
    s0 = 2 / 3 + lx / 2 + b / 4
    return ly, ell, h, s0


def neg_E_star(lx, b, delta, x):
    ly, ell, h, s0 = geometry(lx, b)
    q = x * delta
    D = 3 - 17 * x / 9
    P = (2 - 8 * x / 9) * (1 - x)
    J = (ALPHA - delta) * D + delta * P
    R = 1 - delta + (ALPHA - delta) * delta * P / (2 * J)
    E = -1 + lx / 2 - b / 12 + q * ell + h * R + delta * (3 - 4 * lx - 2 * b) / 2
    return -E


def min_certificate(lx, b, nd=400, nx=60):
    best = float("inf")
    for i in range(nd + 1):
        delta = 1 / 50 + (ALPHA - 1 / 50) * i / nd
        for j in range(nx + 1):
            x = 0.5 * j / nx
            best = min(best, neg_E_star(lx, b, delta, x))
    return best


def feasible(lx, b):
    ly, ell, h, s0 = geometry(lx, b)
    if b <= 0 or ell <= 0:
        return False, "lengths"
    if ly - ell - 11 * b / 6 < 0 or lx - ell < 0:
        return False, "low-side lengths"
    if h * (17 / 50 - 1 / 6) >= ly / 2:
        return False, "small rows"
    if h >= s0:
        return False, "central h < sigma0"
    m = min_certificate(lx, b)
    if m <= 0:
        return False, f"certificate {m:.3g}"
    return True, f"certificate min {m:.3g}"


# 1. Reproduce OpenAI's point.
lx0, b0 = 17 / 48, 1 / 8
print("OpenAI geometry: sigma0 =", geometry(lx0, b0)[3], feasible(lx0, b0))
print("  paper bound 49/440640 =", 49 / 440640)

# 2. Scan the geometry for the lowest feasible boundary.
best = None
steps = 240
for i in range(1, steps):
    lx = 0.25 + 0.25 * i / steps
    for k in range(1, steps):
        b = 0.25 * k / steps
        s0 = geometry(lx, b)[3]
        if best is not None and s0 >= best[0]:
            continue
        ok, why = feasible(lx, b)
        if ok:
            best = (s0, lx, b, why)
print("lowest feasible boundary:", best)
if best:
    s0, lx, b, _ = best
    ly, ell, h, _ = geometry(lx, b)
    print(f"  l_x={lx:.5f} b={b:.5f} l_y={ly:.5f} ell={ell:.5f} h={h:.5f}")
    print("  as fraction ~", F(s0).limit_denominator(200))
