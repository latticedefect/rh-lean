#!/usr/bin/env python3
"""Quick test (not a receipt): how the two ergospheres of the fold rung D touch, as D grows (Tom 2026-11-19: "as D increases do
measure how the ergosphere touch?").

Fold rung D: M = D/4, a = sqrt(D - 1)/2 (KerrComplexTime.foldKerr_*), ergosurfaces r = M ± sqrt(M² − a² cos² θ) (ergo_mirror); past the
pole θ = iy, cos θ = cosh y, and both reach r = M at y* = arcosh(M/a) = ½ log(r₊/r₋) = ½ log(D − 1) (ergo_touch, foldKerr_touch).
Measured here from those formulas, float64, standard library only:
  ys        the touch angle, arcosh(M/a), against ½ log(D − 1)
  width     r₊ − r₋, the gap between the surfaces at the pole (where the imaginary part starts)
  c         the strength of the square-root edge: r± − M ≈ ± c sqrt(ys − y) as y → ys; by hand c² = a² sinh(2 ys) = D(D − 2)/8
  phi       the angle from the axis of the common tangent at the touch, in the drawing plane (Im ρ, z) = (sqrt(r² + a²) sinh y, r cosh y),
            parametrised by t with y = ys − t², the outer surface for t > 0 and the inner for t < 0; by hand tan phi = (D − 2)/sqrt(D² + 4D − 4)
  kink      the angle between the two one-sided tangents at the touch (0 means the surfaces meet with one tangent: they kiss)
  kappa·M   the curvature of the joined loop at the touch, times M (scale-free)
Run: /usr/bin/python3 -I touch_vs_D.py
"""
import math


def geom(D):
    M, a = D / 4, math.sqrt(D - 1) / 2
    rp, rm = M + math.sqrt(M * M - a * a), M - math.sqrt(M * M - a * a)
    ys = math.acosh(M / a)
    return M, a, rp, rm, ys


def surf(D, y, sg):
    M, a, *_ = geom(D)
    return M + sg * math.sqrt(max(0.0, M * M - a * a * math.cosh(y) ** 2))


def X(D, t):
    """the joined loop near the touch, in the drawing plane: t > 0 outer surface, t < 0 inner, y = ys − t²."""
    M, a, rp, rm, ys = geom(D)
    y = ys - t * t
    r = surf(D, y, 1 if t >= 0 else -1)
    return (math.sqrt(r * r + a * a) * math.sinh(y), r * math.cosh(y))


def main():
    print(f"{'D':>6} {'ys':>9} {'½log(D-1)':>9} {'width':>8} {'c num':>9} {'c hand':>9} {'phi num':>8} {'phi hand':>8} {'kink':>9} {'kappa·M':>9}")
    for D in [2.2, 2.5, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32, 36, 64, 100]:
        M, a, rp, rm, ys = geom(D)
        d = 1e-10
        c_num = (surf(D, ys - d, 1) - M) / math.sqrt(d)
        c_hand = math.sqrt(D * (D - 2) / 8)
        h = 1e-5
        p0, pp, pm = X(D, 0.0), X(D, h), X(D, -h)
        tp = ((pp[0] - p0[0]) / h, (pp[1] - p0[1]) / h)          # one-sided tangent, outer side
        tm = ((p0[0] - pm[0]) / h, (p0[1] - pm[1]) / h)          # one-sided tangent, inner side (direction of travel t ↑)
        ang = lambda v: math.atan2(v[0], v[1])                   # angle from the axis z
        phi = math.degrees(ang(tp))
        phi_hand = math.degrees(math.atan((D - 2) / math.sqrt(D * D + 4 * D - 4)))
        kink = math.degrees(abs(ang(tp) - ang(tm)))
        H = 1e-3
        q0, q1, q2 = X(D, -H), X(D, 0.0), X(D, H)
        x1 = ((q2[0] - q0[0]) / (2 * H), (q2[1] - q0[1]) / (2 * H))
        x2 = ((q2[0] - 2 * q1[0] + q0[0]) / H ** 2, (q2[1] - 2 * q1[1] + q0[1]) / H ** 2)
        kappa = abs(x1[0] * x2[1] - x1[1] * x2[0]) / math.hypot(*x1) ** 3
        print(f"{D:6.1f} {ys:9.5f} {math.log(D - 1) / 2:9.5f} {rp - rm:8.3f} {c_num:9.5f} {c_hand:9.5f} {phi:8.3f} {phi_hand:8.3f} {kink:9.2e} {kappa * M:9.4f}")


if __name__ == '__main__':
    main()
