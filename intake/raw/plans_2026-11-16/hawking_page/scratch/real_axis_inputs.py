"""Quick test (scratch, not an experiment; no receipt). Run from the repository root:
  sage -python intake/raw/plans_2026-11-16/hawking_page/scratch/real_axis_inputs.py

For an even theta on [-a, a] with transform F(z) = int theta(w) e^(z w) dw, z = s - 1/2:
  log F(z) = log F(0) + c2 z^2 + c4 z^4 + ...,  c2 = m2/2,  c4 = m4/24 - m2^2/8,  m_j = <w^j> (theta as a density).
If every zero of F is on the line, c2 = sum_n 1/gamma_n^2. The same holds for the target Xi with its own kernel.
So the envelope E = F/Xi (normalised) has log E = (c2(theta) - c2(Xi)) z^2 + (c4(theta) - c4(Xi)) z^4 + ...:
its numbers are differences of cumulants of the ground state and of Xi's kernel.

 Part M  all 562 stored levels: k_T = c2(theta_x) - c2(Xi) and k4_T from the stored Legendre coefficients (exact moments),
         against k from the stored E(3) (envelope_gaussian.py) and against the count of zeros the window cannot hold:
         rung 1: -1/(4 pi^2 x);  rung 2: -1/(pi^2 sqrt x)   (by hand: density of zeros of the target above the height
         where it passes a/pi, a = (1/2) log x).
 Part R  the real-axis inputs of the door: E_x(t) at real t = 0.6, 1, 1.5, 3, 5, 10, 20, 40 at selected levels
         (hseg: toward 1 on a segment; hbdR: bounded in the level at each real t).
 Part Z  sum over the zeros of F on the line (found to height TZ, lattice tail after) against c2 = m2/2, rung 1. Equal
         iff no zero is off the line. Only levels where the edge value theta(a) is far above the stored accuracy
         (about 1e-5) are meaningful: the far zeros are set by the edge.
"""
import sys, os, json, math

ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "centred_envelope"))
import centred_envelope as ce
import mpmath as mp

mp.mp.dps = 40
REC = "compute/receipts/2026-11-17_centred_envelope/data/"


def cum_target(rung):
    f = lambda s: mp.log(ce.target(mp, rung, s))
    h = mp.mpf("0.5")
    return float(mp.diff(f, h, 2) / 2), float(mp.diff(f, h, 4) / 24)


def moments(v, a):
    r1, r2 = v[1] / v[0], v[2] / v[0]
    m2 = a * a * (1 / 3 + 2 / 15 * r1)
    m4 = a ** 4 * (1 / 5 + 4 / 35 * r1 + 8 / 315 * r2)
    return m2, m4


def slope(pts):
    n = len(pts); sx = sum(p[0] for p in pts); sy = sum(p[1] for p in pts)
    return (n * sum(p[0] * p[1] for p in pts) - sx * sy) / (n * sum(p[0] ** 2 for p in pts) - sx * sx)


def part_M():
    summ = {(r["rung"], r["x"]): r for r in map(json.loads, open(REC + "summary.jsonl"))}
    for rung in (1, 2):
        c2X, c4X = cum_target(rung)
        rows = ce.load(ce.LADDER, rung)
        xs = sorted(rows, key=float)
        law = (lambda x: -1 / (4 * math.pi ** 2 * x)) if rung == 1 else (lambda x: -1 / (math.pi ** 2 * math.sqrt(x)))
        print(f"Part M, rung {rung}: c2(Xi) = {c2X:.10f}, c4(Xi) = {c4X:.4e};  {len(xs)} levels")
        print("   level     k_T (moments)   k from E(3)    k_T / law    k4_T")
        pts, worst = [], 0.0
        for i, x in enumerate(xs):
            v = rows[x]["even"]["vec"][0]
            a = math.log(float(x)) / 2
            m2, m4 = moments(v, a)
            kT = m2 / 2 - c2X
            k4T = (m4 / 24 - m2 * m2 / 8) - c4X
            kE = math.log(summ[(rung, x)]["trace"]["3:0"][0]) / 4
            pts.append((math.log(float(x)), math.log(-kT)))
            worst = max(worst, abs(kE / kT - 1))
            if i % max(1, len(xs) // 10) == 0 or i == len(xs) - 1:
                print(f"   {x:>7}  {kT:+.6e}  {kE:+.6e}   {kT / law(float(x)):6.3f}     {k4T:+.3e}")
        half = [p for p in pts if p[0] >= math.log(float(xs[len(xs) // 2]))]
        print(f"   k_T < 0 at every level: {all(p[1] == p[1] for p in pts)};  max |k(E3)/k_T - 1| = {worst:.3e};"
              f"  slope of log|k_T| in log x: all {slope(pts):+.3f}, upper half {slope(half):+.3f}\n")


def part_R():
    ts = ["0.6", "1", "1.5", "3", "5", "10", "20", "40"]
    for rung, levels in ((1, ("1.5000", "2.0000", "2.5000", "3.0000", "3.5000", "4.0000")),
                         (2, ("2.500", "5.000", "10.000", "15.000", "20.000"))):
        rows = ce.load(ce.LADDER, rung)
        X2 = ce.target(mp, rung, mp.mpf(2))
        print(f"Part R, rung {rung}: E_x(t) at real t =", ", ".join(ts))
        for x in levels:
            T, a = ce.transform(mp, rows[x]["even"]["vec"][0], x)
            T2 = T(mp.mpf(2))
            vals = [T(mp.mpf(t)) / T2 * X2 / ce.target(mp, rung, mp.mpf(t)) for t in ts]
            print(f"   {x:>7}  " + "  ".join(f"{float(v.real):.5f}" if abs(v) > 1e-3 else f"{float(v.real):.2e}" for v in vals))
        print()


def part_Z(TZ=3000.0):
    import numpy as np
    from scipy.special import spherical_jn, polygamma
    from scipy.optimize import brentq
    rows = ce.load(ce.LADDER, 1)
    print(f"Part Z, rung 1: zeros of F on the line to height {TZ:.0f} (lattice tail after) against c2 = m2/2")
    print("   level   theta(a)/theta(0)   zeros   sum 1/gamma^2 (+tail)   m2/2          difference")
    for x in ("1.5000", "1.7500", "2.0000", "2.2500", "2.5000", "3.0000", "4.0000"):
        v = np.array(rows[x]["even"]["vec"][0], dtype=float)
        a = math.log(float(x)) / 2
        sg = np.array([(-1) ** i for i in range(len(v))], dtype=float)
        n = np.arange(len(v)) * 2

        def F(tau):
            y = np.atleast_1d(a * np.asarray(tau, dtype=float))
            return (v * sg) @ np.array([spherical_jn(int(k), y) for k in n])
        grid = np.arange(0.0, TZ, 0.02 * math.pi / a)
        f = F(grid)
        idx = np.nonzero(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]
        zs = [brentq(lambda t: float(F(t)[0]), grid[i], grid[i + 1], xtol=1e-11) for i in idx]
        s2 = sum(1 / z ** 2 for z in zs)
        tail = (a / math.pi) ** 2 * float(polygamma(1, 1 + zs[-1] * a / math.pi))
        m2, _ = moments(list(v), a)
        P = np.array([1.0, -0.5, 0.375, -0.3125, 0.2734375])
        edge = float(v.sum())
        centre = float(sum(v[i] * (math.comb(2 * i, i) / 4.0 ** i) * (-1) ** i for i in range(len(v))))
        print(f"   {x}   {edge / centre:+.2e}        {len(zs):5d}   {s2 + tail:.9f}             {m2 / 2:.9f}   {s2 + tail - m2 / 2:+.2e}")
    print()


if __name__ == "__main__":
    part_M()
    part_R()
    part_Z()
