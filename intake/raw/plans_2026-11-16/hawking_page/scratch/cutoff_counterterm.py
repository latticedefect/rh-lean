"""Quick test (scratch, not an experiment; no receipt). Run from the repository root:
  /usr/bin/python3 -I intake/raw/plans_2026-11-16/hawking_page/scratch/cutoff_counterterm.py

Source of the idea: hexagon:2611.00175v1 section 9. A sharp cut-off on modes keeps only some symmetries; what it
breaks comes back as the lowest operators the surviving symmetries allow, each with one finite coefficient, and that
coefficient is fixed by exact conditions, not by extrapolating in the cut-off.

Here the cut-off is the level x (window [-a, a], a = (1/2) log x). It keeps the reflection w -> -w, so in z = s - 1/2 a
factor it induces on the centred transform must be even in z: exp(c + k z^2 + ...). Tested on data already stored:

 Part F  2026-11-16_letter_envelope_reach/data/detail.json: eps = F/S - 1 at s = sigma + i tau, sigma in
         {0.55, 0.6, 0.75, 0.9}, tau = 0 ... 30 by 0.25, levels 2, 2.5, 3, 3.5, 4. Fit log(1 + eps) by real least
         squares to (a) c, (b) c + k z^2, (c) c + k1 z (odd, parity forbids it), (d) c + k z^2 + k4 z^4.
         Reported: the rms of log(1 + eps) left by each model, as a fraction of its rms about (a).
 Part Z  2026-11-12_door_ground_states/data/ladder.jsonl: the even ground state's stored zeros against zeta's
         (breathing_ladder_2/data/zeros.json): d_n = gamma_n(x) - gamma_n. A zero-free factor moves no zero, so d_n
         is the part of the mismatch that is not a factor. Fit log|d_n| = alpha + beta gamma_n per level.
"""
import json, math, cmath

ROOT = "compute/receipts/"


def lstsq(cols, y):
    """Real least squares by normal equations; cols: list of columns, y: list. Returns coefficients."""
    n = len(cols)
    A = [[sum(ci[k] * cj[k] for k in range(len(y))) for cj in cols] for ci in cols]
    b = [sum(ci[k] * y[k] for k in range(len(y))) for ci in cols]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(A[r][i]))
        A[i], A[p] = A[p], A[i]; b[i], b[p] = b[p], b[i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
            b[r] -= f * b[i]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (b[i] - sum(A[i][c] * x[c] for c in range(i + 1, n))) / A[i][i]
    return x


def part_F():
    det = json.load(open(ROOT + "2026-11-16_letter_envelope_reach/data/detail.json"))
    print("Part F: log(F/S) against even and odd factors in z = s - 1/2")
    print("level   TMAX  rms(log)   left by c+k z^2   by c+k1 z   by c+k z^2+k4 z^4      k            k4")
    for TMAX in (30.0, 20.0, 10.0):
        for x in sorted(det):
            zs, ls = [], []
            for sg in det[x]:
                q = det[x][sg]
                for i, (er, ei) in enumerate(zip(q["eps_re"], q["eps_im"])):
                    tau = 0.25 * i
                    if tau > TMAX:
                        break
                    zs.append(complex(float(sg) - 0.5, tau))
                    ls.append(cmath.log(1 + complex(er, ei)))
            # stack real and imaginary parts; coefficients real (F and S are real on the real axis)
            y = [v.real for v in ls] + [v.imag for v in ls]
            one = [1.0] * len(ls) + [0.0] * len(ls)
            z1 = [z.real for z in zs] + [z.imag for z in zs]
            z2 = [(z * z).real for z in zs] + [(z * z).imag for z in zs]
            z4 = [(z ** 4).real for z in zs] + [(z ** 4).imag for z in zs]

            def left(cols):
                co = lstsq(cols, y)
                r = [y[k] - sum(c * col[k] for c, col in zip(co, cols)) for k in range(len(y))]
                return math.sqrt(sum(v * v for v in r) / len(ls)), co
            r0, _ = left([one])
            r2, c2 = left([one, z2])
            r1, _ = left([one, z1])
            r4, c4 = left([one, z2, z4])
            print(f"{x}  {TMAX:4.0f}  {r0:9.3e}   {r2 / r0:8.3f}          {r1 / r0:8.3f}    {r4 / r0:8.3f}"
                  f"          {c2[1]:+.3e}   {c4[2]:+.3e}")
        print()


def part_Z():
    zeta = json.load(open(ROOT + "2026-11-12_breathing_ladder_2/data/zeros.json"))["zeta"]
    rows = {}
    for line in open(ROOT + "2026-11-12_door_ground_states/data/ladder.jsonl"):
        r = json.loads(line)
        if r["rung"] == 1:
            rows[r["x"]] = r
    print("Part Z: the even ground state's zeros against zeta's, d_n = gamma_n(x) - gamma_n")
    print("level   d_1 ... d_6                                                              beta   (pi/4 = 0.785, a)")
    for x in ("2.0000", "2.5000", "3.0000", "3.5000", "4.0000"):
        r = rows[x]
        zs = r["even"]["zeros"][0]
        ds = []
        for g in zeta:
            near = min(zs, key=lambda v: abs(v - g)) if zs else None
            ds.append(None if near is None or abs(near - g) > 2.0 else near - g)
        pts = [(g, math.log(abs(d))) for g, d in zip(zeta, ds) if d not in (None, 0.0)]
        beta = float("nan")
        if len(pts) >= 3:
            al, beta = lstsq([[1.0] * len(pts), [p[0] for p in pts]], [p[1] for p in pts])
        print(x, " ".join("   none   " if d is None else f"{d:+.2e}" for d in ds), f"  {beta:6.3f}   a = {r['a']:.3f}")
    r = rows["4.0000"]
    zs = r["even"]["zeros"][0]
    print("\nlevel 4: ratio gamma_n(x)/gamma_n - 1 (a rescaling of the height would make these equal):")
    print(" ".join(f"{min(zs, key=lambda v: abs(v - g)) / g - 1:+.2e}" for g in zeta))


if __name__ == "__main__":
    part_F()
    part_Z()
