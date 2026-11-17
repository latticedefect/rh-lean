"""Quick test (scratch, not an experiment; no receipt). Run from the repository root:
  sage -python intake/raw/plans_2026-11-16/hawking_page/scratch/envelope_gaussian.py grid   (recomputes E at 10 levels, ~1 min)
  sage -python intake/raw/plans_2026-11-16/hawking_page/scratch/envelope_gaussian.py all    (stored summary only, instant)

Idea (hexagon:2611.00175v1 section 9): a sharp cut-off returns what it breaks as the lowest terms the surviving symmetry
allows, each with one finite coefficient, and the coefficient is fixed by exact conditions, not by extrapolating.

Object: the envelope of 2026-11-17_centred_envelope, E_x(s) = (T theta_x(s) / T theta_x(2)) * (Xi(2) / Xi(s)), theta_x the
stored even ground state of level x, T the centred transform. The level keeps the reflection, so E is even in z = s - 1/2;
the lowest allowed term is exp(k (z^2 - 9/4)) (E(2) = 1 at z = 3/2).

 grid: E is recomputed with the generator's own functions on its grid (sigma in {0.6, 0.75, 1, 1.5, 2, 3}, tau = 0 ... 30
       by 0.5) at rung 1 levels 2, 2.5, 3, 3.5, 4 and rung 2 levels 5, 8, 10, 15, 20. The numbers k (and k4, for
       exp(k (z^2 - 9/4) + k4 (z^4 - 81/16))) are fixed from REAL-AXIS values only:
         R1: k from E(3) alone;   R2: k, k4 from E(3) and E(1) exactly.
       Reported: max |E - 1| (nothing removed) and max |E / E_pred - 1| on the grid up to heights 10, 20, 30.
 all:  on all 562 stored levels, k from the stored E(3), and the relative error of the prediction at the three stored
       complex points 0.75 + 10i, 0.75 + 20i, 1 + 20i; the slope of log |k| against log x.
"""
import sys, os, json, math, cmath

ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, "compute", "sage", "centred_envelope"))
REC = "compute/receipts/2026-11-17_centred_envelope/data/"
Z2 = 1.5 ** 2
Z4 = 1.5 ** 4


def pred(k, k4, z):
    return cmath.exp(k * (z * z - Z2) + k4 * (z ** 4 - Z4))


def grid():
    import centred_envelope as ce
    ce._init(REC + "targets.json")
    out = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "envelope_gaussian_grid.jsonl"), "w")
    print("rung level      k (R1)       k (R2)       k4 (R2)   | max|E-1| to 10, 20, 30      | R1: max|E/pred-1| to 10, 20, 30"
          "   | R2: to 10, 20, 30")
    for rung, levels in ((1, ("2.0000", "2.5000", "3.0000", "3.5000", "4.0000")),
                         (2, ("5.000", "8.000", "10.000", "15.000", "20.000"))):
        rows = ce.load(ce.LADDER, rung)
        for xs in levels:
            r = ce.level(rung, xs, rows[xs]["even"]["vec"][0])
            E = {(sg, k): complex(*r["E"][sg][k]) for sg in ce.SIGMAS for k in range(ce.NT30)
                 if r["resolved"][sg][k] == "1"}
            e3, e1 = E[("3", 0)].real, E[("1", 0)].real
            k1 = math.log(e3) / (2.5 ** 2 - Z2)
            # R2: solve k (z^2 - 9/4) + k4 (z^4 - 81/16) = log E at z = 5/2 and z = 1/2
            a11, a12, b1 = 2.5 ** 2 - Z2, 2.5 ** 4 - Z4, math.log(e3)
            a21, a22, b2 = 0.5 ** 2 - Z2, 0.5 ** 4 - Z4, math.log(e1)
            det = a11 * a22 - a12 * a21
            k2, k4 = (b1 * a22 - a12 * b2) / det, (a11 * b2 - a21 * b1) / det
            res = {}
            for name, (ka, kb) in (("raw", (0.0, 0.0)), ("R1", (k1, 0.0)), ("R2", (k2, k4))):
                res[name] = []
                for kmax in (20, 40, 60):
                    res[name].append(max(abs(v / pred(ka, kb, complex(float(sg) - 0.5, k / 2)) - 1)
                                         for (sg, k), v in E.items() if k <= kmax))
            f = lambda t: ", ".join(f"{v:9.3e}" for v in t)
            print(f"{rung}    {xs:>7}  {k1:+.4e}  {k2:+.4e}  {k4:+.3e} | {f(res['raw'])} | {f(res['R1'])} | {f(res['R2'])}",
                  flush=True)
            out.write(json.dumps({"rung": rung, "x": xs, "k_R1": k1, "k_R2": k2, "k4_R2": k4, "max": res,
                                  "unresolved": sum(c == "0" for sg in ce.SIGMAS for c in r["resolved"][sg])}) + "\n")
    out.close()


def allv():
    rows = [json.loads(l) for l in open(REC + "summary.jsonl")]
    pts = {"0.75:20": complex(0.25, 10), "0.75:40": complex(0.25, 20), "1:40": complex(0.5, 20)}
    for rung in (1, 2):
        rr = sorted((r for r in rows if r["rung"] == rung), key=lambda r: float(r["x"]))
        print(f"rung {rung}: {len(rr)} levels.  level   k from E(3)   |E-1| and |E/pred-1| at 0.75+10i, 0.75+20i, 1+20i")
        lx, lk = [], []
        for i, r in enumerate(rr):
            e3 = r["trace"]["3:0"][0]
            k = math.log(e3) / 4
            lx.append(math.log(float(r["x"]))); lk.append(math.log(-k))
            if i % max(1, len(rr) // 12) == 0 or i == len(rr) - 1:
                s = "  ".join(f"{abs(complex(*r['trace'][p]) - 1):9.3e} {abs(complex(*r['trace'][p]) / pred(k, 0, z) - 1):9.3e}"
                              for p, z in pts.items())
                print(f"  {r['x']:>7}  {k:+.4e}   {s}")
        for lo, hi in (((2, 4), (3, 4)) if rung == 1 else ((5, 20), (10, 20))):
            sel = [(a, b) for a, b in zip(lx, lk) if math.log(lo) - 1e-9 <= a <= math.log(hi) + 1e-9]
            n = len(sel); sx = sum(a for a, _ in sel); sy = sum(b for _, b in sel)
            sl = (n * sum(a * b for a, b in sel) - sx * sy) / (n * sum(a * a for a, _ in sel) - sx * sx)
            print(f"  slope of log|k| against log x on [{lo}, {hi}]: {sl:+.3f}")
        print()


if __name__ == "__main__":
    (grid if sys.argv[1:] == ["grid"] else allv)()
