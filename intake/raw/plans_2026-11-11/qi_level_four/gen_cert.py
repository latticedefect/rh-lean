# intake/raw/plans_2026-11-11/qi_level_four/gen_cert.py — rationalise certificate.json (6 decimals) and precheck it.
# Data for the Lean proof of MagicKW.lift; the Lean proof is the check, this script only sizes it.
# Usage (repository root): sage -python intake/raw/plans_2026-11-11/qi_level_four/gen_cert.py
import json, os
from fractions import Fraction
from multiprocessing import Pool
import mpmath as mp

HERE = "intake/raw/plans_2026-11-11/qi_level_four"
C = json.load(open(os.path.join(HERE, "certificate.json")))
R = lambda x: Fraction(round(x * 10 ** 6), 10 ** 6)
c = R(C["c"]); s = [R(x) for x in C["s"]]; d = [R(x) for x in C["d"]]


def F(t):
    mp.mp.dps = 30
    t = mp.mpf(t)
    k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
    K = 2 * k + mp.pi / mp.cosh(mp.pi * t) + mp.log(4) - mp.sqrt(2) * mp.log(2) * mp.cos(t * mp.log(2))
    L = mp.log(4)
    Pi = (mp.mpf(3) / 4 * mp.cos(t * L) + mp.mpf(5) / 2 * t * mp.sin(t * L)) / (t ** 2 + mp.mpf(1) / 4)
    w = (t ** 2 + mp.mpf(1) / 4) ** 2
    cos_sum = sum(mp.mpf(dj.numerator) / dj.denominator * mp.cos(t * mp.mpf(sj.numerator) / sj.denominator)
                  for dj, sj in zip(d, s))
    val = w * (K + mp.mpf(c.numerator) / c.denominator * Pi) + cos_sum
    return float(val), float(val / w)


if __name__ == "__main__":
    ts = [i * 0.0005 for i in range(0, 40001)]  # [0, 20]
    with Pool(14) as p:
        vals = p.map(F, ts, chunksize=500)
    i = min(range(len(ts)), key=lambda j: vals[j][1])
    ia = min(range(len(ts)), key=lambda j: vals[j][0])
    out = {"c": str(c), "s": [str(x) for x in s], "d": [str(x) for x in d],
           "sum_abs_d": float(sum(abs(x) for x in d)), "sum_d": float(sum(d)),
           "min_normalised_on_0_20": vals[i][1], "at": ts[i], "min_absolute_on_0_20": vals[ia][0], "at_abs": ts[ia],
           "F0": vals[0][0]}
    json.dump(out, open(os.path.join(HERE, "certificate_rational.json"), "w"), indent=1)
    print(json.dumps(out, indent=1))
