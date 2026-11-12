# intake/raw/plans_2026-11-12/qi_level_five/gen_cert.py — extract the sparse level-5 certificate from the receipt
# compute/receipts/2026-11-12_qi_five_magicW (positive), rationalise it (6 decimals) and precheck it numerically.
# Data for the Lean proof of MagicKW5.lift; the Lean proof is the check, this script only sizes it.
# The photon coefficient is written c = c' * sqrt5 / 2 with c' rational: Pi_{log 5}(t) = (2/sqrt5)(cos(tL) + 3t sin(tL))/(t^2+1/4),
# so c * Pi = c' (cos(tL) + 3t sin(tL))/(t^2+1/4) and the checker never meets sqrt5.
# Usage (repository root): sage -python intake/raw/plans_2026-11-12/qi_level_five/gen_cert.py
import json, os
from fractions import Fraction
from multiprocessing import Pool
import mpmath as mp

HERE = "intake/raw/plans_2026-11-12/qi_level_five"
REC = "compute/receipts/2026-11-12_qi_five_magicW/data/rows.json"
rows = json.load(open(REC))
sp = [r for r in rows["sparse"] if r.get("ok") and r["J"] == 160 and r["delta"] == 0.05]
assert len(sp) == 1, sp
r = sp[0]
act = [j for j, x in enumerate(r["d"]) if abs(x) > 1e-9]
cert = {"source": f"{REC}, sparse pass (J=160, delta=0.05, D=1000, target m={r['m_target']:.6f})",
        "c": r["c"], "s": [r["s"][j] for j in act], "d": [r["d"][j] for j in act], "j_index": act,
        "fine_min_normalised": r["fine_min"], "fine_argmin": r["fine_argmin"], "tail_lower_bound_tau_ge_40": r["tail"]}
json.dump(cert, open(os.path.join(HERE, "certificate.json"), "w"), indent=1)

R = lambda x: Fraction(round(x * 10 ** 6), 10 ** 6)
mp.mp.dps = 30
cp = R(float(2 * mp.mpf(cert["c"]) / mp.sqrt(5)))      # c' = 2c/sqrt5
s = [R(x) for x in cert["s"]]
d = [R(x) for x in cert["d"]]
LOG5 = mp.log(5)
assert all(mp.mpf(x.numerator) / x.denominator > LOG5 for x in s), "a rounded frequency is not beyond log 5"


def F(t):
    mp.mp.dps = 30
    t = mp.mpf(t)
    k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
    K = (2 * k + mp.pi / mp.cosh(mp.pi * t) + mp.log(4) - mp.sqrt(2) * mp.log(2) * mp.cos(t * mp.log(2))
         - mp.log(2) * mp.cos(t * mp.log(4)))
    P = (mp.cos(t * LOG5) + 3 * t * mp.sin(t * LOG5)) / (t ** 2 + mp.mpf(1) / 4)   # c Pi = c' P
    w = (t ** 2 + mp.mpf(1) / 4) ** 2
    cos_sum = sum(mp.mpf(dj.numerator) / dj.denominator * mp.cos(t * mp.mpf(sj.numerator) / sj.denominator)
                  for dj, sj in zip(d, s))
    val = w * (K + mp.mpf(cp.numerator) / cp.denominator * P) + cos_sum
    return float(val), float(val / w)


if __name__ == "__main__":
    ts = [i * 0.0005 for i in range(0, 40001)]  # [0, 20]
    with Pool(14) as p:
        vals = p.map(F, ts, chunksize=500)
    i = min(range(len(ts)), key=lambda j: vals[j][1])
    ia = min(range(len(ts)), key=lambda j: vals[j][0])
    out = {"c_prime": str(cp), "c_is": "c' * sqrt(5) / 2", "s": [str(x) for x in s], "d": [str(x) for x in d],
           "sum_abs_d": float(sum(abs(x) for x in d)), "sum_d": float(sum(d)), "max_s": float(max(s)),
           "min_s_minus_log5": float(min(mp.mpf(x.numerator) / x.denominator for x in s) - LOG5),
           "min_normalised_on_0_20": vals[i][1], "at": ts[i], "min_absolute_on_0_20": vals[ia][0], "at_abs": ts[ia],
           "F0": vals[0][0]}
    json.dump(out, open(os.path.join(HERE, "certificate_rational.json"), "w"), indent=1)
    print(json.dumps(out, indent=1))
