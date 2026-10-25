"""
305_frobenius_exponent_vs_point_count.sage  (2026-09-04)

The arithmetic-Frobenius obstruction to a Stepanov argument over Z, as numbers: the least exponent E with n^E = n
mod every prime q <= x is E = 1 + lcm(q-1 : q <= x); compare log lcm with the point count theta(x) = sum log q.
In F_{q^n} the Frobenius exponent and the point count coincide.  Numbers only.
Receipt: _out/305_frobenius_exponent_vs_point_count.{json,stdout.txt}
"""
import json, os
from sage.all import prime_range, lcm, log
rows = []
for x in [10, 30, 100, 300, 1000, 3000]:
    P = prime_range(2, x+1); L = lcm([q-1 for q in P]); theta = float(sum(float(log(q)) for q in P)); lL = float(log(L))
    rows.append({"x": int(x), "n_primes": int(len(P)), "theta_x": theta, "log_lcm_q_minus_1": lL, "log_lcm_over_x": lL/float(x), "log10_ratio_exponent_over_count": (lL - float(log(x)))/float(log(10))})
    print("x=%5d  #primes=%4d  theta(x)=%9.2f  log lcm(q-1)=%9.2f  (= %.3f x)  log10(E/x) = %.1f" % (x, len(P), theta, lL, lL/float(x), (lL - float(log(x)))/float(log(10))))
o = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
json.dump({"script": "305_frobenius_exponent_vs_point_count", "date": "2026-09-04", "rows": rows}, open(os.path.join(o, "305_frobenius_exponent_vs_point_count.json"), "w"), indent=1)
