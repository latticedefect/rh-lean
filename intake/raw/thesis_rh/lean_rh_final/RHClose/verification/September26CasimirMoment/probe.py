"""Completed-xi Casimir moments at C=-20, two precisions (2026-09-26).
Numerical diagnostics; no interval or all-order positivity certificate.
"""
import json
from pathlib import Path
import mpmath as mp


def run(dps):
    mp.mp.dps = dps

    def log_xi_derivative(s):
        return (1/s + 1/(s-1) - mp.log(mp.pi)/2 + mp.digamma(s/2)/2
                + mp.diff(mp.zeta, s)/mp.zeta(s))

    def resolvent(C):
        s = (1 + mp.sqrt(1 - 4*C))/2
        return log_xi_derivative(s)/(2*s-1)

    moments = mp.taylor(resolvent, mp.mpf(-20), 7)
    s = mp.mpf(5)
    z = mp.zeta(s)
    z1, z2, z3 = [mp.diff(mp.zeta, s, k) for k in (1, 2, 3)]
    L = log_xi_derivative(s)
    L1, L2 = mp.diff(log_xi_derivative, s), mp.diff(log_xi_derivative, s, 2)
    closed_L = mp.mpf(107)/60 - mp.euler/2 - mp.log(4*mp.pi)/2 + z1/z
    closed_L1 = 3*mp.zeta(2)/4 - mp.mpf(4369)/3600 + z2/z - (z1/z)**2
    closed_L2 = (mp.mpf(229103)/108000 - 7*mp.zeta(3)/4
                 + z3/z - 3*z1*z2/z**2 + 2*z1**3/z**3)
    first = [L/9, 2*L/9**3-L1/9**2,
             6*L/9**5-3*L1/9**4+L2/(2*9**3)]
    errors = [abs(L-closed_L), abs(L1-closed_L1), abs(L2-closed_L2)]
    errors += [abs(moments[i]-first[i]) for i in range(3)]
    assert max(errors) < mp.mpf(10)**(-dps+10)
    rows = []
    for size in range(1, 5):
        H = mp.matrix([[moments[i+j] for j in range(size)] for i in range(size)])
        eigenvalues = mp.eigsy(H, eigvals_only=True)
        rows.append({"size": size, "det": mp.nstr(mp.det(H), 55),
                     "min_eigenvalue": mp.nstr(min(eigenvalues), 55)})
    return {"precision_digits": dps, "point_s": 5, "point_C": -20,
            "moments": [mp.nstr(v, 55) for v in moments],
            "log_xi_derivatives": [mp.nstr(v, 55) for v in (L, L1, L2)],
            "formula_error": mp.nstr(max(errors), 8), "hankel_checks": rows}


if __name__ == "__main__":
    runs = [run(70), run(110)]
    stable = all(runs[0]["moments"][i] == runs[1]["moments"][i] for i in range(8))
    assert stable
    output = {"runs": runs, "displayed_moments_agree": stable,
              "scope": "Non-interval finite diagnostics, with all prime terms retained through zeta derivatives."}
    Path(__file__).with_suffix(".json").write_text(json.dumps(output, indent=2)+"\n")
    print(json.dumps({"displayed_moments_agree": stable,
                      "formula_errors": [r["formula_error"] for r in runs],
                      "hankel_checks": runs[-1]["hankel_checks"]}, indent=2))
