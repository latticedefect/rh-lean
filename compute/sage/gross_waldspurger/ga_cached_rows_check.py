# ga_cached_rows_check.py -- WRITTEN AT PACKAGING (2026-10-26), not the agent's. The agent's RESULTS.md says I5 "holds in the cached rows at 5003 (m = 73), 20021 (m = 67) and 50021
# (m = 91)", but none of its saved scripts or logs reads those rows (only the 5003 value S(47), D(47) is in ga_dh_5003.log, from the CM columns it rebuilt). This script reads the
# cached rows READ-ONLY and compares them with the formulas of I5:  D(N0) = 2 r_K(m),  S(N0) = 6 a_eta(N0) + 2 a_eta(m),  m = 108 N0 - p,  N0 = p//108 + 1,
# and S(n) = 6 a_eta(n), D(n) = 0 for n < N0.   (D is compared in absolute value: the cached D_f1_r1 carries the phase of the W-image labelling.)
# Usage:  sage -python compute/sage/gross_waldspurger/ga_cached_rows_check.py > OUT.json
# Input (outside this repository, not copied): $NP_ROWS or /Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz, p = 5003, 20021, 50021
# (keys G[3,3,n] = the 3 x 3 character block of the row family, G[1,1,n] = S(n) of the eta row; D_f1_r1[n] = D(n); aeta[n]; index n = 0..NMAX).
import os, sys, json
import numpy as np
D0 = os.environ.get("NP_ROWS", "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows")
def rK(m):
    return sum((0 if d % 3 == 0 else (1 if d % 3 == 1 else -1)) for d in range(1, m + 1) if m % d == 0)   # sum_{d|m} chi_{-3}(d)
out = {}
for p in (5003, 20021, 50021):
    z = np.load(os.path.join(D0, "rows_%d.npz" % p))
    N0 = p // 108 + 1; m = 108 * N0 - p
    S = z["G"][1, 1].real; D = np.abs(z["D_f1_r1"]); a = z["aeta"]
    below = bool(np.all(np.abs(S[1:N0] - 6 * a[1:N0]) < 1e-9) and np.all(D[1:N0] < 1e-9))
    r = dict(N0=N0, m=m, below_window_S_eq_6a_and_D_zero=below, S_N0=float(S[N0]), absD_N0=float(D[N0]), six_a_N0=float(6 * a[N0]),
             pred_D=2 * rK(m), pred_S_minus_6a=None)
    # a_eta(m) from the cached aeta column when m is in range
    if m < len(a): r["pred_S_minus_6a"] = float(2 * a[m]); r["S_minus_6a_N0"] = float(S[N0] - 6 * a[N0])
    r["ok_D"] = bool(abs(r["absD_N0"] - r["pred_D"]) < 1e-9)
    r["ok_S"] = bool(r["pred_S_minus_6a"] is not None and abs(r["S_minus_6a_N0"] - r["pred_S_minus_6a"]) < 1e-9)
    out[p] = r
print(json.dumps(out, indent=1))
