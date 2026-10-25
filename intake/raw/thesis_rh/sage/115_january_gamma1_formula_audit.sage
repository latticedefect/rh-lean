"""
115_january_gamma1_formula_audit.sage — 2026-07-02

Audit of the January formula (zdocs/07_derive_alpha.md sec 7.8.3 / 8.6):
  c = (137/96)(1 - a/7)(1 + a/84)(1 + a/5184)(1 + a/16128),  a = alpha.
Computes, dps 30:
  A. cumulative products under alpha candidates: CODATA 2018
     (1/137.035999177), 1/137.036, 1/137; compared to January's printed
     cumulative column {1.42708333, 1.42559649, 1.42571042, 1.42572201,
     1.42572266}.
  B. r = gamma1/c4 (gamma1 = 14.134725141734693790); multiplier scan:
     M = (p/q) * u for p,q in 1..24, u in {1, pi, 2pi, pi^2, sqrt2, sqrt3,
     sqrt5, sqrt7, phi, phi^2, e, ln2, euler, 4pi, pi/2}; report the 8 closest
     |c4*M - gamma1|/gamma1 and whether any <= 1e-9.
  C. the 8.6 arithmetic: 96*c4 vs 137.035999177.

Output: _out/115_january_gamma1_formula_audit.json
"""

import json, os
from mpmath import mp, mpf, pi as mpi, sqrt as msqrt, e as me, log as mlog

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
receipt = {"script": 115, "date": "2026-07-02", "checks": {}}

mp.dps = 30
GAMMA1 = mpf("14.134725141734693790457251983562")
JAN_CUM = ["1.42708333", "1.42559649", "1.42571042", "1.42572201", "1.42572266"]

def cumulative(alpha):
    c = mpf(137) / 96
    out = [c]
    for sgn, d in [(-1, 7), (1, 84), (1, 5184), (1, 16128)]:
        c = c * (1 + sgn * alpha / d)
        out.append(c)
    return out

A_res = {}
for name, ainv in [("CODATA2018", mpf("137.035999177")),
                   ("137.036", mpf("137.036")),
                   ("137", mpf(137))]:
    cum = cumulative(1 / ainv)
    A_res[name] = {"cumulative": [mp.nstr(c, 12) for c in cum],
                   "jan_printed": JAN_CUM,
                   "dev_vs_jan_final": mp.nstr(abs(cum[-1] - mpf(JAN_CUM[-1])), 4)}
    print("A %-11s c4 = %s (Jan printed %s, dev %s)"
          % (name, mp.nstr(cum[-1], 12), JAN_CUM[-1], A_res[name]["dev_vs_jan_final"]))
receipt["checks"]["A_cumulative"] = A_res

c4 = cumulative(1 / mpf("137.035999177"))[-1]
r = GAMMA1 / c4
receipt["checks"]["B_r"] = {"c4": mp.nstr(c4, 20), "gamma1_over_c4": mp.nstr(r, 20)}
print("B r = gamma1/c4 =", mp.nstr(r, 15))

phi = (1 + msqrt(5)) / 2
UNITS = {"1": mpf(1), "pi": mpi, "2pi": 2 * mpi, "pi^2": mpi ** 2,
         "sqrt2": msqrt(2), "sqrt3": msqrt(3), "sqrt5": msqrt(5),
         "sqrt7": msqrt(7), "phi": phi, "phi^2": phi ** 2, "e": me,
         "ln2": mlog(2), "euler": mp.euler, "4pi": 4 * mpi, "pi/2": mpi / 2}
cands = []
for uname, u in UNITS.items():
    for p in range(1, 25):
        for q in range(1, 25):
            M = mpf(p) / q * u
            rel = abs(c4 * M - GAMMA1) / GAMMA1
            cands.append((float(rel), "%d/%d * %s" % (p, q, uname), mp.nstr(M, 15)))
cands.sort()
best = [{"rel_dev": "%.3e" % c[0], "M_expr": c[1], "M_value": c[2]}
        for c in cands[:8]]
receipt["checks"]["B_multiplier_scan"] = {
    "best8": best,
    "any_below_1e-9": bool(cands[0][0] <= 1e-9)}
print("B best multipliers:")
for b in best:
    print("   ", b["rel_dev"], b["M_expr"], b["M_value"])
print("B any <= 1e-9:", cands[0][0] <= 1e-9)

x96 = 96 * c4
receipt["checks"]["C_sec86"] = {
    "96_times_c4": mp.nstr(x96, 15),
    "alpha_inv_CODATA": "137.035999177",
    "rel_dev": mp.nstr(abs(x96 - mpf("137.035999177")) / mpf("137.035999177"), 6)}
print("C 96*c4 =", mp.nstr(x96, 12), " vs 137.035999177 (rel dev",
      receipt["checks"]["C_sec86"]["rel_dev"], ")")

# ---------- D. the counting-formula reconstruction (2026-07-02 re-run) ----------
# N_c(T) = (T/2pi) ln(T/(2 pi e)) + c ; claim: N_c(gamma1) = 1, i.e.
# c_exact = 1 + (gamma1/2pi)(1 - ln(gamma1/2pi)).
mp.dps = 40
G1_40 = mp.im(mp.zetazero(1))
r = G1_40 / (2 * mpi)
c_exact = 1 + r * (1 - mp.log(r))
receipt["checks"]["D_counting_formula"] = {
    "gamma1_dps40": mp.nstr(G1_40, 30),
    "c_exact": mp.nstr(c_exact, 25)}
print("D gamma1 =", mp.nstr(G1_40, 20))
print("D c_exact = 1 + (g/2pi)(1 - ln(g/2pi)) =", mp.nstr(c_exact, 20))

JAN_ERR = ["+1.36e-3", "-1.26e-4", "-2.65e-6", "-6.45e-7", "-9.47e-11"]
D_cols = {}
for name, ainv in [("CODATA2018", mpf("137.035999177")),
                   ("137.036", mpf("137.036")),
                   ("137.035999206", mpf("137.035999206"))]:
    cum = cumulative(1 / ainv)
    errs = [mp.nstr(cum[i] - c_exact, 6) for i in range(5)]
    D_cols[name] = {"errors_vs_c_exact": errs, "jan_printed": JAN_ERR}
    print("D %-14s errs:" % name, errs)
receipt["checks"]["D_error_column"] = D_cols

# solve for alpha* with c4(alpha*) = c_exact
def c4_of_ainv(ainv):
    return cumulative(1 / ainv)[-1]

astar = mp.findroot(lambda a: c4_of_ainv(a) - c_exact, mpf("137.036"))
receipt["checks"]["D_alpha_star"] = {
    "alpha_inv_star": mp.nstr(astar, 20),
    "CODATA_band": "137.035999177(11)",
    "dev_from_CODATA": mp.nstr(astar - mpf("137.035999177"), 6)}
print("D alpha*^-1 solving c4 = c_exact:", mp.nstr(astar, 15),
      " (CODATA 137.035999177(11), dev", mp.nstr(astar - mpf("137.035999177"), 4), ")")

# T-space: solve N_{c4}(T) = 1 with CODATA c4
c4_cod = c4_of_ainv(mpf("137.035999177"))
Tstar = mp.findroot(lambda T: (T / (2 * mpi)) * mp.log(T / (2 * mpi * mp.e))
                    + c4_cod - 1, mpf("14.13"))
receipt["checks"]["D_T_space"] = {
    "T_star": mp.nstr(Tstar, 25),
    "T_star_minus_gamma1": mp.nstr(Tstar - G1_40, 6)}
print("D T* solving N_c(T)=1:", mp.nstr(Tstar, 18), " T*-gamma1 =",
      mp.nstr(Tstar - G1_40, 6))
mp.dps = 30

def _san(o):
    if isinstance(o, dict):
        return {str(k): _san(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [_san(v) for v in o]
    if isinstance(o, bool):
        return o
    try:
        if o in ZZ:
            return int(o)
    except Exception:
        pass
    if isinstance(o, float):
        return o
    return o if isinstance(o, (str, int)) else str(o)

path = os.path.join(OUT, "115_january_gamma1_formula_audit.json")
with open(path, "w") as f:
    json.dump(_san(receipt), f, indent=1)
print("saved:", path)
