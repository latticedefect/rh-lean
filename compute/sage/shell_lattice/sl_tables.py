# sl_tables.py : tables.md from sl_<p>.json, num2_<p>.json, aggregate.json, survey files
import json, math
LEV = [167, 1013, 5003, 10007, 20021, 29033, 29123, 29147, 29201, 29231, 29303, 50021, 100019]
MEAS_C = {167: 3.3812, 1013: -3.5532, 5003: -10.783, 10007: -22.993, 20021: -15.62, 50021: 51.406, 100019: -108.78}
KAPPA = {8: 1.58432, 14: 1.14721, 17: 2.38863, 11: 3.5745}
DELTA_MEAS = {5003: -55.905, 10007: -33.145, 20021: -136.51, 50021: -74.068, 100019: 218.07}
SIGN_MEAS = {29033: "+", 29147: "+", 50021: "+", 29123: "-", 29201: "-", 29231: "-", 29303: "-"}
agg = {int(r["p"]): r for r in json.load(open("aggregate.json"))}
L = []
L.append("### T1. c11 from the lattice against the measured edge constant C = g(1)e^{2X} (front_law T1, c_prediction)\n")
L.append("Closed form (derived, then checked exactly): c11 = 4 sqrt(p/108) cos(pi b/27), with b^2 = -p (mod 27) and b = (p-1)/2 (mod 2) (b mod 54 is fixed up to sign).\n")
L.append("| p | p mod 27 | p mod 4 | b | c11/sqrt(p/108) exact (lattice) | = 4cos(pi b/27) | measured kappa (front_law) | c11 (lattice) | C measured (receipt) | C from the full lattice series g(1)e^{2X} | sign of C: measured / lattice |")
L.append("|---|---|---|---|---|---|---|---|---|---|---|")
for p in LEV:
    J = json.load(open("sl_%d.json" % p)); T = {(r["j"], r["m"]): r for r in J["coef_over_sqrt_p108"]}
    a = agg[p]; b = int(a["b"][0]); sq = math.sqrt(p / 108)
    c11 = T[(1, 1)]["re"]
    try: n2 = json.load(open("num2_%d.json" % p))
    except Exception: n2 = None
    Cm = MEAS_C.get(p); Cl = n2["C_lattice_full"] if n2 else None
    smeas = ("+" if Cm > 0 else "-") if Cm is not None else SIGN_MEAS.get(p, "")
    L.append("| %d | %d | %d | %d | %s | %.10f | %s | %.6f | %s | %s | %s / %s |" % (p, p % 27, p % 4, b, T[(1, 1)]["exact"], 4 * math.cos(math.pi * b / 27),
             KAPPA.get(p % 27, "-"), c11 * sq, "%.4f" % Cm if Cm is not None else "(sign only)", "%.10f" % Cl if Cl is not None else "-", smeas, "+" if c11 > 0 else "-"))
L.append("\n### T2. The (1,4)/(4,1) pair: lattice against the front_law odd-channel reading (odd.log)\n")
L.append("Closed forms: c14 = 8 sqrt(p/108) cos(2 pi b/27), c41 = -c14/2, Delta = c14 - c41 = 12 sqrt(p/108) cos(2 pi b/27). The front_law Delta was read from g_odd(2) assuming only these two shells.\n")
L.append("| p | c14 (lattice) | c41 (lattice) | Delta lattice (exact) | Delta measured (front_law, one point) | the same one-point reading applied to the lattice g | g_odd(2) measured | g_odd(2) lattice |")
L.append("|---|---|---|---|---|---|---|---|")
for p in [167, 1013, 5003, 10007, 20021, 50021, 100019]:
    n2 = json.load(open("num2_%d.json" % p))
    L.append("| %d | %.6f | %.6f | %.6f | %s | %.6f | %.6e | %.6e |" % (p, n2["c14"], n2["c41"], n2["Delta_lattice"], DELTA_MEAS.get(p, "-"),
             n2["Delta_onepoint_read_from_lattice_g"], n2["godd2_measured"], n2["godd2_lattice"]))
L.append("\n### T3. The edge predicted from the lattice (no fit) against the measured edge g = theta_S - 6 theta_eta on u in [1/3, 3] (61 points)\n")
L.append("| p | X | shells kept (j, m <= JM) | max relative difference | truncation estimate | float floor of the measured g near u = 1 (cancellation e^{X} x 1e-16) |")
L.append("|---|---|---|---|---|---|")
for p in [167, 1013, 5003, 10007, 20021, 50021, 100019]:
    n2 = json.load(open("num2_%d.json" % p))
    L.append("| %d | %.3f | %d | %.1e | %.1e | %.1e |" % (p, n2["X"], n2["JM"], n2["max_rel_lattice_vs_measured"], n2["max_trunc_est"], math.exp(n2["X"]) * 1e-16))
L.append("\n### T4. The coefficient matrix c_jm / sqrt(p/108) at p = 5003 (rows j = J-plane norm in units p/108, columns m = dual CM-plane norm); blank = 0\n")
J = json.load(open("sl_5003.json")); T = {(r["j"], r["m"]): r["re"] for r in J["coef_over_sqrt_p108"]}
js = sorted(set(j for j, m in T if j <= 28)); ms = sorted(set(m for j, m in T if m <= 28))
L.append("| j \\ m | " + " | ".join(str(m) for m in ms) + " |"); L.append("|---" * (len(ms) + 1) + "|")
for j in js: L.append("| %d | " % j + " | ".join(("%.4f" % T[(j, m)]) if (j, m) in T else "" for m in ms) + " |")
L.append("\nSupport (all 13 levels, j, m <= 40): j in %s; m in %s. Values <= 60 of the three forms of disc -108: 1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37, 43, 49, 52. 3 is never a value; no (1,3) or (3,1) entry exists at any level." %
         (agg[5003]["js"], agg[5003]["ms"]))
L.append("\n### T5. The two planes of each Hom lattice L_ab at p = 5003 (reduced forms)\n")
L.append("| (a, b) | weight zeta^(b-a) | CM plane L_ab cap K (n) | J plane (108/p) n | dual CM plane 27 G^-1 (gives m) |"); L.append("|---|---|---|---|---|")
for (ia, ib, fk, fj, fd) in agg[5003]["classes"]:
    L.append("| (%d, %d) | zeta^%d | %s | %s | %s |" % (ia, ib, (ib - ia) % 3, fk, fj, fd))
try:
    S = json.load(open("survey_check.json"))
    L.append("\n### T6. Survey (holdout): closed forms of c11, c14, c41 tested exactly at %d primes p = 2 mod 3, 167 <= p < 20000\n\nfailures: %s; residues mod 108 seen: %d; single-valued in p mod 108: %s" % (S["n"], S["failures"], S["residues"], S["single_valued"]))
except Exception as e:
    pass
open("tables.md", "w").write("\n".join(L) + "\n")
print("\n".join(L))
