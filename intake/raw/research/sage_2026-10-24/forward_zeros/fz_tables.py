# Markdown tables for RESULTS.md from theta.json, zeros_<p>.json, front.json, polya.json, leeyang.json.
# Usage: sage -python fz_tables.py > tables.md
import json, math
from scipy.special import loggamma
L = (5003, 20021, 50021)
th = json.load(open("theta.json")); fr = json.load(open("front.json")); po = json.load(open("polya.json")); ly = json.load(open("leeyang.json"))
Z = {p: json.load(open("zeros_%d.json" % p)) for p in L}
gam = [g for g in fr["gamma_eta"] if g <= 40]

def smooth_count(T, q, center):
    # (1/pi)[Im log Gamma(center + iT) + T log(sqrt q/2pi)] + 1 (Riemann-von Mangoldt main terms, degree 2)
    return (loggamma(complex(center, T)).imag + T * math.log(math.sqrt(q) / (2 * math.pi))) / math.pi + 1

print("### T1. theta_S^c on (0, oo) (`fz_theta.py`, `theta.log`)\n")
print("| p | row | sign on (0, T_END] | sign changes | log-concave in t on (0,40] | log-concave in u = log t (all t) | max (log phi)''(u) | large-t rate (at 40 / asymptote 2pi/sqrt p) | small-t rate t^2 (log th)' at 1e-4 / asymptote 2pi n0/sqrt p |")
print("|---|---|---|---|---|---|---|---|---|")
for p in L:
    for row in ("eta", "triv"):
        r = th["%d_%s" % (p, row)]
        lt = "yes (max %.2g)" % r["max_l2_window"] if not r["logconc_t_violations_window"] else "no: fails on t in [%.3g, %.3g] (max %.3g)" % (
            r["logconc_t_violations_window"][0][0], r["logconc_t_violations_window"][-1][1], r["max_l2_window"])
        lu = "yes" if not r["logconc_u_violations_all"] else "no"
        print("| %d | %s | + (T_END = %.0f) | %s | %s | %s | %.4g (t = %.3g) | %.5g / %.5g | %.5g / %.5g (n0 = %d, D(n0) = %g) |" % (
            p, row, r["t_end"], "none" if not r["sign_changes_all"] else r["sign_changes_all"], lt, lu, r["max_lu2_all"], r["t_at_max_lu2"],
            r["rate_large_t_at40"], r["rate_large_t_asym"], r["rate_small_t_at_1em4"], r["rate_small_t_asym"], r["n_first_D"], r["D_first"]))

print("\n### T2. Zeros of Lambda_p in 0 < Re s < 2, 0 < Im s <= 40 (`fz_zeros.sage`, `fz_front.sage`)\n")
print("| p | row | zeros (grid + Newton) | boundary winding | smooth count, conductor p / conductor 108 | on Re s = 1 | near 1/2 + i gamma_eta (<0.05) | elsewhere | in front (1e-6) | Re rho: min / max | zeros in [-1,0] or [2,3] |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for p in L:
    for row in ("eta", "triv"):
        c = fr["%d_%s" % (p, row)]["counts"]; zs = fr["%d_%s" % (p, row)]["zeros"]
        zall = Z[p][row]["zeros"]
        outside = sum(1 for z in zall if (z["re"] < 0 or z["re"] > 2) and z["im"] <= 40)
        print("| %d | %s | %d | %.4f | %.1f / %.1f | %d | %s | %s | %d | %.6f / %.6f | %d |" % (
            p, row, c["total"], Z[p][row]["winding_rect"][0], smooth_count(40, p, 1.0), smooth_count(40, 108, 0.5),
            c["on_line"], c["near_L"] if row == "eta" else "n/a", c["elsewhere"] if row == "eta" else "n/a", c["in_front"],
            min(z["re"] for z in zs), max(z["re"] for z in zs), outside))

print("\n### T3. The front |F_p - L(eta)| < eps, eta row (`fz_front.sage`); t_f(sigma) = first height where it fails\n")
print("| p | |F-L| at 0.557+0.011i | eps | t_f at sigma = 0 / 0.5 / 1 / 1.5 / 2 | min t_f on [0,2] | area fraction of [0,2]x(0,40.3] |")
print("|---|---|---|---|---|---|")
for p in L:
    r = fr["%d_eta" % p]
    for eps in sorted(r["front"], key=lambda k: -float(k)):
        f = r["front"][eps]
        print("| %d | %.2e | %.0e | %s | %.2f | %.3f |" % (p, r["E_at_055"], float(eps), " / ".join("%.2f" % f[k][0] for k in ("at_0", "at_half", "at_one", "at_15", "at_2")),
              f["min_0_2"], f["area_frac_0_2"]))

print("\n### T4. eta row: the zero of Lambda_p nearest to each zero 1/2 + i gamma of L(eta), gamma <= 40 (`front.json`)\n")
print("Entries: Re rho - 1/2, Im rho - gamma (nearest zero of Lambda_p to 1/2 + i gamma; no one-to-one constraint).\n")
print("| j | gamma | p = 5003 | p = 20021 | p = 50021 |")
print("|---|---|---|---|---|")
for j, g in enumerate(gam):
    cells = []
    for p in L:
        zs = fr["%d_eta" % p]["zeros"]
        z = min(zs, key=lambda z: abs(complex(z["re"] - 0.5, z["im"] - g)))
        cells.append("%+.2e, %+.2e" % (z["re"] - 0.5, z["im"] - g))
    print("| %d | %.6f | %s |" % (j + 1, g, " | ".join(cells)))
print("\nMax |Re rho - 1/2| over the eta-row zeros, by height band:\n")
print("| p | t in (0,10] | (10,20] | (20,30] | (30,40] |")
print("|---|---|---|---|---|")
for p in L:
    zs = fr["%d_eta" % p]["zeros"]
    row = []
    for a, b in ((0, 10), (10, 20), (20, 30), (30, 40)):
        v = [abs(z["re"] - 0.5) for z in zs if a < z["im"] <= b]
        row.append("%.2e (%d zeros)" % (max(v), len(v)) if v else "-")
    print("| %d | %s |" % (p, " | ".join(row)))

print("\n### T5. Polya on the line Re s = 1 (`fz_polya.sage`, `polya.log`)\n")
print("| p | row | ||phi_o||/||phi_e|| | phi > 0 | log phi concave (u) | log phi_e concave (u) | Turan k<=300 (min log-margin) | Laguerre on f = Re Lambda(1+it) | real zeros of A / B on (0,40] | A, B interlace | zeros of A off the line | max |Lambda_D/Lambda_S| on Re s>1 |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for p in L:
    for row in ("triv", "eta"):
        r = po["%d_%s" % (p, row)]
        print("| %d | %s | %.2e | yes | %s (max %.3g) | %s | holds (%.3g at k=%d) | %s (min rel %.3f) | %d / %s | %s | %d | %s |" % (
            p, row, r["odd_over_even_L1"], "yes" if r["max_logconc_phi"] < 0 else "no", r["max_logconc_phi"],
            "yes" if r["max_logconc_phi_e"] < 0 else "no, fails on |u| < %.3f (max %.3g)" % (r["logconc_phi_e_violation_u_range"][1], r["max_logconc_phi_e"]),
            r["turan_log_margin_min"], r["turan_k_at_min"], "holds" if r["laguerre_n_fail"] == 0 else "fails %d" % r["laguerre_n_fail"],
            r["laguerre_min_rel"], r["A_real_zeros"], r["B_real_zeros"] if row == "eta" else "(B = 0)", r["AB_interlace"] if row == "eta" else "n/a",
            r["A_zeros_grid_off_line"], "%.4f" % r["ratio_D_over_S_max_right"] if row == "eta" else "n/a"))

print("\n### T6. Lee-Yang partition Z_M(z) = sum_{n<=M} c_n z^n = g(z^2) + z h(z^2) (`fz_leeyang.sage`, `leeyang.log`)\n")
print("| p | row | M | deg | zeros with ||z|-1| < 1e-8 / 1e-3 / 1e-2 | inside / outside | |z| range | g = 0? | |h/g| on |w|=1: min / max | frac. circle |h|<|g| |")
print("|---|---|---|---|---|---|---|---|---|---|")
for p in L:
    for row in ("eta", "triv"):
        r = ly["%d_%s" % (p, row)]
        for M, c in sorted(r["cutoffs"].items(), key=lambda kv: int(kv[0])):
            rat = "inf (g = 0)" if c["g_zero"] else "%.3g / %.3g" % (c["ratio_h_over_g_min"], c["ratio_h_over_g_max"])
            print("| %d | %s | %s | %d | %d / %d / %d | %d / %d | [%.4f, %.4f] | %s | %s | %.3f |" % (
                p, row, M, c["deg"], c["on_1e8"], c["on_1e3"], c["on_1e2"], c["inside"], c["outside"], c["mod_min"], c["mod_max"],
                "yes" if c["g_zero"] else "no", rat, c["frac_circle_h_lt_g"]))
print("\nTruncated Dirichlet polynomial P(s) = sum_{n <= sqrt p} c_n n^-s:\n")
print("| p | row | M | zeros in [-3,3]x(0,40] | in 0<Re s<2 | Re range | dist. of Sp zeros to nearest P zero: min / median / max |")
print("|---|---|---|---|---|---|---|")
for p in L:
    for row in ("eta", "triv"):
        r = ly["%d_%s" % (p, row)]["dirichlet"]; dd = r["Sp_zero_to_nearest_P_zero"]
        print("| %d | %s | %d | %d | %d | [%.3f, %.3f] | %.3f / %.3f / %.3f |" % (p, row, r["M"], r["zeros_total_box"], r["zeros_in_strip"],
              r["re_range"][0], r["re_range"][1], dd["min"], dd["median"], dd["max"]))
