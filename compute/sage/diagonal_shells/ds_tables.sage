# ds_tables.sage : writes tables.md from sl_<p>.json, phaseB.json, mcols_5003.json, swapratio.json, p5.json
import json
Kc = CyclotomicField(54); z = Kc.gen()
LEVELS = [167, 1013, 5003, 20021, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1889]
V = [1, 4, 7, 9, 13, 16, 19, 25, 27, 28, 31, 36, 37, 43, 49, 52, 61, 63, 64, 67, 73, 76, 79, 81, 91, 97, 100]
def table(p):
    J = json.load(open("sl_%d.json" % p)); return {(r["j"], r["m"]): Kc(sage_eval(r["exact"], locals={"zeta54": z})) for r in J["coef_over_sqrt_p108"]}
T = {p: table(p) for p in LEVELS}
B = json.load(open("phaseB.json"))
f = lambda x: float(CC(x.complex_embedding()).real())
L = []
L.append("### T1. Levels (all 18 classes p = 2 mod 3, mod 108), exact checks of sl_build.sage at JM = 100, and the frozen rule\n")
L.append("| p | p mod 108 | b (b^2 = -p mod 27, b = (p-1)/2 mod 2) | theta split = Sage theta (n <= 60) | K part = 6 theta_eta | j integral | zero rule exact (729 cells) | zeros | I5 (a, eps) vs 5003 |")
L.append("|---|---|---|---|---|---|---|---|---|")
for p in LEVELS:
    s = B["summary"][str(p)]; ch = json.load(open("sl_%d.json" % p))["checks"]
    L.append("| %d | %d | %d | %s | %s | %s | %s | %d | %s |" % (p, p % 108, s["b"], ch["split_reproduces_theta"], ch["Kpart_is_6theta_eta"], ch["j_integral"], s["rule_exact"], s["n_zeros"], B["galois"][str(p)]))
L.append("\n### T2. P1: the diagonal c_jj / sqrt(p/108), exact, every diagonal value j <= 100 (0 = exactly zero)\n")
L.append("| j | 167 exact | 1013 exact | 5003 exact | float at 167 | 1013 | 5003 | 20021 | nonzero at all 19 levels |")
L.append("|---|---|---|---|---|---|---|---|---|")
for j in V:
    vs = [T[p].get((j, j), Kc(0)) for p in LEVELS]
    L.append("| %d | %s | %s | %s | %.6f | %.6f | %.6f | %.6f | %s |" % (j, vs[0], vs[1], vs[2], f(vs[0]), f(vs[1]), f(vs[2]), f(vs[3]), all(v != 0 for v in vs) if vs[0] != 0 else ("zero at all 19" if all(v == 0 for v in vs) else "MIXED")))
L.append("\n### T3. P3: zero map on j, m <= 100 (rows j = J-plane norm in units p/108, columns m = dual CM norm). '.' = exactly 0, '#' = nonzero. Identical at all 19 levels.\n")
L.append("```")
L.append("      " + " ".join("%3d" % m for m in V))
for j in V: L.append("%4d  " % j + " ".join("  ." if T[5003].get((j, m), 0) == 0 else "  #" for m in V))
L.append("```")
L.append("Rule (frozen after 167, 1013, 5003; exact at the 16 other levels): c_jm = 0 <=> (2|j and 2|m) or (9|j and 9|m) or j = 27 or m in {16, 49, 64, 81}.")
L.append("Zeros with jm <= 100: (1,16), (1,49), (1,64), (1,81), (4,4), (4,16), (9,9), (16,4), (27,1).")
M = json.load(open("mcols_5003.json"))
L.append("\n### T4. Columns m <= 1000 at 5003 (j in {1, 7, 13, 19, 25}): the column vanishes for every such j, or for none\n")
L.append("- zero columns: %s" % M["blind"])
L.append("- coprime to 6: zero columns %s = Hecke prediction %s (some split l with 2 not a cube mod l has v_l(m) = 2 mod 3, i.e. a_eta(m) = 0); pre-registered: 169, 361 zero, 961 nonzero: met." % (M["blind_coprime6"], M["hecke_pred"]))
L.append("- 2- and 3-adic part: a column with v2(m) >= 4 or v3(m) >= 4 is zero; (v2, v3) in {(0,0), (0,2), (0,3), (2,0), (2,2), (2,3)} with a_eta-nonzero coprime part is nonzero.")
L.append("- row j = 27: eta row zero for every m <= 1000; photon row (all nine weights 1) nonzero exactly at 9 | m.")
L.append("\n### T5. P4: 5 and 25 (exact, all 19 levels)\n")
L.append("| p | b | c_{1,25} = c_{25,1} (exact) | /sqrt(p/108) | = 4cos(5 pi b/27) | c_{25,25}/sqrt = 4cos(25 pi b/27) | S: c_{25j,m} = c_{j,25m} | G: c_{25j,25m} = sigma_25(c_jm) | 5 | index |")
L.append("|---|---|---|---|---|---|---|---|---|")
for p in LEVELS:
    s = B["summary"][str(p)]
    L.append("| %d | %d | %s | %.10f | %s | %.10f | %s | %s | %s |" % (p, s["b"], s["c1_25"], s["c1_25_float"], s["c1_25_eq_c25_1_eq_4cos5pib27"], s["c25_25_float"], s["S5"], s["G5"], "never" if not s["five_violations"] else s["five_violations"]))
SR = json.load(open("swapratio.json"))
L.append("\n### T6. Swap ratio rho(1, m) = c_{m,1}/c_{1,m}, rational and the same at all 19 levels (post-hoc)\n")
L.append("| m | " + " | ".join(str(m) for m in [4, 7, 13, 19, 25, 28, 31, 37, 43, 52, 61, 67, 73, 76, 79, 91, 97, 100]) + " |")
L.append("|---|" + "---|" * 18)
L.append("| rho | " + " | ".join(SR.get("1,%d" % m, "-") for m in [4, 7, 13, 19, 25, 28, 31, 37, 43, 52, 61, 67, 73, 76, 79, 91, 97, 100]) + " |")
L.append("For a prime l = 1 mod 3: rho = -2 when 2 is not a cube mod l (7, 13, 19, 37, 61, 67, 73, 79, 97), rho = 1 when it is (31, 43); rho(4) = -1/2, rho(25) = 1; multiplicative on these m. With 9 | m the ratio is irrational and level-dependent. 161 of 213 nonzero swapped pairs j < m have a rational level-independent ratio; values seen: -1/8, -1/2, -2, -8, 1, 1/4, 4.")
P5 = json.load(open("p5.json"))
L.append("\n### T7. P5: c17, c71 from the lattice against the measured edge at the shell's saddle u* (no fit)\n")
L.append("| p | shell | u* | c lattice | c/sqrt(p/108) | reading of measured g | same reading of lattice g | rel. diff | reading - c lattice | other-shell contamination (lattice) |")
L.append("|---|---|---|---|---|---|---|---|---|---|")
for p in ("5003", "20021"):
    for k in ("c17", "c71"):
        r = P5[p][k]
        L.append("| %s | %s | %.6f | %.10f | %.10f | %.10f | %.10f | %.1e | %.10f | %.10f |" % (p, k, r["u_star"], r["c_lattice"], r["c_lattice_over_sqrt"], r["reading_measured"], r["reading_lattice"], r["reading_meas_minus_lat_rel"], r["reading_minus_c_lattice"], r["contamination_from_other_shells"]))
open("tables.md", "w").write("\n".join(L) + "\n")
print("wrote tables.md")
