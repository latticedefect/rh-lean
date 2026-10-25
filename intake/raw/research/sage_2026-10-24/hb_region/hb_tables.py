# hb_region: markdown tables from hb.json (and the triv control from hbgrid_<p>.npz). Usage: sage -python hb_tables.py > tables.md
import json, numpy as np
d = json.load(open("hb.json")); P = (5003, 20021, 50021)
f = lambda x: "-" if x is None else ("%.4g" % x)
print("# hb_region tables (`hb_tables.py` from `hb.json`, `hbgrid_<p>.npz`)\n")
print("## A. sigma_HB(p; T) for the Fricke pair r = |Lambda_D|/|Lambda_S| (grid: smallest grid sigma with r < 1 - 1e-9 at every grid point sigma' >= sigma, sigma' <= 3, t <= T)\n")
print("| p | front height 1e-6 (sigma=1/2) | front height 1e-3 | sigma_HB(front 1e-6) | sigma_HB(front 1e-3) | sigma_HB(10) | sigma_HB(20) | sigma_HB(40) | min_t Re(L_S'/L_S)(1+it), t<=40 | max r(1.001+it), t<=40 | max r(1.01+it) | max abs(r-1) on Re s=1 |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for p in P:
    R = d["%d_eta" % p]; s = R["sigma_HB_grid"]
    print("| %d | %s | %s | %s | %s | %s | %s | %s | %.4f | %.6f | %.4f | %.1e |" % (p, f(R["front_height_1e-6"]) if R["front_height_1e-6"] else "empty", f(R["front_height_1e-3"]),
          f(s["front1e-6"]) if s["front1e-6"] else "n/a (front empty)", f(s["front1e-3"]), f(s["10"]), f(s["20"]), f(s["40"]),
          R["line_min_ReLprime_over_L"]["40"], R["direct_d1e-3"]["40"], R["per_sigma"]["1.01"]["max_all"], R["max_abs_r_minus_1_on_line"]))
print("\n## B. Per sigma: max_t r over t <= 40 / inside the 1e-6 front / above it, and min_t r (eta row)\n")
print("| sigma | " + " | ".join("%d: max all / in front / above / min all" % p for p in P) + " |")
print("|---|" + "---|" * 3)
for a in range(71):
    k = "%.2f" % (0.5 + 0.01 * a)
    cells = []
    for p in P:
        e = d["%d_eta" % p]["per_sigma"][k]
        cells.append("%s / %s / %s / %s" % (f(e["max_all"]), f(e["max_in"]), f(e["max_above"]), f(e["min_all"])))
    print("| %s | %s |" % (k, " | ".join(cells)))
print("\n## C. Per sigma, by height cap: max_t r for t <= 10 / t <= 20 / t <= 40 (eta row)\n")
print("| sigma | " + " | ".join("%d" % p for p in P) + " |")
print("|---|---|---|---|")
for k in ("0.50", "0.55", "0.60", "0.70", "0.80", "0.90", "0.95", "0.99", "1.00", "1.01", "1.02", "1.05", "1.10", "1.20"):
    print("| %s | %s |" % (k, " | ".join("%s / %s / %s" % (f(d["%d_eta" % p]["per_sigma"][k]["max_T10"]), f(d["%d_eta" % p]["per_sigma"][k]["max_T20"]),
                                                       f(d["%d_eta" % p]["per_sigma"][k]["max_all"])) for p in P)))
print("\n## D. r on Re s > 1.2 (max over t <= 40)\n")
print("| p | " + " | ".join(d["5003_eta"]["r_at_sigma_right"].keys()) + " |")
print("|---|" + "---|" * len(d["5003_eta"]["r_at_sigma_right"]))
for p in P:
    print("| %d | %s |" % (p, " | ".join("%.3g" % v for v in d["%d_eta" % p]["r_at_sigma_right"].values())))
print("\n## E. Shifted pairs R_c(s) = |Lambda_S(2c - conj s)|/|Lambda_S(s)| on c < Re s <= min(3, 2c+1): sigma*(p;T) = smallest c (step 0.01) with R_c' < 1 for every c' >= c, against max Re rho over zeros of Lambda_S with Im <= T\n")
print("| p | row | T | sigma*(T) | max Re rho (Im <= T) | max R_c at c = 0.50 | 0.55 | 0.60 | 0.70 | 0.80 | 1.00 | 1.10 |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for p in P:
    for row in ("eta", "triv"):
        R = d["%d_%s" % (p, row)]
        for k in ("front1e-6", "front1e-3", "10", "20", "40"):
            if k not in R["sigma_star_shifted"]: continue
            sh = R["shifted_max"]
            print("| %d | %s | %s | %s | %s | %s |" % (p, row, k, f(R["sigma_star_shifted"][k]), ("%.8f" % R["max_re_zero_T"][k]) if R["max_re_zero_T"][k] is not None else "-",
                  " | ".join("%.4g" % sh[c][k] for c in ("0.50", "0.55", "0.60", "0.70", "0.80", "1.00", "1.10"))))
print("\n## F. r(sigma0 + it) inside the front, and the front model (p/108)^(1-sigma0) |Lambda_eta(2-sigma0+it)/Lambda_eta(sigma0+it)|\n")
print("| sigma0 | p | front | n pts | t max | r min | r median | r max | max abs(r/model - 1) |")
print("|---|---|---|---|---|---|---|---|---|")
for s0 in ("0.55", "0.60", "0.75"):
    for p in P:
        e = d["trend"]["%s_%d" % (s0, p)]
        for lab in ("1e-6", "1e-3"):
            if lab in e:
                x = e[lab]
                print("| %s | %d | %s | %d | %.2f | %.4g | %.4g | %.4g | %.1e |" % (s0, p, lab, x["n"], x["t_max"], x["r_min"], x["r_median"], x["r_max"], x["pred_relerr_max"]))
print("\nFixed t, r(sigma0 + it) [model]:\n")
print("| sigma0 | t | 5003 | 20021 | 50021 | log-log slope (3 pts) | slope 5003-20021 | slope 20021-50021 | 1 - sigma0 |")
print("|---|---|---|---|---|---|---|---|---|")
for s0 in ("0.55", "0.60", "0.75"):
    for t in ("0.5", "1.0", "2.0", "3.0", "5.0", "10.0", "20.0", "40.0"):
        v = [d["trend"]["%s_%d" % (s0, p)]["fixed_t"][t] for p in P]; fi = d["fits"]["%s_t%s" % (s0, t)]
        print("| %s | %s | %s | %.3f | %.3f | %.3f | %.2f |" % (s0, t, " | ".join("%.4g [%.4g]" % tuple(x) for x in v), fi["slope"], fi["slope_5003_20021"], fi["slope_20021_50021"], fi["model_slope"]))
print("\n## G. Trivial row (photon removed), D = S: r = |Lambda_D|/|Lambda_S| on sigma in [0.5, 3] x t in (0, 40]\n")
print("| p | max abs(r-1), whole grid | same, > 0.02 from every zero | on Re s = 1 | sigma < 1 | sigma > 1 | max abs Re(L'/L)(1+it) | sigma*(40) shifted | max Re rho |")
print("|---|---|---|---|---|---|---|---|---|")
for p in P:
    G = np.load("hbgrid_%d.npz" % p); SIGD = G["SIGD"]; TT = G["TT"]
    LS = G["LS_triv"][150:150 + len(SIGD)]; LD = G["LD_triv"]; r = np.abs(LD) / np.abs(LS)
    Z = json.load(open("../forward_zeros/zeros_%d.json" % p))["triv"]["zeros"]; zz = np.array([complex(z["re"], z["im"]) for z in Z])
    S2 = SIGD[:, None] + 1j * TT[None, :]
    dm = np.min(np.abs(S2[..., None] - zz[None, None, :]), axis=2)
    i1 = int(np.argmin(np.abs(SIGD - 1)))
    R = d["%d_triv" % p]
    print("| %d | %.1e | %.1e | %.1e | %.1e | %.1e | %.1e | %s | %.12f |" % (p, np.abs(r - 1).max(), np.abs(r - 1)[dm > 0.02].max(), np.abs(r[i1] - 1).max(),
          np.abs(r[:i1] - 1).max(), np.abs(r[i1 + 1:] - 1).max(), R["line_max_abs_ReLprime_over_L"], f(R["sigma_star_shifted"]["40"]), R["max_re_zero_T"]["40"]))
