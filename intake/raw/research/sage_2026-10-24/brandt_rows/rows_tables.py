# Markdown tables for RESULTS.md from afe_<p>.json and inverse_<p>.json.  Usage: python3 rows_tables.py p1 p2 ...
import sys, json
ps = list(map(int, sys.argv[1:]))
def g(v, f="%.3g"): return f % v
print("### 3a. Forward Fricke split, A = sqrt(p)/x, x in [6, N] (12 points); row 1 (= row 2)\n")
print("| p | s | A-indep. (max rel. over x) | exp. of \\|Ssum\\| | exp. of \\|Dsum\\| | \\|Dsum\\| at x=6 | \\|Dsum\\| at x=N | \\|Dsum\\|/Deligne(n>=N) at x=6 / at x=N | \\|Dsum\\|/Deligne(all n) at x=6 / at x=N |")
print("|---|---|---|---|---|---|---|---|---|")
for p in ps:
    try: J = json.load(open("afe_%d.json" % p))
    except FileNotFoundError: continue
    for e in J["summary"]:
        if e["row"] != 1: continue
        xs_ = sorted([q for q in J["X"] if q["row"] == 1 and q["sigma"] == e["sigma"] and q["T"] == e["T"]], key=lambda q: q["x"])
        a, b = xs_[0], xs_[-1]
        print("| %d | %.2f+%.1fi | %.1e | %+.2f | %+.2f | %s | %s | %s / %s | %s / %s |" % (p, e["sigma"], e["T"], e["A_indep"], e["expS"], e["expD"],
              g(e["Dsum_at_6"]), g(e["Dsum_at_N"]), g(a["Dsum"] / a["Dtriv_win"]), g(b["Dsum"] / b["Dtriv_win"]),
              g(a["Dsum"] / a["Dtriv_all"]), g(b["Dsum"] / b["Dtriv_all"])))
print("\n### 3a'. Same, row 0 (trivial, cusp part; self-dual, D_0 = S_0, no window vanishing)\n")
print("| p | s | A-indep. | exp. of \\|Ssum\\| | exp. of \\|Dsum\\| | \\|Dsum\\| at x=6 | \\|Dsum\\| at x=N | max \\|Dsum\\|/Deligne(all n) |")
print("|---|---|---|---|---|---|---|---|")
for p in ps:
    try: J = json.load(open("afe_%d.json" % p))
    except FileNotFoundError: continue
    for e in J["summary"]:
        if e["row"] != 0: continue
        print("| %d | %.2f+%.1fi | %.1e | %+.2f | %+.2f | %s | %s | %s |" % (p, e["sigma"], e["T"], e["A_indep"], e["expS"], e["expD"],
              g(e["Dsum_at_6"]), g(e["Dsum_at_N"]), g(e["Dsum_over_Dtriv_all_max"])))
print("\n### 3a''. A = 1 (both sums of length ~ sqrt p): t = 0\n")
print("| p | row | Re s | \\|Ssum\\| | \\|Dsum\\| | length (terms to 1e-16) |")
print("|---|---|---|---|---|---|")
for p in ps:
    try: J = json.load(open("afe_%d.json" % p))
    except FileNotFoundError: continue
    for e in J["A1"]:
        if e["t"] == 0 and e["row"] in (0, 1):
            print("| %d | %d | %.2f | %s | %s | %d |" % (p, e["row"], e["sigma"], g(e["Ssum"], "%.4g"), g(e["Dsum"], "%.4g"), max(e["lenS"], e["lenD"])))
print("\n### 3b. Smoothed inverse sums s_r(x;T) = sum mu_r(n) n^{-iT} K(x/n), x in [2, N]\n")
print("| p | row | T | exponent | R_0 | R_0.1 | R_0.2 | \\|s\\|/sum\\|mu K\\|: max over x / at x=N | rel. share from n > N |")
print("|---|---|---|---|---|---|---|---|---|")
for p in ps:
    J = json.load(open("inverse_%d.json" % p))
    for e in J["step3"]:
        if e["row"] == "2": continue
        print("| %d | %s | %g | %+.3f | %.4f | %.4f | %.4f | %.3f / %.3f | %.2f |" % (p, e["row"], e["T"], e["exponent"], e["R0"], e["R01"], e["R02"],
              e["over_trivial_max"], e["over_trivial_at_N"], e["tail_beyond_N_rel"]))
print("\n### 3c. Sum over the three rows of |s_r|^2\n")
print("| p | family | T | exponent of sum_r \\|s_r\\|^2 | ratio to (p+N) sum_r sum_n \\|mu_r K\\|^2: max / median | ratio to (p+N) sum_r sum_{n<=N} \\|mu_r\\|^2: max |")
print("|---|---|---|---|---|---|")
for p in ps:
    J = json.load(open("inverse_%d.json" % p))
    for e in J["step3_rows"]:
        print("| %d | %s | %g | %+.3f | %.2e / %.2e | %.2e |" % (p, e["family"].split(" (")[0], e["T"], e["expQ"], e["ratio_sieve_max"], e["ratio_sieve_median"], e["ratio_literal_max"]))
print("\n### 4. Sieve ratios (task normalization: a_n multiplies c_r(n) = <P_r^c, T(n) P_r^c>, denominator sum |a_n|^2)\n")
print("| p | K | vectors | R4a min / median / max | R4b min / median / max | sup_a R4b (exact) | actual/Deligne (linear 4a) min / med / max | actual/Deligne (squared 4b) min / med / max |")
print("|---|---|---|---|---|---|---|---|")
for p in ps:
    J = json.load(open("inverse_%d.json" % p))
    sups = {e["K"]: e for e in J["step4"] if "sup_spectral_over_cm" in e}
    for e in J["step4"]:
        if "cls" not in e or e["cls"] == "rnsq": continue
        K = e["K"]; supb = sups[K]["sup_spectral_raw_over_cm"] / (p + K)
        name = {"mu0": "mu_0 n^-1/2 K(x/n)", "mu1": "mu_eta n^-1/2 K(x/n)", "rand": "random unit"}[e["cls"]]
        print("| %d | %d | %s (%d) | %.1e / %.1e / %.1e | %.1e / %.1e / %.1e | %.2e | %.3f / %.3f / %.3f | %.1e / %.1e / %.1e |" % (
            (p, K, name, e["count"]) + tuple(e["R4a"]) + tuple(e["R4b"]) + (supb,) + tuple(e["act_over_Deligne_lin"]) + tuple(e["act_over_Deligne_sq"])))
