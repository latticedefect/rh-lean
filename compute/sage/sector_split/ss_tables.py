# ss_tables.py -- markdown tables for RESULTS.md from the json outputs.  Usage: sage -python ss_tables.py > tables.md
import json, os, math, numpy as np
L = lambda f: json.load(open(f)) if os.path.exists(f) else None
LV = [167, 1013, 5003, 20021, 50021]
print("### T1. Identity verification\n")
print("| p | H | N | n0 (first D != 0) | W^2=1, [W,T_q]=0, W s.a. | photon weight | mass W=+1 / W=-1 | dims W=+1 / W=-1 | W = a_p = -w_p on every factor | S+ = S- = 3a_eta, n < n0 | trivial row weight W=+1 / W=-1 | method |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for p in (167, 1013):
    E = L("ss_exact_%d.json" % p); c = E["checks"]
    print("| %d | %d | %d | %s | %s | %s | %s | %s | %s | %s | %s | exact (Q, Q(omega)) |" % (p, E["H"], E["window"], c["theta: first n with D != 0 (n0)"],
        c["W^2 = 1"] and [v for k, v in c.items() if k.startswith("W T_q")][0] and c["W U symmetric (W self-adjoint)"], c["<1, x> (photon weight, exact)"],
        " / ".join(c["sum of weights, W=+1 cusp / W=-1 cusp"]), " / ".join(map(str, c["dims W=+1 cusp / W=-1 cusp"])),
        c["W eigenvalue == a_p (Hecke T_p) on every factor"] and c["W eigenvalue == -AL eigenvalue on every factor"],
        c["theta: S+ = S- = 3 a_eta for all n < n0"], " / ".join(c["trivial row cusp weights W=+1 / W=-1"])))
E = L("eigen_5003.json")
if E:
    print("| 5003 | %d | 46 | 47 | W from left-order pairing, W T_q = T_q W (cache) | %.1e | %.15f / %.15f | %d / %d | (Sage MS at 5003 not run) | True (rows) | %.6f / %.1e | float64 eigenbasis, q <= 43; sector rows vs (S+-D)/2 on %d smooth n: %.1e |" % (
        E["H"], E["eis_weight"], E["sum_w_plus"], E["sum_w_minus"], E["dim_plus"], E["dim_minus"], E["triv_w_plus"], E["triv_w_minus"], E["n_checked"], E["max_rel_dev_sectors"]))
print("\nFE sign of each sector by A-independence of the split Mellin integral (mpmath, dps 30 + height, A = 1 vs 1.3, max over 3 points):\n")
print("| p | object | assumed eps = +1 | assumed eps = -1 | measured eps |")
print("|---|---|---|---|---|")
for p in LV:
    Z = L("zeros_%d.json" % p)
    if not Z: continue
    for o in ("plus", "minus", "cplus", "cminus", "triv"):
        if o in Z and "fe" in Z[o]:
            fe = Z[o]["fe"]; e = "+1" if fe["1"] < fe["-1"] else "-1"
            print("| %d | %s | %.1e | %.1e | %s |" % (p, {"plus": "Lambda+ (W=+1)", "minus": "Lambda- (W=-1)", "cplus": "control W=+1", "cminus": "control W=-1", "triv": "trivial row"}[o], fe["1"], fe["-1"], e))
print("\n### T2. Zeros in 0 < Re s < 2, 0 < Im s <= 40 (grid AP step 0.02 + Newton; boundary winding step 0.004)\n")
print("| p | N | object | zeros (winding) | on Re s = 1 | off the line | Re range | smooth count theta(40)/pi+1 (conductor p) | Lambda(1) | sector front: first zero off the L(eta)-phase prediction (spline-refined, front.json) by > 1e-6 / 1e-3 / 1e-2 | median dist. to gamma_eta / mean spacing |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for p in LV:
    Z = L("zeros_%d.json" % p)
    if not Z: continue
    for o in ("row", "plus", "minus", "triv", "crow", "cplus", "cminus"):
        if o not in Z or "n_rect" not in Z[o]: continue
        r = Z[o]
        FJ = L("front.json") or {}
        fj = FJ.get(str(p), {}).get(o)
        fr = {"1e-6": fj["front"]["1e-06"], "1e-3": fj["front"]["0.001"], "1e-2": fj["front"]["0.01"]} if fj else None
        dg = r.get("dist_to_gamma_eta")
        lz = r.get("line_zeros")
        print("| %d | %d | %s | %d (%.3f) | %d | %d | %s | %.1f | %s | %s | %s |" % (p, Z["N"], o, r["n_rect"], r["winding_rect"], r["n_online"], r["n_offline"],
            "[%.4f, %.4f]" % tuple(r["re_range"]) if r["re_range"] else "-", Z["smooth_count_40"], r.get("central_value", "-") if o != "row" else "-",
            ("%s / %s / %s" % tuple(("%.2f" % fr[k]) if fr[k] is not None else "none" for k in ("1e-6", "1e-3", "1e-2"))) if fr else "-",
            ("%.3f / %.3f" % (dg["median"], 40.0 / len(lz))) if dg else "-"))
print("\n### T3. Interlacing of the sector zeros on Re s = 1 (A = Lambda+(1+it), B = Lambda-(1+it)/i = Re, Im of Lambda_S(1+it)), t in (0, 40]\n")
print("| p | N | zeros A / B | failures | first failure | min gap / mean spacing (at t) | min_t d/dt arg Lambda_S(1+it) | Lambda_S zeros with Re >= 1 (t) | collided pairs of Xi_p (PHOTON_RESULTS) | local check at the pair |")
print("|---|---|---|---|---|---|---|---|---|---|")
CP = {5003: [(11.25, 11.33)], 20021: [(15.70, 15.86)]}
for p in LV:
    Z = L("zeros_%d.json" % p)
    if not Z or "interlace_eta" not in Z: continue
    I = Z["interlace_eta"]; R = Z["row"]
    loc = []
    for (a, b) in CP.get(p, []):
        A = Z["plus"]["line_zeros"]; B = Z["minus"]["line_zeros"]
        ev = sorted([(t, "A") for t in A if a - 1.5 <= t <= b + 1.5] + [(t, "B") for t in B if a - 1.5 <= t <= b + 1.5])
        alt = all(ev[i][1] != ev[i + 1][1] for i in range(len(ev) - 1))
        g = min(ev[i + 1][0] - ev[i][0] for i in range(len(ev) - 1))
        loc.append("%s on [%.2f, %.2f]: %d zeros, alternate %s, min gap %.3f" % ("%.2f/%.2f" % (a, b), a - 1.5, b + 1.5, len(ev), alt, g))
    print("| %d | %d | %d / %d | %d | %s | %.3f (%.2f) | %.3f (t = %.3f) | %d %s | %s | %s |" % (p, Z["N"], I["nA"], I["nB"], I["n_fail"], I["first_fail"], I["min_gap_rel"], I["min_gap_at"],
        R["phase_deriv_min"], R["phase_deriv_min_at"], R["n_re_ge_1"], ["%.3f+%.2fi" % tuple(z) for z in R["zeros_re_ge_1"]] if R["n_re_ge_1"] else "",
        "; ".join("%.2f / %.2f" % ab for ab in CP.get(p, [])) or "-", "; ".join(loc) or "-"))
print("\n### T4. Squeezed (complex-time) c = 0 signal of the Moebius-inverted rows (tighten.sage statistic)\n")
print("| p | N | x range | object | exponent T = 0 | median exponent T >= 3 (IQR) | max R(1/2) | max R(0.4) | max R(0.3) | median |s - s_L|/|s_L| |")
print("|---|---|---|---|---|---|---|---|---|---|")
for p in LV:
    G = L("signal_%d.json" % p)
    if not G: continue
    for part in ("window", "beyond"):
        if part not in G: continue
        Wd = G[part]
        xr = "[2, N]" if part == "window" else "[%g, %g]" % tuple(Wd["x_range"])
        for o in ("L", "row", "plus", "minus", "crow", "cplus", "cminus"):
            if o not in Wd: continue
            s = Wd[o]
            print("| %d | %d | %s | %s | %+.3f | %+.3f (%+.3f..%+.3f) | %.3f | %.3f | %.3f | %.2e |" % (p, G["N"], xr, o, s["exp_T0"], s["median_exp_T_ge_3"], s["q25"], s["q75"], s["maxR_half"], s["maxR_04"], s["maxR_03"], s["median_rel_dev_from_L"]))
print("\n### T5. Random photon-free controls (ss_control.sage, ss_ctrl_zeros.py)\n")
print("| p | seed | kind | D(1)/S(1) | first n with D != 0 | Lambda_S zeros in box | Re quartiles (min, 25, 50, 75, max) | Re >= 1 | sector zeros +/- (all, on line) | interlacing failures (first) | min d/dt arg |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for p in (167, 1013, 5003):
    C = L("ctrlz_%d.json" % p)
    if C:
        Zc = np.load("ctrl_%d.npz" % p)
        for k, r in C.items():
            s, kind = k.split("_")
            D = Zc["%s_%s_D" % (s, kind)]; n0 = int(np.nonzero(np.abs(D) > 1e-12)[0][0])
            print("| %d | %s | %s | %+.3f | %d | %d | %s | %d | %s, %s | %d (%s) | %.3g |" % (p, s[1:], kind, r["D1_over_S1"], n0, r["n_box"], " ".join("%.3f" % q for q in r["re_quart"]), len(r["re_ge_1"]),
                tuple(r["plus_box_online"]), tuple(r["minus_box_online"]), r["n_fail"], "%.2f" % r["fails"][0] if r["fails"] else "-", r["pd_min"]))
    Z = L("zeros_%d.json" % p)
    if Z and "crow" in Z and "n_rect" in Z["crow"]:
        R = Z["crow"]; I = Z.get("interlace_control", {})
        print("| %d | 4-class (ss_exact) | raw | - | - | %d | [%.3f, %.3f] | %d | (%d, %d), (%d, %d) | %s (%s) | %.3g |" % (p, R["n_rect"], R["re_range"][0], R["re_range"][1], R["n_re_ge_1"],
            Z["cplus"]["n_rect"], Z["cplus"]["n_online"], Z["cminus"]["n_rect"], Z["cminus"]["n_online"], I.get("n_fail"), I.get("first_fail"), R["phase_deriv_min"]))
