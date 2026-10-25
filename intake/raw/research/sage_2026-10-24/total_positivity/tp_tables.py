# total_positivity: tables from tp_<kernel>.json.  Usage: sage -python tp_tables.py > tables.md
import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ORDER = ["polya", "eta108", "triv5003", "triv20021", "eta5003", "eta20021", "gauss", "gumbel", "box"]
R = {}
for k in ORDER:
    f = os.path.join(HERE, "tp_%s.json" % k)
    if os.path.exists(f): R[k] = json.load(open(f))
def f3(x):
    try: return "%.3g" % float(x)
    except Exception: return str(x)

print("### T0. Kernels and checks\n")
print("| kernel | note | phi > 0 on grid | int phi (= transform at 0) | reference | odd/even L1 | symmetry check | runtime (s) |")
print("|---|---|---|---|---|---|---|---|")
for k, r in R.items():
    ref = r.get("ref_Xi0") or r.get("ref_Lambda_half_pari_over_2") or ""
    sym = r.get("evenness_direct_sum_max_rel_dev_u_le_1.5") or r.get("fricke_direct_vs_Dside_max_rel_dev_u_in_-0.6_0") or ""
    print("| %s | %s | %s | %s | %s | %.3g | %s | %.0f |" % (k, r["note"], r["phi_pos_on_grid"], r["integral_phi"][:22], ref[:22], r["odd_over_even_L1"], sym, r["t_total"]))

print("\n### T1. PF_k minors det[phi(u_i - v_j)], u, v in [-3, 3] (0.01 lattice; >= 2200 configurations per order)\n")
print("Entry: min normalised minor / negatives of total (negatives confirmed at 120 digits among those rechecked). Coalescent: min over x in [-8, 8] of the normalised D_k(x) = det[(-1)^j phi^(i+j)(x)], and the x-ranges where it is negative.\n")
print("| kernel | k | min normalised minor | neg / total | confirmed / rechecked | config of min (u ; v) | coalescent min D_k | D_k < 0 on x in |")
print("|---|---|---|---|---|---|---|---|")
for k, r in R.items():
    for o in range(2, 7):
        b = r["pf_R3"][str(o)]
        c = r.get("coalescent", {}).get(str(o))
        print("| %s | %d | %s | %d / %d | %d / %d | %s ; %s | %s | %s |" % (k, o, f3(b["min_norm"]), b["n_neg"], b["n_configs"], b["n_neg_confirmed_in_recheck"], len(b["rechecked"]),
              b["min_u"], b["min_v"], f3(c["min_norm"]) if c else "n/a", c["neg_x_ranges"] if c else "n/a"))

print("\n### T2. Toeplitz sections T_N = [phi((i-j) delta - s)]: first N with det T_N < 0 (N <= Nmax; recheck at 160 digits)\n")
print("| kernel | shift s | " + " | ".join("delta=%g" % d for d in [0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.75, 1.0]) + " |")
print("|---|---|" + "---|" * 9)
for k, r in R.items():
    shifts = sorted(set(t["shift"] for t in r["toeplitz"]))
    for s in shifts:
        row = []
        for d in [0.05, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.75, 1.0]:
            t = [x for x in r["toeplitz"] if x["delta"] == d and x["shift"] == s]
            if not t: row.append("-"); continue
            t = t[0]
            if t["first_neg_N"] is None:
                row.append("none <= %d%s" % (t["Nmax"], (" (floor %s)" % t["precision_floor_at_N"]) if t.get("precision_floor_at_N") else ""))
            else:
                ok = str(t.get("first_neg_N_hi")) == str(t["first_neg_N"])
                row.append("**%d** (%s)%s" % (t["first_neg_N"], f3(t["norm_minor_at_first"]), "" if ok else " [hi: %s]" % t.get("first_neg_N_hi")))
        print("| %s | %g | %s |" % (k, s, " | ".join(row)))

print("\n### T3. First failing order (smallest k with a confirmed negative minor) and where\n")
print("| kernel | from random+structured k<=6 | from coalescent D_k | from Toeplitz (min over delta, s) | most negative minor at that k: value, u ; v |")
print("|---|---|---|---|---|")
for k, r in R.items():
    kc = next((o for o in range(2, 7) if r["pf_R3"][str(o)]["n_neg_confirmed_in_recheck"] > 0), None)
    kd = next((o for o in range(2, 7) if r.get("coalescent", {}).get(str(o), {}).get("n_neg", 0) > 0), None)
    tt = [t for t in r["toeplitz"] if t["first_neg_N"] is not None and str(t.get("first_neg_N_hi")) == str(t["first_neg_N"])]
    kt = min(tt, key=lambda t: t["first_neg_N"]) if tt else None
    mn = r["pf_R3"][str(kc)].get("most_negative") if kc else None
    print("| %s | %s | %s | %s | %s |" % (k, kc, kd, ("%d (delta=%g, s=%g)" % (kt["first_neg_N"], kt["delta"], kt["shift"])) if kt else "none",
          ("%s, %s ; %s" % (f3(mn["norm"]), mn["u"], mn["v"])) if mn else ""))

print("\n### T4. Item E: PF_k inside |u|, |v| <= U (600 configurations per (U, k): 400 random, 200 structured)\n")
print("Entry: negatives / total [confirmed / rechecked at 120 digits] (min normalised minor).\n")
print("| kernel | U | k=2 | k=3 | k=4 | k=5 | k=6 |")
print("|---|---|---|---|---|---|---|")
for k, r in R.items():
    for U in ("0.5", "1.0", "2.0", "4.0"):
        bb = r["pf_U"][U]
        print("| %s | %s | %s |" % (k, U, " | ".join("%d/%d [%d/%d] (%s)" % (bb[str(o)]["n_neg"], bb[str(o)]["n_configs"], bb[str(o)]["n_neg_confirmed_in_recheck"], len(bb[str(o)]["rechecked"]) if bb[str(o)]["n_neg"] else 0, f3(bb[str(o)]["min_norm"])) for o in range(2, 7))))

print("\n### T5. Item D: Jensen polynomials J^{d,n}(X) = sum_j C(d,j) gamma(n+j) X^j, d = 1..6, n = 0..20 (exact Sturm count)\n")
print("| kernel | part | gamma(0..3) | (d,n) pairs | non-hyperbolic pairs | ASWE Toeplitz minors of a_n = gamma(n)/n!: negatives per order k=2..6 |")
print("|---|---|---|---|---|---|")
for k, r in R.items():
    for part in ("A", "B"):
        if "jensen_" + part not in r: continue
        J = r["jensen_" + part]; nh = r["jensen_%s_nonhyp" % part]
        g = r["gamma" + part][:4]
        asw = r.get("aswe_" + part, {})
        print("| %s | %s | %s | %d | %s | %s |" % (k, "even (A)" if part == "A" else "odd (B/z)", ", ".join(f3(x) for x in g), len(J),
              (", ".join(nh[:12]) + (" ... (%d)" % len(nh) if len(nh) > 12 else "")) if nh else "none",
              " / ".join("%d of %d" % (asw[str(o)]["n_neg"], asw[str(o)]["n_nonzero"]) for o in range(2, 7)) if asw else ""))
