# fl_tables.py -- tables.md from main_<p>.json, law.json, odd.json, xi_pairs_20.json, xi_pairs_26.json
import json, math, os, sys; sys.dont_write_bytecode = True
import numpy as np
import fl_common as F
LV = (167, 1013, 5003, 10007, 20021, 50021, 100019)
o = []
def P(s=""): o.append(s)
M = {p: json.load(open("main_%d.json" % p)) for p in LV}
P("### T1. The edge theta g = theta_S - 6 theta_a against C t^-k e^{-X(t+1/t)}, X = 2 pi sqrt(p)/108 (`fl_main.py`)")
P()
P("| p | N | n0 | X | 2X = 4 pi sqrt p/108 | C = g(1) e^{2X} | k (read at t = 1) | g of one sign on [1/5, 5] | max abs log-residual on [1/3, 3] / [1/2, 2] | new level |")
P("|---|---|---|---|---|---|---|---|---|---|")
for p in LV:
    m = M[p]; t = np.array(m["g_t"]); r = np.array(m["r"])
    a = (t >= 1 / 3 - 1e-9) & (t <= 3 + 1e-9); b = (t >= 0.5 - 1e-9) & (t <= 2 + 1e-9)
    ok = np.isfinite(r)
    P("| %d | %d | %d | %.3f | %.3f | %.5g | %.4f | %s | %.3f / %.3f | %s |" % (p, m["N"], m["n0"], m["X"], m["twoX"], m["C"], m["k"], m["g_one_sign"],
      np.max(np.abs(r[a & ok])), np.max(np.abs(r[b & ok])), "yes" if p in F.NEW else ""))
P()
P("### T2. Gate P1: E(1+it) = Lambda_S - Phi three ways (relative differences to the edge-Mellin value)")
P()
P("| p | t | E (edge Mellin) | Lambda_S (QR) - Phi (PARI) | Lean 3-piece (mpmath) | abs E/Phi | 2C K_{it}(2X) |")
P("|---|---|---|---|---|---|---|")
for p in LV:
    for r in M[p]["P1"]:
        e = complex(*r["E_edge"]); q = complex(*r["E_qr"]); l = r.get("E_lean_mp")
        X = M[p]["X"]; C = M[p]["C"]; k = M[p]["k"]
        import mpmath as mp
        with mp.workdps(30): K = complex(2 * C * mp.besselk(mp.mpc(1 - k, r["t"]), 2 * X))
        P("| %d | %.1f | %.4e%+.2ei | %.1e | %s | %.2e | %.1e |" % (p, r["t"], e.real, e.imag, abs(q - e) / abs(e), ("%.1e" % (abs(complex(*l) - e) / abs(e))) if l else "-", abs(e) / r["absPhi"], abs(K - e) / abs(e)))
P()
P("### T3. P2: first-order displacement identity dt = -Re/Im E / d/dt Re/Im Phi against the measured sector-zero deviations")
P()
P("| p | sector | zeros | zeros with 1e-10 < abs dev < 1e-3 | predicted/measured min / median / max | max abs dev (t <= 40) |")
P("|---|---|---|---|---|---|")
for p in LV:
    for s in ("plus", "minus"):
        x = M[p]["sectors"][s]; r = x["ratio_exact"]
        P("| %d | %s | %d | %d | %s | %.1e |" % (p, "Lambda+" if s == "plus" else "Lambda-", x["n"], r["n"],
          ("%.4f / %.4f / %.4f" % (r["min"], r["median"], r["max"])) if r["n"] else "-", x["max_dev"]))
P()
P("### T4. Fronts (first sector zero with abs dev > delta): measured, exact-E identity, closed forms; the record's formulas")
P()
law = json.load(open("law.json")); odd = json.load(open("odd.json"))
P("| p | 2X | 4X | 8 sqrt p/108 (record) | delta | Lambda+ measured | Lambda+ Bessel 2C K_it(2X) (at zeros) | Lambda+ envelope / uniform asymptotic / abs L -> 1 | Lambda- measured | Lambda- two-shell 2 Delta sin(t log 2) K_it(4X) | Lambda- one-shell Bessel |")
P("|---|---|---|---|---|---|---|---|---|---|---|")
def f(v): return "none" if v is None else "%.2f" % v
for p in LV:
    for dl in ("1e-08", "1e-06", "0.0001", "0.001"):
        a = M[p]["sectors"]["plus"]["fronts"][dl]; b = M[p]["sectors"]["minus"]["fronts"][dl]
        lw = law.get(str(p), {}).get(dl); od = odd.get(str(p), {}).get("fronts", {}).get(dl)
        P("| %d | %.2f | %.2f | %.2f | %s | %s | %s | %s | %s | %s | %s |" % (p, M[p]["twoX"], 2 * M[p]["twoX"], 8 * math.sqrt(p) / 108, dl, f(a["measured"]), f(a["pred_bessel"]),
          ("%s / %s / %s" % (f(lw["envelope"]), f(lw["uniform"]), f(lw["typical"]))) if lw else "-", f(b["measured"]), f(od["two_shell"]) if od else "-", f(b["pred_bessel"])))
P()
P("### T5. (F2) |F - L(eta)| front (forward_zeros T3 definition) from E: first t with |E|/(6|X_s^s Gamma(s)|) > eps")
P()
FZ = {5003: {"0.5": {"1e-06": "0.01", "0.001": "2.11"}, "1": {"1e-06": "0.01", "0.001": "3.61"}},
      20021: {"0.5": {"1e-06": "3.11", "0.001": "8.81"}, "1": {"1e-06": "5.01", "0.001": "12.01"}},
      50021: {"0.5": {"1e-06": "9.71", "0.001": "16.21", "1e-09": "4.41"}, "1": {"1e-06": "12.51", "0.001": "20.41", "1e-09": "6.51"}}}
P("| p | sigma | eps | exact E | Bessel 2C K_{s-1}(2X) | forward_zeros T3 (grid 0.1) |")
P("|---|---|---|---|---|---|")
for p in LV:
    for sg in ("0.5", "1"):
        for ep in ("1e-09", "1e-06", "0.001"):
            x = M[p]["F2"]["0.5" if sg == "0.5" else "1"][ep]
            P("| %d | %s | %s | %s | %s | %s |" % (p, sg, ep, f(x["exactE"]), f(x["bessel"]), FZ.get(p, {}).get(sg, {}).get(ep, "-")))
P()
P("### T6. The W-odd channel (`fl_odd.py`, post-hoc): Delta = c14 - c41 read from g_odd(2); Lambda- prediction quality")
P()
P("| p | 4X | g_odd(2) | g_even(2) | Delta | zeros with abs dev > 1e-11 | pred/measured median (IQR) | within x2 |")
P("|---|---|---|---|---|---|---|---|")
for p in (5003, 10007, 20021, 50021, 100019):
    x = odd[str(p)]; r = x["ratio"]
    P("| %d | %.2f | %.3e | %.3e | %.4g | %d | %s | %d |" % (p, x["fourX"], x["g_odd2"], x["g_even2"], x["Delta"], r["n"],
      ("%.4f (%.4f..%.4f)" % (r["median"], r["q25"], r["q75"])) if r["n"] else "-", r["within2"]))
for T in (20, 26):
    fn = "xi_pairs_%d.json" % T
    if not os.path.exists(fn): continue
    X_ = json.load(open(fn))
    P()
    P("### T7.%d Xi_p (photon level) collision condition, t in [0.3, %d] (`fl_xi_pairs.py`)" % (T // 20 if T == 20 else 2, T))
    P()
    P("| p | 2X | C_ph (photon edge) | C (eta edge) | off-line zeros measured | A exact signed (TP/FP/FN) | AK closed form (TP/FP/FN) | B register g/2 | B4 g/4 | C register literal rate |")
    P("|---|---|---|---|---|---|---|---|---|---|")
    for p, x in X_.items():
        tot = x["totals"]; offm = sum(max(0, c["off_measured"]) for c in x["clusters"])
        P("| %s | %.2f | %.5g | %.5g | %d | %s | %s | %s | %s | %s |" % (p, x["twoX"], x["C_ph"], M[int(p)]["C"], offm,
          *["%d/%d/%d" % tuple(tot[k]) for k in ("A", "AK", "B", "B4", "C")]))
open("tables.md", "w").write("\n".join(o) + "\n")
print("\n".join(o))
