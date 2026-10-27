# compute/sage/positive_chase.py -- driver for the positive-chase experiment (run 2026-10-27; Tom: "chas ethe positive results;; I think you're missing the headline here from the data and being too narrow";
# LIVE_PROOF 0.4 items 10, 12, 13 and the new item 14; hints register H84, H85, H87, H88 and the new H89).
# NOT a .sage script: plain Python 3 that uses Sage for the Brandt module (the theta series of the three CM cells, as the cached rows were built) and numpy for the rest, so it is run with `sage -python`
# (Sage 10.9: Python 3.14.3, numpy 2.4.4), from the repository root:
#     [PC_OUT=<folder>] [PC_WORK=<scratch folder for the rebuilt rows; default a fresh temp folder; the .npz files stay there, never in git>] sage -python compute/sage/positive_chase.py
# This file is the CHEAP EXACT PART of the experiment and nothing else (a few minutes; the Brandt module at 50021 is most of it):
#   (A) the row gates, by rebuilding the eta row S and the Fricke-dual row D from the CM(-108) Hom-lattice thetas (compute/sage/positive_chase/pB_rows.sage, unchanged, run in a copy in the work folder):
#       at one class level (p = 1571, class 59, the level added because 167 has no window) and at 5003: the fixed cell of W among the three CM cells is the unique one whose D obeys the ideal-count law D(n) = 2 r_K(108 n - p) for N0 <= n, 108 n < 2p
#       (0 mismatches) and the theta functional equation theta_S(1/u) = u^2 theta_D(u) (relative defect at the rounding level of a float sum, <= 2e-15), the other two cells fail by O(1) on the functional equation (>= 0.5; at 1571 and 5003) and have I5 mismatches;
#       S(n) = 6 a_eta(n) below N0 (the gate inside the script);
#   (A') the rebuilt rows at 5003 (to 410000), 20021 (to 150000) and 50021 (to 600000) equal the cached rows of new-physics (read in place, never copied) bit for bit on their common range n >= 1, with the cached fixed cell; the I5 law holds at all three, the wrong cells' functional-equation
#       defect is REPORTED (it is not O(1) at 20021 and 50021: 2.6e-2 and 2.7e-4; the I5 law is what decides there);
#   (B) the left-truncated form Q^(X) = arch_p - comb_S - log N1 * A0 - I_X[-(log(1 + R_D))'] (= the sum over the zeros of Lambda_S with Re s > 2 - X, every height, from the prime side with the full Fricke-dual row; pcore.py, an FFT contour engine) against Q_eta
#       at p = 5003 on the own spans a = (log N)/2 and (log N)/4 (cosine 16 and thesis 6), X = 2.5: positive definite (no resolved negative or zero eigenvalue; the tolerance is the larger of 10 x the shift when the row is cut at half its length, 10 x the float floor and 1e-13 x max|lambda|),
#       lambda_min(Q^(2.5)) / lambda_min(Q_eta) in [0.815, 1.200] (the band over the 68 cases of the run), the half-row change <= 5e-7 relative, and the registered number lambda_min(Q^(2.5)) = 3.164e-4 (cosine, a = (log 46)/2) to 1e-3 relative;
#       the contrast X = 4 on that span has exactly one resolved negative square, -55.13 to 1e-3 relative (the shallow band zero at -1.72211 + 39.0746i found post hoc); and at 1571, own (log N)/2, cosine: Q^(2.5) positive definite with the ratio in the band while Q^(3) has one resolved negative square near -0.150.
#   A rule for these items only (never set by hand) ends the file. The pass lines are the run's own numbers (a reproduction, not a prediction). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by this file;
#   the receipt's VERDICT (partial) is not decided by this file. The agent's scripts (compute/sage/positive_chase/, README.md there) are imported unchanged (pcore.py; l5core.py from compute/sage/link5/).
# STATUS: the experiment was run by an agent in a scratch folder, script by script (2026-10-27, proposal 11:28, scratch files 11:28 to 12:28 EDT, nice 10, machine load 7 - 16). This driver was assembled when the run was PACKAGED and executed then
# (its log and rule json are in data/rerun_driver/ of the receipt); it is the only code of this experiment that was written after the results.
#
# ---- PROPOSAL (written before any computation, 2026-10-27 11:28 EDT; the full text is receipts/2026-10-27_positive_chase/proposal.md, the agent's, copied as it was) ----
QUESTION   = ("Tom, 2026-10-27: 'chas ethe positive results;; I think you're missing the headline here from the data and being too narrow'. The orchestrator's headline, written before the run: every obstruction found 2026-10-26/27 is one explicit object, the edge theta of the eta row, and with it removed positivity holds everywhere tested. "
              "Does it, under stress? (A) Brandt-free: is Q_corr = Q_level + comb_I5 (the level's window form with the ideal-count dual remainder removed) positive definite and equal to the limit-compatible Q_lim40 at 5003, 20021, 50021; "
              "(B) uniformity: Q_corr and the truncated form Q^(X) = arch_p - comb_S - log N1 A0 - I_X[G_D] (prime side, every height, no zero list) on 17 further class levels covering all 18 classes of p mod 108; "
              "(C) beyond height 40: Q^(X) for X = 2.5 ... 8; (D) larger spans; (E) controls (Davenport-Heilbronn, sensitivity to displaced zeros); (F) the far_left_zeros 50021 weight 4.5e113.")
HYPOTHESIS = ("Registered, two readings (proposal.md): the brief's, Q_corr = Q_lim40 to small relative error on every span at 5003, 20021, 50021 and Q_corr positive definite, at every level and class, lambda_min(Q_corr) -> lambda_min(Q_eta); Q^(X) has the same inertia as Q_lim40 (PD); the corrected form stays PD and the failing support grows with p. "
              "Mine, from the prior receipts only: (A) fails at a = L/2 at 5003 because I5 places each far-left zero only to delta ~ 1e-3 and the Weil form multiplies delta by the zero's weight (residual ~ 2a x weight x delta ~ 1e11, marginal at L/4, holding only at L/8); "
              "(B) no strong p-trend; (C) kappa(Q^(5)) = 1 at cosine L/2, X <= 3 PD; (D) Q^(X) fails at large a through the level's own strip zeros (|beta - 1/2| <= 0.216 at 5003); "
              "(E1) kappa(Q_DH) = 0, so the DH control cannot separate; (E2) the uniform displacement threshold y* <= 0.2 on the L/2 spans and > 0.5 at L/8; (F) 10^113.65 stands.")
REFUTES    = ("Brief's (A): refuted if Res = Q_corr - Q_lim40 carries a negative square of Q_corr, or ||Res|| is comparable to ||Q_lim40||; the headline is wrong in its Brandt-free form if Q_corr is indefinite where Q_lim40 is PD. (B): refuted by any negative square of Q_corr beyond its error bar; wrong if one class has a negative square of Q_corr or Q^(3) that Q_eta does not have. "
              "(C): refuted if Q^(X) has a negative square at some X <= 3 where Q_lim40 is PD; wrong if no X > 2 makes Q^(X) PD on all spans. (E2): the headline is uninformative on a span where y* exceeds the level's displacements. (F): refuted if the two precisions or resolutions disagree by > 0.01 in log10 or differ from 113.65. "
              "This driver (cheap part): any item of its rule failing.")
NODES      = ["RH_CMStrip_StripLevel_level_explicit_formula", "RH_CMStrip_StripLevel_Qlevel_eq_zero_sum", "RH_CMStrip_StripLevel_R_tendsto_zero", "RH_CMStrip_norm_F_sub_L_le", "RH_CMStrip_F_sub_L_eq", "RH_BrandtProbe_exists_stripLevel_principal", "RH_CMStrip_completed_swap"]
# ---- PARAMETERS AND PRECISION (this part) ----
# Rows: exact integers (theta series of the three CM cells), stored as float64 (exact below 2^53). p = 1571 (N = 14, N0 = 15, H = 132, rows to 200000), 5003 (N = 46, N0 = 47, H = 418, rows to 410000), 20021 (N0 = 186, to 150000), 50021 (N0 = 464, to 600000).
# Spans: l5core.Span (window grid 2^13 points), supports a = (log N)/2 and (log N)/4, cosine M = 16 and thesis M = 6. Q^(X): pcore.I_X, FFT contour at Re w = X, step DT = 0.01 (reported step ~0.0064), float64; the agent checked floats against mpmath (T-M, <= 7.2e-14).
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, math, datetime, platform, subprocess, tempfile, shutil, hashlib
sys.dont_write_bytecode = True
sys.stdout.reconfigure(line_buffering=True)
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "positive_chase")            # the agent's scripts, unchanged (pcore.py is imported)
L5 = os.path.join(HERE, "link5")                      # l5core.py, unchanged
sys.path.insert(0, L5)
sys.path.insert(0, SCR)
import numpy as np
NAME = "positive_chase"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("PC_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "positive_chase_rule.json")):
    raise SystemExit("positive_chase_rule.json already exists in %s: a rerun is a new dated folder (set PC_OUT); stop, do not overwrite" % OUT)
WORK = os.path.abspath(os.environ.get("PC_WORK") or tempfile.mkdtemp(prefix="positive_chase_work_"))
os.makedirs(WORK, exist_ok=True)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "positive_chase_driver.log"), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a, flush=True)
from sage.all import version
import pcore
from pcore import LevelForms, series_from_row, eig_span
from l5core import BR, FIXCELL
okr = {}; info = {}
log("work folder (rebuilt rows live here, not in git):", WORK)

def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()

def build_rows(p, nmax):
    """run compute/sage/positive_chase/pB_rows.sage (a byte-identical copy of it, in its own work subfolder so Sage's preparser output stays out of the repository)."""
    d = os.path.join(WORK, "rows_%d_%d" % (p, nmax)); os.makedirs(d, exist_ok=True)
    src = os.path.join(SCR, "pB_rows.sage"); dst = os.path.join(d, "pB_rows.sage"); shutil.copyfile(src, dst)
    assert sha256(src) == sha256(dst)
    t = time.time()
    r = subprocess.run(["nice", "-n", "10", "sage", "pB_rows.sage", str(p), str(nmax)], cwd=d, capture_output=True, text=True)
    if r.returncode != 0: raise SystemExit("pB_rows.sage failed at p = %d:\n%s\n%s" % (p, r.stdout[-2000:], r.stderr[-2000:]))
    J = json.load(open(os.path.join(d, "rows_%d.json" % p))); Z = np.load(os.path.join(d, "rows_%d.npz" % p))
    S = Z["S"].copy(); D = Z["D"].copy(); S[0] = 0; D[0] = 0
    log("   rows p = %d to n = %d built in %.1fs (H = %d, CM cells %s, fixed cell %d)" % (p, nmax, time.time() - t, J["H"], J["cells"], J["fix"]))
    return S, D, J

# ============================ (A) the row gates ============================
log("(A) row gates: p = 1571 (class 59) and 5003")
rows = {}
gate_info = {}
for p, nmax in ((1571, 200000), (5003, 410000), (20021, 150000), (50021, 600000)):
    S, D, J = build_rows(p, nmax); rows[p] = (S, D, J)
    ch = J["fix"]; c = J["cand"]
    wrong = {int(k): v for k, v in c.items() if int(k) != ch}
    gate_info[p] = dict(fix=ch, fe_chosen=c[str(ch)]["fe_rel"], i5_chosen=c[str(ch)]["i5_mismatch"], wrong_fe=[v["fe_rel"] for v in wrong.values()], wrong_i5=[v["i5_mismatch"] for v in wrong.values()],
                        gate_S=J["gate_S"], edge_N0=J["edge_N0"], N0=J["N0"], m0=J["m0"], H=J["H"], NMAX=J["NMAX"])
    log("   p = %d: fixed cell %d, I5 mismatches %d, theta FE defect %.2e; other cells: FE %s, I5 mismatches %s; S = 6 a_eta below N0: %s (S(N0) - 6a_eta(N0) = %g)" % (
        p, ch, c[str(ch)]["i5_mismatch"], c[str(ch)]["fe_rel"], ["%.3g" % v["fe_rel"] for v in wrong.values()], [v["i5_mismatch"] for v in wrong.values()], J["gate_S"], J["edge_N0"]))
for p in (1571, 5003):
    g = gate_info[p]
    okr["(%d) p = %d: the fixed cell of W is the one with 0 I5 mismatches and theta-FE defect <= 2e-15; the other two cells have I5 mismatches and FE defect >= 0.5; S = 6 a_eta below N0" % (1 if p == 1571 else 2, p)] = bool(
        g["i5_chosen"] == 0 and g["fe_chosen"] <= 2e-15 and all(x > 0 for x in g["wrong_i5"]) and all(x >= 0.5 for x in g["wrong_fe"]) and g["gate_S"])
info["gates"] = gate_info

log("(A') rebuilt rows against the cached rows of new-physics (read in place), n >= 1, common range")
cmp_info = {}
for p in (5003, 20021, 50021):
    Zc = np.load(BR + "rows_%d.npz" % p); Sc = Zc["G"][1][1].real.copy(); Dc = Zc["D_f%d_r1" % FIXCELL[p]].real.copy()
    S, D, J = rows[p]; n = min(len(Sc), len(S), len(Dc), len(D))
    eqS = bool(np.array_equal(S[1:n], Sc[1:n])); eqD = bool(np.array_equal(D[1:n], Dc[1:n]))
    cmp_info[p] = dict(common_range=n - 1, S_equal=eqS, D_equal=eqD, fixed_cell_same=bool(J["fix"] == FIXCELL[p]), S0_rebuilt=float(S[0]), S0_cached=float(Sc[0]), D0_cached=float(Dc[0]),
                       i5_mismatch=gate_info[p]["i5_chosen"], sha256_cached=sha256(BR + "rows_%d.npz" % p))
    log("   p = %d: n = 1 .. %d: S equal %s, D equal %s; fixed cell %d (cached %d); I5 mismatches %d; wrong cells' FE defect %s" % (p, n - 1, eqS, eqD, J["fix"], FIXCELL[p], gate_info[p]["i5_chosen"], ["%.3g" % x for x in gate_info[p]["wrong_fe"]]))
okr["(3) the rebuilt rows at 5003 (to 410000), 20021 (to 150000), 50021 (to 600000) equal the cached rows bit for bit on n = 1 .. 7560 / 34275 / 214419, with the cached fixed cell and 0 I5 mismatches"] = bool(
    all(c["S_equal"] and c["D_equal"] and c["fixed_cell_same"] and c["i5_mismatch"] == 0 for c in cmp_info.values()) and
    [cmp_info[p]["common_range"] for p in (5003, 20021, 50021)] == [7560, 34275, 214419])
info["cached_rows"] = cmp_info

# ============================ (B) Q^(X) against Q_eta ============================
def qx_cases(p, S, D, supports, Xs, tag):
    """per-eigenvalue inertia of Q^(X) on each span, tolerance as the run's pG_sweep; the form with the row cut at half its length is the tail check."""
    out = {}
    N = p // 108
    Dh = D.copy(); Dh[len(D) // 2:] = 0; _, lrh, rh = series_from_row(Dh)
    for stag, a in supports.items():
        lf = LevelForms(p, a, S, D)
        for X in Xs:
            QX, inf = lf.QX(X); QXh, _ = lf.QX(X, lrh, rh)
            for spn in ("cos", "thesis"):
                ev = eig_span(QX, lf.A0, spn); evh = eig_span(QXh, lf.A0, spn); err = np.abs(ev - evh)
                tol = np.maximum(10 * err, max(10 * inf["floor"], 1e-13 * np.max(np.abs(ev))))
                qe = eig_span(lf.Qeta, lf.A0, spn)
                neg = [float(x) for x in ev[ev < -tol]]
                r = dict(p=p, support=stag, a=a, X=X, span=spn, NMAX=len(D) - 1, kappa=len(neg), unresolved=int(np.sum(np.abs(ev) <= tol)), negatives=neg, lmin=float(ev[0]), lmin_halfrow=float(evh[0]),
                         Qeta_lmin=float(qe[0]), ratio=float(ev[0] / qe[0]), halfrow_rel_change=float(abs(ev[0] - evh[0]) / abs(ev[0])), floor=inf["floor"])
                out["%s|%g|%s" % (stag, X, spn)] = r
                log("   p = %d %s (a = %.4f) X = %.1f %-6s: kappa %d (unresolved %d)%s, lambda_min(Q^(X)) = %.5g, lambda_min(Q_eta) = %.5g, ratio %.4f, half-row change %.1e rel" % (
                    p, stag, a, X, spn, r["kappa"], r["unresolved"], (" negatives " + ", ".join("%.5g" % x for x in neg)) if neg else "", r["lmin"], r["Qeta_lmin"], r["ratio"], r["halfrow_rel_change"]))
    return out

log("(B) Q^(X) at p = 5003 (rows to 410000), own spans a = (log 46)/2, /4; X = 2.5 and the contrast X = 4")
S5, D5, _ = rows[5003]
sup5 = {"own L/2": math.log(46) / 2, "own L/4": math.log(46) / 4}
B5 = qx_cases(5003, S5, D5, sup5, (2.5, 4.0), "5003")
log("(B') p = 1571 (class 59, rows to 200000), own span a = (log 14)/2; X = 2.5 and 3")
S1, D1, _ = rows[1571]
B1 = qx_cases(1571, S1, D1, {"own L/2": math.log(14) / 2}, (2.5, 3.0), "1571")
info["Q_X_5003"] = B5; info["Q_X_1571"] = B1
c25 = [B5["%s|2.5|%s" % (s, sp)] for s in sup5 for sp in ("cos", "thesis")]
okr["(4) Q^(2.5) at 5003 on the four own spans (cosine / thesis, a = (log 46)/2, /4): positive definite (kappa 0, nothing unresolved), lambda_min ratio to Q_eta in [0.815, 1.200], half-row change <= 5e-7 relative"] = bool(
    all(r["kappa"] == 0 and r["unresolved"] == 0 and 0.815 <= r["ratio"] <= 1.200 and r["halfrow_rel_change"] <= 5e-7 for r in c25))
okr["(5) the registered number: lambda_min(Q^(2.5)) at 5003, cosine, a = (log 46)/2 equals 3.164e-4 to 1e-3 relative (Q_eta: 3.01e-4)"] = bool(abs(B5["own L/2|2.5|cos"]["lmin"] / 3.164e-4 - 1) < 1e-3 and abs(B5["own L/2|2.5|cos"]["Qeta_lmin"] / 3.01e-4 - 1) < 3e-3)
r4 = B5["own L/2|4|cos"]
okr["(6) the contrast X = 4 at 5003, cosine, a = (log 46)/2: exactly one resolved negative square, -55.13 to 1e-3 relative (the shallow band zero at s = -1.72211 + 39.0746i, found post hoc)"] = bool(r4["kappa"] == 1 and abs(r4["negatives"][0] / -55.13 - 1) < 1e-3)
r1a = B1["own L/2|2.5|cos"]; r1b = B1["own L/2|3|cos"]
okr["(7) p = 1571, own L/2, cosine: Q^(2.5) positive definite with the ratio in [0.815, 1.200]; Q^(3) has one resolved negative square, -0.150 to 1e-2 relative (the shallow band zero at s = -0.99237 + 15.2061i)"] = bool(
    r1a["kappa"] == 0 and r1a["unresolved"] == 0 and 0.815 <= r1a["ratio"] <= 1.200 and r1b["kappa"] == 1 and abs(r1b["negatives"][0] / -0.1502 - 1) < 1e-2)

for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
ident = all(okr.values())
try: gitc = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
except Exception: gitc = "?"
json.dump(dict(rule=okr, cheap_part_holds=bool(ident), info=info, sage=version(), python=platform.python_version(), numpy=np.__version__, machine=platform.platform(), git_commit=gitc, seconds=time.time() - T0),
          open(os.path.join(OUT, "positive_chase_rule.json"), "w"), indent=1, default=float)
print("CHEAP PART (row gates at 1571 and 5003, rebuilt rows = cached rows at 5003 / 20021 / 50021, Q^(2.5) against Q_eta at 5003 and 1571): %s ; registered (A) the Brandt-free decomposition, (B) the 17 class levels, (C) beyond height 40, (D) larger spans, (E) controls, (F) the 50021 weight: not decided here (agent's scripts; the receipt's RESULTS.md)" % (
    "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_)))
