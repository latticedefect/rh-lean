# compute/sage/front_law.py -- driver for the front-law experiment (run 2026-10-26; hints register C4 = H11, H10, H2, with H9, H12).
# THIS DRIVER IS PYTHON (numpy / scipy / mpmath), not Sage: the whole run is Python except build_level.sage, which builds a level's rows
# (compute/sage/front_law/build_level.sage, the agent's, unchanged). Run it with Sage's Python so numpy / scipy / mpmath are the versions of the receipt:
#   sage compute/sage/front_law/build_level.sage 10007 3 14920         (writes rows_10007.npz in the current folder; ~10 s)
#   FL_ROWS=<folder of rows_10007.npz> sage -python compute/sage/front_law.py 10007          (from the repository root)
#   a level's rows must exist first (the NMAX of the six C(p) levels and of 10007 / 100019 are in RUN.md and in the agent's build logs, in the receipt's log.txt);
#   FL_FIX=<0|1|2> skips the scan for the Frobenius-fixed cell of the dual (the scan is the agent's fl_fix.py test, ~1 min); FL_OUT=<folder> sets the output folder.
# This file is the CHEAP EXACT / CLOSED-FORM PART of the experiment and nothing else, at one level p = 2 mod 3 (N = p // 108 >= 46 for the registered range):
#   (0) the window (S = 6 a_eta for 1 <= n <= N, D = 0 for n <= N), exact in integers;
#   (1) I1: E(s) = Lambda_S - Phi as the Mellin transform of the edge theta g = theta_S - 6 theta_a, against the Lean's three-piece form (RH.CMStrip.F_sub_L_eq times
#       6 X^s Gamma(s)) in mpmath, at s = 1 + it;
#   (2) I3: g(t) = C t^-k e^{-X(t + 1/t)}, X = 2 pi sqrt(p)/108, with C, k read at t = 1 only, and the log-residual on [1/3, 3];
#   (3) I4: E(1 + it) = 2 C K_{it}(2X) (the Bessel closed form) against the exact E;
#   (4) C(p): |C| / sqrt(p/108) against the value pre-registered for p mod 27 (compute/receipts/2026-10-26_front_law/ RESULTS.md, `c_prediction.md`: 8 -> 1.58432, 14 -> 1.14721,
#       17 -> 2.38863, 11 -> 3.5745).
# It reads no Phi, no PARI table and nothing from new-physics (E is the edge Mellin integral; Phi is not needed for (1)-(4)). It does NOT run the fronts against measured
# sector zeros (I2, P4), the W-odd channel (I5), the Lean-bound front, or the collision test on Xi_p: those are the agent's scripts in compute/sage/front_law/ (README.md there).
#   edits: this driver is NEW at packaging (the agent's code has no single script for this part: the P1 / P3 / C(p) steps are in fl_main.py, fl_verify.py and an unsaved inline
#   script that wrote c_test.log); it calls the agent's unchanged fl_common.py (g_edge, E_line, lean_E_mp) and fz_common.py (lam_mp, for the dual-cell scan) and re-types the
#   new-level branch of fl_common.load() so that the rows are read from FL_ROWS instead of from beside the script. Outputs: OUT/fl_driver_<p>.json and .log (tee); it REFUSES to
#   overwrite an fl_driver_<p>.json already there (a rerun is a new dated folder or a new FL_OUT).
# STATUS: assembled when the experiment was PACKAGED (2026-10-26, after the run) and executed then; see the receipt's RUN.md for what it reproduced. The receipt's VERDICT (negative) is for the
# REGISTERED hypothesis (the collision rule on Xi_p) and is not decided by this file; this file's rule below is for the closed-form law only.
#
# ---- PROPOSAL (written before any run, 2026-10-26: proposal.md last written 09:40:38; peek.py, which only reads arrays, 09:35:08; the first computation 09:43; the full text is receipts/2026-10-26_front_law/proposal.md) ----
QUESTION   = ("Hints register C4 (H11, H10, H2, with H9, H12; LP 0.4 #1): is the front (5.2, 10.5, > 20 at p = 5003, 20021, 50021) predicted by the collision condition: a level zero "
              "leaves the line at the first height where the level error |R_k - L_*| (rate e^{-4 pi sqrt p/108}) exceeds half the gap between an L(eta_0) zero and the nearest Ward zero of E at 2 or 3? "
              "And does the HB bound across the level's line plus pinning give the same growth in p? Tom: 'run c4 and c5 something is missing'. The agent found three different 'fronts' on two functions "
              "(F1 the formula 8 sqrt p/108 for the photon level Xi_p; F2 forward_zeros' |F - L(eta)| >= eps on the eta row; F3 the sector-zero displacement) and asked for an identity for where a "
              "finite level stops copying its limit: (a) the displacement of each zero in terms of E, (b) a closed form for E from the edge structure, (c) the front at any tolerance as a function of p.")
HYPOTHESIS = ("Register: the measured off-line pairs (L(chi_-3) 11.25 / E_2 11.33 at 5003; 15.70 / 15.86 at 20021) are exactly the pairs whose gap is below the level error at their height, none missed, and the "
              "predicted front matches the measured one at the three cached levels and at two new ones (p ~ 10007, 100019) to within one zero spacing. The agent's derivation before the run (proposal.md D1-D3): "
              "Delta t+- = -Re/Im E / (|Phi| phi'); E(s) = Mellin transform of the edge theta g = theta_S - 6 theta_a; if g ~ C t^-k e^{-X(t+1/t)} then E(s) = 2C K_{s-k}(2X), 2X = 4 pi sqrt p/108, turning point "
              "t = 2X = 0.1164 sqrt p, not 0.0741 sqrt p; C and k read at t = 1 only.")
REFUTES    = ("Register: an off-line collided pair whose gap exceeds the level error at its height; an on-line pair whose gap is below it; a predicted front off by more than one zero spacing at a new level. "
              "Agent: P1 E three ways agreeing to 1e-8; P2 predicted/measured in [0.9, 1.1], refuted at a factor 2; P3 |r| <= 0.5 on [1/3, 3] at every level, refuted by a sign change on [1/2, 2] or |r| > 2; P4 every "
              "predicted front within one zero spacing at five old and two new levels. This driver: (0)-(4) above failing at p.")
NODES      = ["RH_CMStrip_strip_zeros_light_up", "RH_CMStrip_strip_tendsto", "RH_CMStrip_norm_F_sub_L_le", "RH_CMStrip_F_sub_L_eq"]   # the register's C4 block, plus F_sub_L_eq, which proposal.md reads
# ---- PARAMETERS AND PRECISION (this part) ----
# rows: the eta row of the Brandt level p (build_level.sage: integer coefficients S, D, a_eta stored as float64); E by Gauss-Legendre on the rotated contour (float64), the Lean form and the Bessel
# function in mpmath (30 digits + height); no Phi (so no PARI). Checks at the heights t = 0.5, 4, 9 on Re s = 1.
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, datetime, math
sys.dont_write_bytecode = True
sys.stdout.reconfigure(line_buffering=True)
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "front_law"))
import fl_common as F, fz_common as fz

p = int(sys.argv[1])
NAME = "front_law"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("FL_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
ROWS = os.path.abspath(os.environ.get("FL_ROWS", "."))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "fl_driver_%d.json" % p)):
    raise SystemExit("fl_driver_%d.json already exists in %s: a rerun is a new dated folder (set FL_OUT); stop, do not overwrite" % (p, OUT))
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "fl_driver_%d.log" % p), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)

MOD27 = {8: 1.58432, 14: 1.14721, 17: 2.38863, 11: 3.5745}   # |C| / sqrt(p/108) by p mod 27, from the five levels 5003, 10007, 20021, 50021, 100019 (c_prediction.md, before the six new levels were built)
Z = np.load(os.path.join(ROWS, "rows_%d.npz" % p))
assert int(Z["p"]) == p and int(Z["window"]) == p // 108 and p % 3 == 2
def make(f, sgn=1):
    S = Z["G"][1][1].real.copy(); D = sgn * Z["D_f%d_r1" % f].real.copy(); a = Z["aeta"].copy()
    S[0] = 0; D[0] = 0
    return dict(p=p, row="eta", S=S, D=D, aeta=a, N=p // 108, Nr=p / 108.0, NMAX=len(S) - 1, lam=2 * math.pi / math.sqrt(p), n0=int(np.nonzero(D)[0][0]))
# the Frobenius-fixed cell of the dual: A-independence of the split Mellin integral (the agent's fl_fix.py test, fz.lam_mp, mpmath 30 digits)
if "FL_FIX" in os.environ:
    f = int(os.environ["FL_FIX"])
    log("dual cell given: f = %d (FL_FIX); A-independence checked for it only" % f)
    cand = [f]
else:
    cand = [0, 1, 2]
errs = {}
for f in cand:
    for sgn in (1, -1):
        dd = make(f, sgn)
        e = max(abs(fz.lam_mp(dd, s, A=1.0, dps=30) / fz.lam_mp(dd, s, A=1.3, dps=30) - 1) for s in (0.8 + 3.0j, 1.3 + 7.0j))
        errs["f%d_sgn%+d" % (f, sgn)] = e
        log("dual cell f=%d D-sign %+d: A-independence rel. error %.2e" % (f, sgn, e))
best = min(errs, key=errs.get); fbest = int(best[1]); sbest = 1 if "+1" in best else -1
log("chosen: f = %d, D-sign %+d (error %.1e)" % (fbest, sbest, errs[best]))
assert sbest == 1, "the dual sign must be +1 (KAPPA = +1, as in fl_fix.py)"
d = make(fbest, 1)
N, n0, lam, Nr = d["N"], d["n0"], d["lam"], d["Nr"]; X = lam * Nr; twoX = 2 * X
res = dict(p=p, N=N, n0=n0, NMAX=d["NMAX"], X=X, twoX=twoX, dual_cell=fbest, dual_cell_errs=errs, p_mod_27=p % 27, record_front_8sqrtp_over_108=8 * math.sqrt(p) / 108)
checks = {}
# (0) the window, exactly
S = d["S"]; a = d["aeta"]; D = d["D"]
win = bool(np.all(S[1:N + 1] == 6 * a[1:N + 1])) and bool(np.all(D[:N + 1] == 0)) and n0 == N + 1
checks["window exact (S = 6 a_eta, 1 <= n <= N; D = 0, n <= N; n0 = N + 1)"] = win
log("(0) N = %d, n0 = %d, S = 6 a_eta on 1..N and D = 0 on 0..N: %s" % (N, n0, win))
# (2) the edge theta at t = 1 and its product form
tg = np.exp(np.linspace(math.log(0.2), math.log(5.0), 81))
g = F.g_edge(d, tg + 0j).real
C = float(F.g_edge(d, np.array([1.0 + 0j]))[0].real * math.exp(2 * X))
e_ = 1e-3; tp = np.array([1 + e_, 1 - e_])
hp = F.g_edge(d, tp + 0j).real * np.exp(X * (tp + 1 / tp))
k = float(-(math.log(abs(hp[0])) - math.log(abs(hp[1]))) / (math.log(1 + e_) - math.log(1 - e_)))
h = g * np.exp(X * (tg + 1 / tg)); r = np.log(np.abs(h)) - np.log(abs(C) * tg ** (-k))
m3 = (tg >= 1 / 3 - 1e-9) & (tg <= 3 + 1e-9)
onesign = bool(np.all(np.sign(g) == np.sign(C))); rmax = float(np.max(np.abs(r[m3])))
res.update(C=C, k=k, g_one_sign=onesign, r_max_13=rmax)
checks["I3 product form (k = 1 to 1e-2, g one sign on [1/5, 5], |r| <= 0.5 on [1/3, 3])"] = bool(onesign and abs(k - 1) < 1e-2 and rmax <= 0.5)
log("(2) C = g(1) e^{2X} = %.6g, k = %.4f, g one sign on [0.2, 5]: %s, max |log residual| on [1/3, 3] = %.3g (registered line 0.5; the law is registered for N >= 46)" % (C, k, onesign, rmax))
# (1), (3) E three ways at s = 1 + it
rows = []
for t in (0.5, 4.0, 9.0):
    s = 1 + 1j * t
    Ee = F.E_line(d, np.array([t]))[0]
    El = F.lean_E_mp(d, s)
    with mp.workdps(30):
        EK1 = complex(2 * C * mp.besselk(mp.mpc(s) - 1, 2 * X))
        EKk = complex(2 * C * mp.besselk(mp.mpc(s) - k, 2 * X))
    rows.append(dict(t=t, E_edge=[Ee.real, Ee.imag], E_lean_mp=[El.real, El.imag], lean_rel=abs(El - Ee) / abs(Ee), bessel_k1_rel=abs(EK1 - Ee) / abs(Ee), bessel_kread_rel=abs(EKk - Ee) / abs(Ee)))
    log("(1,3) t = %4.1f: E = %.8e%+.3ej | Lean three-piece (mpmath) rel diff %.1e | 2C K_{s-1}(2X) rel diff %.1e (k read: %.1e)" % (t, Ee.real, Ee.imag, rows[-1]["lean_rel"], rows[-1]["bessel_k1_rel"], rows[-1]["bessel_kread_rel"]))
res["E_rows"] = rows
checks["I1 E (edge Mellin) = Lean three-piece form to 1e-8 at t = 0.5, 4, 9"] = bool(all(x["lean_rel"] <= 1e-8 for x in rows))
low = [x for x in rows if x["t"] <= X]
checks["I4 E = 2C K_{s-1}(2X) to 1e-3 at the heights t <= X (%s)" % ", ".join("%.1f" % x["t"] for x in low)] = bool(len(low) > 0 and all(x["bessel_k1_rel"] <= 1e-3 for x in low))
# (4) C(p)
cn = abs(C) / math.sqrt(Nr); res["C_over_sqrt_Nr"] = cn
if p % 27 in MOD27:
    rel = abs(cn / MOD27[p % 27] - 1); res["C_pred_rel"] = rel
    checks["C(p): |C|/sqrt(p/108) = %.5f for p mod 27 = %d, to 1e-3" % (MOD27[p % 27], p % 27)] = bool(rel <= 1e-3)
    log("(4) |C|/sqrt(p/108) = %.5f, p mod 27 = %d, registered %.5f, relative difference %.1e; sign of C: %s" % (cn, p % 27, MOD27[p % 27], rel, "+" if C > 0 else "-"))
else:
    log("(4) |C|/sqrt(p/108) = %.5f, p mod 27 = %d: no value registered for this residue (printed only); sign of C: %s" % (cn, p % 27, "+" if C > 0 else "-"))
# the rule for THIS part only
ok = all(checks.values()); res["checks"] = checks; res["seconds"] = time.time() - t0
for kx, v in checks.items(): log("RULE %-110s %s" % (kx, "pass" if v else "FAIL"))
log("FRONT LAW (closed-form part) at p = %d: %s ; N = %d, 2X = 4 pi sqrt p/108 = %.3f (turning point), 8 sqrt p/108 = %.3f (the record's), C = %.6g, |C|/sqrt(p/108) = %.5f ; "
    "registered hypothesis (collision rule on Xi_p), fronts against measured zeros, W-odd channel: not decided here" % (p, "holds" if ok else "FAILS", N, twoX, 8 * math.sqrt(p) / 108, C, cn))
json.dump(res, open(os.path.join(OUT, "fl_driver_%d.json" % p), "w"), indent=1)
