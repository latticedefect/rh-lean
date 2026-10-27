# compute/sage/far_left_zeros.py -- driver for the far-left-zeros experiment (run 2026-10-26; Tom: "is the far left windows just 2 and 3", then "write it up in the notes unless you can find something else that connects"; LIVE_PROOF section 0.4 items 7 and 10 / hints register H78, H82, H84, new H85).
# NOT a .sage script: plain Python 3 that uses Sage only for r_K (QuadraticField, ideals_of_bdd_norm, kronecker_symbol, divisors), and numpy / mpmath for everything else, so it is run with `sage -python`
# (Sage 10.9: Python 3.14.3, numpy 2.4.4, mpmath 1.4.1), from the repository root:
#     [FL_OUT=<folder>] sage -python compute/sage/far_left_zeros.py
# This file is the CHEAP PART of the experiment and nothing else (about 2 minutes):
#   (1) the three cached eta rows (brandt_rows/rows_<p>.npz, p = 5003, 20021, 50021, read in place by the agent's fl_rows.eta_row) are integer-valued, D(n) = 0 for n < N0 = p//108 + 1;
#   (2) I5 over its WHOLE range, D(n) = 2 r_K(108 n - p) for every n >= N0 with 108 n < 2 p: 46, 185, 463 values, 0 mismatches expected (the registered range 108 n < 2 p, one term shorter than the brief's N0 <= n < 2 N0: n = 2 N0 - 1 is not in it and is only printed);
#   (3) the numpy sieve for r_K(m) = sum_{d | m} chi_{-3}(d) against Sage: ideals_of_bdd_norm of QQ(sqrt -3) for every m <= 3000, sum_d kronecker_symbol(-3, d) for 2000 random m <= 4.5e6 (seed 20261026, the agent's fl_rk_check.sage) and for every m = 108 n - p of (2);
#   (4) P1: the zeros of F(w) = P_D(w) N0^w / D(N0), P_D = sum_{n >= N0} D_Sage(n) n^-w from the cached row (all n <= NMAX = 7560), in the box [5, 20] x (0, 1200] at p = 5003, by the argument principle on a grid of cells (adaptive boundary sampling, a
#       heuristic, not a certificate) + recursive bisection + Newton, on the agent's two grids (cells 1 x 10, step cap 0.5; cells 0.75 x 7.3, step cap 0.2): total winding = number located, the 23 zeros of the dual_remainder receipt (compute/receipts/2026-10-25_dual_remainder/
#       farzeros_5003_5_20_1200.json) each reproduced to 1e-6, no extra zero, no real zero on [4, 40], residual |F| <= 1e-12, floats against mpmath (dps 30, exact integer D) to 1e-10;
#   (5) P2: the same machinery on the I5 series alone (30 nonzero terms n = 47 ... 92, ideal counts only): winding = located = the full row's count, every receipt zero with Re w >= 8 has an I5 zero within 0.5, floats against mpmath to 1e-10.
#   A rule for these items only (never set by hand) ends the file. Everything else (the box at 20021 and 50021, the scaling P3, the weights P4, the photon control P5, the exploratory E1 - E3, the limit E2 / E2b) is the agent's scripts in compute/sage/far_left_zeros/ (README.md there: run order, inputs),
#   which this driver IMPORTS UNCHANGED (fl_core.py, fl_rows.py; the box logic below is fl_run.py's, restated). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by this file; the receipt's VERDICT (positive for the registered connection;
#   negative for "march left linearly in p" as registered, for the two-term heuristic and for the polynomial approximation) is not decided by this file.
# STATUS: the experiment was run by an agent in a scratch folder, script by script (2026-10-26, scratch files 20:45 to 21:10 EDT, about 25 minutes of wall time). This driver was assembled when the run was PACKAGED and re-executed then (see the receipt's RUN.md for what it reproduced).
#
# ---- PROPOSAL (written before any zero search, 2026-10-26: proposal.md written 20:45:10; the first computation, fl_rk_check.sage / fl_rows.py, 20:48:01; the full text is receipts/2026-10-26_far_left_zeros/proposal.md) ----
QUESTION   = ("Tom, 2026-10-26: 'is the far left windows just 2 and 3', then 'write it up in the notes unless you can find something else that connects'. The dual_remainder run found that the window form is made indefinite by the far-left zeros of Lambda_S (5003: 34 zeros, Re s in [-18.2, -3.3], "
              "heights 78 - 3400; the one at -12.20 + 145.6i weighs 8.3e13), the mirror s -> 2 - s of the zeros of P_D(w) = sum_n D(n) n^-w at Re w in [5, 20]. Are they the Ward zeros at 2 and 3? If not, what are they: for Re w large P_D is dominated by its first terms past the window, "
              "which gross_waldspurger I5 gives, D(n) = 2 r_K(108 n - p) for 108 n < 2 p. Are the zeros those of the ideal-count series sum 2 r_K(108 n - p) n^-w (23 of 23 at 5003), and how do they scale with p (5003, 20021, 50021)?")
HYPOTHESIS = ("Orchestrator, 2026-10-26, before the test (LIVE_PROOF 0.4 item 10, hint H84, quoted verbatim in proposal.md): the far zeros are the zeros of the Dirichlet series of the ideal counts of 108 n - p, at Re w ~ N0 log|D(n+1)/D(n)| with height spacing ~ 2 pi N0, N0 = p//108 + 1; they scale with N0, so they march left "
              "linearly in p and their window weights e^{|beta - 1/2| L/2} grow. Agent's priors and mechanism (proposal.md section 1, written before the run): with n = N0 + k, n^-w = N0^-w exp(-w log(1 + k/N0)), tau = w/N0, z = e^-tau: F(w) ~ Q(z) = sum_k r_K(m0 + 108 k) z^k / r_K(m0), m0 = 108 N0 - p; "
              "the two-term balance does not locate individual zeros (the Newton polygon is nearly flat); the polynomial picture is expected to break at N0 = 47 (the curvature correction is O(1)); LIMIT p -> infinity with m0 fixed: F(N0 tau) -> sum_k r_K(m0 + 108 k) e^{-tau k} / r_K(m0), "
              "the m0 mod 108 component of the theta series of Z[omega], not zeta_{Q(omega)} scaled.")
REFUTES    = ("Agent (proposal.md): P1 reproduce: the zeros of F in [5, 20] x (0, 1200] at 5003 by an argument-principle count and Newton; PASS if all 23 receipt zeros are reproduced to 1e-6 in w and the count on the box equals the number located (extra zeros are reported as ones the receipt missed); floats vs mpmath (dps 30) to 1e-10. "
              "P2 I5 only: the same machinery on sum_{108 n < 2p} 2 r_K(108 n - p) n^-w; PASS if every receipt zero with Re w >= 8 has an I5 zero within 0.5 and the counts agree. P3 scaling at 20021 and 50021: (P3a) the box [5, 20] x (0, 1200 N0/47]: PASS for 'march left linearly in p' if the median Re w grows like N0 and the mean spacing "
              "like 2 pi N0 within a factor 2 (stated in advance: a fixed band caps Re w at 20, so the first clause cannot pass); (P3b, added before the run) the scaled box [5 N0/47, 32 N0/47] x (0, 1200 N0/47]: count within a factor 2 of 23, median Re w/N0 within 25 %, spacing/N0 within a factor 2. "
              "P4 window weights of every located far zero on the cosine span, validated against the receipt (8.3e13, 2.6e9, 4.5e8); does the dominant weight grow or shrink from 5003 to 50021. P5 control: the photon row's dual has no zero on the box. This driver (cheap part): any item of the rule below failing.")
NODES      = ["RH_CMStrip_completed_swap", "RH_BrandtProbe_exists_stripLevel_principal"]   # proposal.md lists none; the first is the sealed node completed(S,D,q)(s) = -completed(D,S,q)(2-s), through which the zeros of Lambda_S at s = 2 - w are the zeros of P_D; the second the sealed node that produces the strip level with the D row; no Lean written or run
# ---- PARAMETERS AND PRECISION (this part) ----
# rows: float64 integers D_Sage = brandt_rows/rows_<p>.npz['D_f{0,2,2}_r1'] (the Frobenius-fixed cell chosen by A-independence in the rows' own AFE; fix = 0 at 5003, 2 at 20021 and 50021), read in place, never copied (sha256 in the receipt's RUN.md). r_K: numpy integer sieve, exact.
# zeros: float64 numpy, terms truncated where the dropped weight is <= 1e-15; Newton to a step of 1e-14; mpmath dps 30 with the exact integer D and six Newton steps from the float zero. The sampling rule of the argument principle (|d arg F| <= 0.5 and h|F'/F| <= 0.5 between samples, else bisect)
# is a heuristic, not a certificate: no completeness certificate is claimed anywhere.
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, math, datetime, platform, subprocess
sys.dont_write_bytecode = True
sys.stdout.reconfigure(line_buffering=True)
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "far_left_zeros")                  # the agent's scripts, unchanged (fl_core.py, fl_rows.py are imported)
sys.path.insert(0, SCR)
import numpy as np, mpmath as mp
NAME = "far_left_zeros"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("FL_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "fl_rule.json")):
    raise SystemExit("fl_rule.json already exists in %s: a rerun is a new dated folder (set FL_OUT); stop, do not overwrite" % OUT)
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "fl_driver.log"), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
T0 = time.time()
def log(*a): print("[%7.1fs]" % (time.time() - T0), *a, flush=True)
try:
    from sage.all import QuadraticField, kronecker_symbol, divisors, set_random_seed, ZZ, version
except Exception as e:
    raise SystemExit("this driver needs Sage for r_K: run it with `sage -python compute/sage/far_left_zeros.py` (import failed: %r); stop" % (e,))
from fl_rows import eta_row, i5_series, rK_table, ROWS
import fl_core

LEVELS = (5003, 20021, 50021)
NMAXS = {5003: 7560, 20021: 34275, 50021: 214419}
RECEIPT = os.path.join("compute", "receipts", "2026-10-25_dual_remainder", "farzeros_5003_5_20_1200.json")   # in this repository, relative to the root
BOX = (5.0, 20.0, 1200.0)

# ---------------- (3) the r_K sieve first (the largest table, M = 4.5e6, is built once and reused by the smaller requests) ----------------
log("building the r_K sieve to 4.5e6")
rk = rK_table(4500000)
K = QuadraticField(-3, 'a')
M = 3000
Id = K.ideals_of_bdd_norm(M)
bad_ideals = [m for m in range(1, M + 1) if len(Id[m]) != rk[m]]
log("ideals_of_bdd_norm of QQ(sqrt -3) vs the sieve, m <= %d: mismatches %d" % (M, len(bad_ideals)))
set_random_seed(20261026)
ms = [int(ZZ.random_element(1, 4500001)) for _ in range(2000)]
bad_div = [m for m in ms if sum(int(kronecker_symbol(-3, d)) for d in divisors(ZZ(m))) != rk[m]]
log("sum_{d|m} kronecker(-3, d) vs the sieve, 2000 random m <= 4.5e6 (seed 20261026): mismatches %d" % len(bad_div))
r3 = (int(rk[73]), int(rk[67]), int(rk[91]))
log("r_K(73), r_K(67), r_K(91) = %d %d %d" % r3)

# ---------------- (1), (2) the rows and I5 over its whole range ----------------
rows = {}; i5rows = {}; bad_i5_sage = 0
for p in LEVELS:
    D, N0, ds = eta_row(p)                                    # asserts: D real, N0 = first nonzero index = p//108 + 1 (so D(n) = 0 for n < N0)
    integer = bool(np.all(D == np.rint(D)))
    NMAX = len(D) - 1
    ns = [n for n in range(N0, 2 * p) if 108 * n < 2 * p]
    mism = [n for n in ns if int(D[n]) != 2 * int(rk[108 * n - p])]
    sage_bad = [n for n in ns if sum(int(kronecker_symbol(-3, d)) for d in divisors(ZZ(108 * n - p))) != rk[108 * n - p]]
    bad_i5_sage += len(sage_bad)
    n2 = 2 * N0 - 1
    log("p = %d: N0 = %d, NMAX = %d, D(N0) = %d, m0 = 108 N0 - p = %d, integer-valued %s; I5 range n = %d ... %d (%d values, 108 n < 2p): mismatches %d; r_K of those m vs Sage divisor sums: mismatches %d" % (
        p, N0, NMAX, int(D[N0]), 108 * N0 - p, integer, ns[0], ns[-1], len(ns), len(mism), len(sage_bad)))
    log("    (information, not in the rule) n = 2 N0 - 1 = %d is outside the I5 range (108 n = %d >= 2p = %d): D(%d) = %d, 2 r_K(108 n - p) = %d" % (
        n2, 108 * n2, 2 * p, n2, int(D[n2]), 2 * int(rk[108 * n2 - p])))
    rows[p] = dict(N0=int(N0), NMAX=int(NMAX), D_N0=int(D[N0]), m0=int(108 * N0 - p), integer=integer, nvalues=len(ns), mismatches=len(mism), range=[int(ns[0]), int(ns[-1])], sage_divisor_sum_mismatches=len(sage_bad),
                   n_2N0m1=dict(n=int(n2), D=int(D[n2]), two_rK=2 * int(rk[108 * n2 - p])))

# ---------------- (4), (5) the zeros at 5003 ----------------
def box_zeros(ds, X0, X1, Y1, CW, CH, HCAP):
    """fl_run.py's grid: cells CW x CH on [X0, X1] x (1e-4 CH, Y1], argument principle + bisection + Newton (fl_core.find_zeros)."""
    t = time.time()
    X = np.arange(X0, X1 + 1e-9, CW); X[-1] = X1
    Y = np.arange(1e-4 * CH, Y1 + 1e-9, CH)
    if Y[-1] < Y1 - 1e-9: Y = np.append(Y, Y1)
    zs, st = fl_core.find_zeros(ds, X, Y, hcap=HCAP, scale=CW, log=log)
    for z in zs: z['s_re'] = 2 - z['w_re']
    log("    grid %d x %d cells (CW %g, CH %g, hcap %g): total winding %d, located %d; samples %d, refinements %d / %d, max |winding - integer| %.2e; %.1f s" % (
        len(X) - 1, len(Y) - 1, CW, CH, HCAP, st['total_winding'], len(zs), st['samples'], st['refine'], st['locate_refine'], st['max_frac'], time.time() - t))
    return zs, st

def mp_check(kind, p, zs):
    """fl_mpcheck.py's check: Newton in mpmath (dps 30), exact integer coefficients, all terms; returns max |w_float - w_mp| and the relative residuals."""
    mp.mp.dps = 30
    if kind == 'eta':
        D, N0, _ = eta_row(p); ns = [int(n) for n in np.nonzero(D)[0]]; cs = [int(D[n]) for n in ns]
    else:
        info, _ = i5_series(p); ns = [int(n) for n in info['n']]; cs = [int(c) for c in info['c']]
    L = [mp.log(n) for n in ns]
    def F(w):
        f = mp.mpc(0); fd = mp.mpc(0)
        for c, l in zip(cs, L):
            e = c * mp.exp(-w * l); f += e; fd -= l * e
        return f, fd
    out = []; mx = 0.0
    for z in zs:
        w0 = mp.mpc(z['w_re'], z['w_im']); w = w0
        for it in range(6):
            f, fd = F(w); w = w - f / fd
        f, fd = F(w); nrm = abs(cs[0] * mp.exp(-w * L[0]))
        d = float(abs(w - w0)); mx = max(mx, d)
        out.append(dict(w_float=[z['w_re'], z['w_im']], w_mp=[mp.nstr(w.real, 25), mp.nstr(w.imag, 25)], diff=d, resid_rel=float(abs(f) / nrm)))
    return mx, out

def save(tag, kind, p, box, cell, hcap, N0, zs, st, secs):
    json.dump(dict(kind=kind, p=p, box=list(box), cell=list(cell), hcap=hcap, N0=N0, stats=st, zeros=zs, seconds=secs), open(os.path.join(OUT, "zeros_%s.json" % tag), "w"), indent=1, default=float)

W_ = lambda z: complex(z['w_re'], z['w_im'])
nearest = lambda w, L: min(L, key=lambda u: abs(u - w))
rec = [W_(z) for z in json.load(open(RECEIPT))['zeros']]
log("the dual_remainder receipt's far zeros of P_D in [5, 20] x (0, 1200] at 5003: %d (%s)" % (len(rec), RECEIPT))
p = 5003
D5, N05, ds_full = eta_row(p)
log("P1: the full cached row, p = 5003 (%d nonzero terms)" % len(ds_full.lam))
t = time.time(); zs1, st1 = box_zeros(ds_full, BOX[0], BOX[1], BOX[2], 1.0, 10.0, 0.5); save("P1_eta_5003", "eta", p, BOX, (1.0, 10.0), 0.5, N05, zs1, st1, time.time() - t)
t = time.time(); zs1b, st1b = box_zeros(ds_full, BOX[0], BOX[1], BOX[2], 0.75, 7.3, 0.2); save("P1_eta_5003_grid2", "eta", p, BOX, (0.75, 7.3), 0.2, N05, zs1b, st1b, time.time() - t)
Z1 = [W_(z) for z in zs1]; Z1b = [W_(z) for z in zs1b]
d_rec = [abs(nearest(w, Z1) - w) for w in rec]                 # each receipt zero against the nearest zero located here
d_rev = [abs(nearest(w, rec) - w) for w in Z1]                # each located zero against the nearest receipt zero (an extra zero shows here)
extra = [w for w, d in zip(Z1, d_rev) if d > 1e-6]
grid2_d = max(abs(nearest(w, Z1b) - w) for w in Z1)
xs = np.linspace(4.0, 40.0, 3601); Fr, _ = ds_full.ev(xs.astype(complex), xmin=4.0)
minF = float(np.min(Fr.real)); maxim = float(np.max(np.abs(Fr.imag)))
max_resid = max(z['resid'] for z in zs1)
log("P1: %d receipt zeros, %d located (winding %d; second grid: located %d, winding %d); max |w - receipt| %.2e; extra zeros (not within 1e-6 of a receipt zero) %d; max grid1-grid2 %.2e; max |F| at the zeros %.1e; real axis [4, 40]: min F %.6f, max |Im F| %.1e" % (
    len(rec), len(Z1), st1['total_winding'], len(Z1b), st1b['total_winding'], max(d_rec), len(extra), grid2_d, max_resid, minF, maxim))
t = time.time(); mx_full, mpf = mp_check('eta', p, zs1)
json.dump(dict(src="zeros_P1_eta_5003.json", dps=30, max_diff=mx_full, zeros=mpf), open(os.path.join(OUT, "mpcheck_P1_eta_5003.json"), "w"), indent=1)
log("P1: floats against mpmath (dps 30, exact integer D, all %d terms): max |w_float - w_mp| = %.2e (%.0f s)" % (len(ds_full.lam), mx_full, time.time() - t))

log("P2: the I5 series alone, p = 5003")
info, ds_i5 = i5_series(p)
log("    %d nonzero terms, n = %d ... %d, ideal counts only (no Brandt data)" % (len(info['n']), info['n'][0], info['n'][-1]))
t = time.time(); zs2, st2 = box_zeros(ds_i5, BOX[0], BOX[1], BOX[2], 1.0, 10.0, 0.5); save("P2_i5_5003", "i5", p, BOX, (1.0, 10.0), 0.5, N05, zs2, st2, time.time() - t)
Z2 = [W_(z) for z in zs2]
rows_p2 = []
for w, a in zip(rec, [nearest(w, Z1) for w in rec]):
    b = nearest(a, Z2); rows_p2.append(dict(receipt=[w.real, w.imag], full=[a.real, a.imag], i5=[b.real, b.imag], d_i5=abs(b - a), ge8=bool(a.real >= 8)))
m8 = [r for r in rows_p2 if r['ge8']]
bins = [(5, 6), (6, 8), (8, 10), (10, 16), (16, 20)]
for lo, hi in bins:
    s_ = [r['d_i5'] for r in rows_p2 if lo <= r['full'][0] < hi]
    if s_: log("    Re w in [%g, %g): n = %d, median |dw| %.2e, max %.2e" % (lo, hi, len(s_), float(np.median(s_)), max(s_)))
log("P2: I5 count %d (winding %d) against the full row's %d; Re w >= 8: %d zeros, max |dw| %.4f (pass line 0.5); all %d zeros: max |dw| %.4f" % (
    len(Z2), st2['total_winding'], len(Z1), len(m8), max(r['d_i5'] for r in m8), len(rows_p2), max(r['d_i5'] for r in rows_p2)))
t = time.time(); mx_i5, mpi = mp_check('i5', p, zs2)
json.dump(dict(src="zeros_P2_i5_5003.json", dps=30, max_diff=mx_i5, zeros=mpi), open(os.path.join(OUT, "mpcheck_P2_i5_5003.json"), "w"), indent=1)
log("P2: floats against mpmath (dps 30, exact integer coefficients): max |w_float - w_mp| = %.2e (%.0f s)" % (mx_i5, time.time() - t))

# ---------------- rule for THIS part only, evaluated from the data above; never set by hand ----------------
# Holds iff: (1) at p = 5003, 20021, 50021 the cached rows are integer-valued and D(n) = 0 for n < N0 = p//108 + 1 (D(N0) != 0); (2) I5, D(n) = 2 r_K(108 n - p), has 0 mismatches over its whole range 108 n < 2p, with exactly 46, 185, 463 values (= p//108);
# (3) the sieve for r_K has 0 mismatches against Sage (ideals of QQ(sqrt -3) for m <= 3000; divisor sums at 2000 random m <= 4.5e6 and at every m of (2)) and r_K(73), r_K(67), r_K(91) = 2, 2, 4; (4) P1 at 5003, registered pass lines: the argument-principle
# count on the box equals the number of zeros located on both grids, the 23 receipt zeros are each reproduced to 1e-6 and no extra zero is located (the count is 23), the two grids agree to 1e-6, F has no real zero on [4, 40], and the residual |F| <= 1e-12 at the zeros;
# (5) floats against mpmath to 1e-10 (full row and I5 series, the registered line); (6) P2: the I5 series has winding = located = the full row's count, and every receipt zero with Re w >= 8 has an I5 zero within 0.5 (the registered line).
okr = {}
okr["(1) cached rows integer-valued at 5003, 20021, 50021; D(n) = 0 for n < N0 = p//108 + 1, D(N0) != 0"] = bool(all(rows[q]['integer'] and rows[q]['D_N0'] != 0 for q in LEVELS))
okr["(2) I5: D(n) = 2 r_K(108 n - p) for every n >= N0 with 108 n < 2p: 46 / 185 / 463 values, 0 mismatches"] = bool([rows[q]['nvalues'] for q in LEVELS] == [46, 185, 463] and all(rows[q]['mismatches'] == 0 for q in LEVELS))
okr["(3) the r_K sieve = Sage (ideals m <= 3000; 2000 random divisor sums; every m of (2)); r_K(73), r_K(67), r_K(91) = 2, 2, 4"] = bool(len(bad_ideals) == 0 and len(bad_div) == 0 and bad_i5_sage == 0 and r3 == (2, 2, 4))
okr["(4) P1 at 5003: winding = located = 23 on both grids; 23 receipt zeros reproduced to 1e-6, none extra; grids agree to 1e-6; no real zero on [4, 40]; |F| <= 1e-12"] = bool(
    st1['total_winding'] == len(zs1) == 23 and st1b['total_winding'] == len(zs1b) == 23 and len(rec) == 23 and max(d_rec) <= 1e-6 and len(extra) == 0 and grid2_d <= 1e-6 and minF > 0 and maxim < 1e-9 and max_resid <= 1e-12)
okr["(5) floats against mpmath (dps 30) to 1e-10: full row and I5 series"] = bool(mx_full <= 1e-10 and mx_i5 <= 1e-10)
okr["(6) P2: I5 winding = located = the full row's count (23); every receipt zero with Re w >= 8 has an I5 zero within 0.5"] = bool(st2['total_winding'] == len(zs2) == len(zs1) and len(m8) > 0 and max(r['d_i5'] for r in m8) <= 0.5)
for k_, v_ in okr.items(): log("RULE", k_, ":", v_)
ident = all(okr.values())
try: gitc = subprocess.run(["git", "rev-parse", "--short", "HEAD"], capture_output=True, text=True).stdout.strip()
except Exception: gitc = "?"
json.dump(dict(rule=okr, cheap_part_holds=bool(ident), rows=rows, r_K=dict(ideals_mismatches=len(bad_ideals), divisor_sum_mismatches_random=len(bad_div), divisor_sum_mismatches_I5_range=bad_i5_sage, r73_r67_r91=list(r3)),
               P1=dict(located=len(zs1), winding=st1['total_winding'], grid2_located=len(zs1b), grid2_winding=st1b['total_winding'], max_diff_receipt=max(d_rec), extra=len(extra), grid1_vs_grid2=grid2_d, min_F_real_axis=minF, max_resid=max_resid, mp_max_diff=mx_full),
               P2=dict(located=len(zs2), winding=st2['total_winding'], max_dw_ge8=max(r['d_i5'] for r in m8), max_dw_all=max(r['d_i5'] for r in rows_p2), n_ge8=len(m8), mp_max_diff=mx_i5, rows=rows_p2),
               sage=version(), python=platform.python_version(), numpy=np.__version__, mpmath=mp.__version__, machine=platform.platform(), git_commit=gitc, rows_files=[ROWS % q for q in LEVELS], seconds=time.time() - T0),
          open(os.path.join(OUT, "fl_rule.json"), "w"), indent=1, default=float)
print("CHEAP PART at p = 5003, 20021, 50021: %s ; registered P3 (scaling), P4 (weights), P5 (control), E1 - E3, the limit E2 / E2b: not decided here (agent's scripts; the receipt's RESULTS.md)" % (
    "hold" if ident else "FAIL: " + "; ".join(k_ for k_, v_ in okr.items() if not v_)))
