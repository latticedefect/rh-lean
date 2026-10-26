# compute/sage/fricke_parity.sage -- driver for the Fricke-parity experiment (run 2026-10-26; hints register C3 = H35, with H33, H53).
# Usage (from the repository root, Sage on PATH):   sage compute/sage/fricke_parity.sage p K NCPU [cm1 cm2 cm3]
#     the packaged run reproduced at packaging:   sage compute/sage/fricke_parity.sage 1013 90 4     and     sage compute/sage/fricke_parity.sage 5003 2162 4
#     the agent's runs (read off the first lines of its logs, which record the command and `time`):
#         sage fp_build.sage 1013 90 8 | sage fp_build.sage 5003 2162 10 | sage fp_build.sage 20021 34410 6 25 32 1209   (K = N0 * N; the CM cells are read from the level cache when it exists)
# This file is the EXACT-SPLIT CHECK of the experiment and nothing else: it builds the Brandt columns of the CM(-108) cells and of a control set (the agent's fp_build.sage,
# the body below, unchanged except the FIVE edits listed next) and then runs Part 0 of the agent's fp_analyze.py (compute/sage/fricke_parity/fp_part0.py, lines 5-127 of
# fp_analyze.py with four marked edits): with e = U^(1/2) P_eta, e_pm = (e pm We)/2 and s_pm(n) = <e_pm, S(n) e_pm>, it checks S = s_+ + s_- and D = s_+ - s_- (D(n) = <e, S(n) We>),
# s_+(n) = s_-(n) for n < N0, the first n with s_+ != s_- / D != 0 / S != 6 a_eta, the comb coefficients of the two sectors against Lambda_eta, and W P_0 = P_0. Everything else
# (window forms on the even and odd spans, the rank test, the recipes, the zero counts, the module-level pencil inertias) is the agent's scripts in compute/sage/fricke_parity/
# (README.md there: run order and inputs), packaged without rerunning.
#   edits to fp_build.sage: (1) the level caches are read from the folder in the environment variable FP_LEVELS (default ../exp_hecke_generator, as the agent's
#       HERE/../exp_hecke_generator) instead of a sibling of the working directory; (2) every output (fpb_<p>.npz, fpb_<p>.json, fpb_<p>.log, fp_exact_<p>.json/.log) goes to the output folder OUT =
#       compute/receipts/<today>_fricke_parity, or the folder in the environment variable FP_OUT, instead of the working directory; (3) it REFUSES to overwrite an fpb_<p>.npz already there
#       (a rerun is a new dated folder); (4) stdout is also written to OUT/fpb_<p>.log (the agent redirected stdout to that file); (5) `import fp_win` finds fp_win.py in
#       compute/sage/fricke_parity/ and not in the working directory; the part-0 call and the verdict block at the end are new.
# sha256 of the agent's fp_build.sage: 3684e6ec07bf86a756610ee86734aef7d7c164a341e92ae1e8cd6930dc63924f.
# STATUS: the experiment was run once, by an Opus agent in a scratch folder, script by script (2026-10-26 08:11 to 09:22 EDT). This driver was assembled when it was PACKAGED, and was
# then RE-EXECUTED at packaging (see the receipt's RUN.md for what it reproduced). The receipt's RUN.md and RESULTS.md are written by hand from the agent's report and are NOT touched by
# this file. The .npz files are gitignored (compute/receipts/**/*.npz). Sage may write fricke_parity.sage.py beside this file: delete it.
#
# ---- PROPOSAL (written before any run, 2026-10-26: proposal.md born 08:11:01, the first script run 08:12:42; the full text is receipts/2026-10-26_fricke_parity/proposal.md) ----
QUESTION   = ("Hints register C3 (H35, with H33, H53): W1 'the ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel; the Fricke-ODD channel is asymptotically negligible'; "
              "LP 'the fermionic sector is ghost-free'; Tom 'or is the Moebius work I did giving you this more mechanistically'; the recipe FrickeParityGram (Lean, LocalWeil) never evaluated. "
              "At p = 5003 (N = 46) and 20021 (N = 185), supporting 1013 (N = 9) and 167 (module level), split the eta level's window data by the Fricke involution W = B_p(p): "
              "(a) does the odd-sector window form of L(eta) equal c*pen(orbitVec g, orbitVec h) for a Fricke-odd row (the FrickeParityGram recipe: odd window test functions, orbit l^j < N, l = 2, 3), up to one "
              "positive scalar, and is the odd sector closer to a pencil Gram than the unsplit forms (0.77-1.00 pontryagin_index F; 0.88-1.00 gram_dual)? (b) In the eta level's own explicit formula, is the conductor "
              "term log N0 * h^(0)/2pi carried entirely by the W-even part? Also: (ii) ghosts of the two sectors (module, orbits, window forms on an even cosine and a new odd sine span), (iv) the trivial row.")
HYPOTHESIS = ("Pre-run prediction (proposal.md): S(n) = <e, S(n)e> = s_+(n) + s_-(n) and D(n) = <e, S(n)We> = s_+(n) - s_-(n), so D(n) = 0 for n < N0 means s_+ = s_- = S/2 on the window, each sector's "
              "Dirichlet series Lambda_pm = Lambda_S pm Lambda_D is self-dual with conductor p, and the -log N0 that turns p into p/N0 is the leading log-derivative of D = s_+ - s_-, the DIFFERENCE: (b) REFUTED "
              "(the hint says: yes, W-even). Ghosts: the photon is W-even and W P_0 = P_0, so the module and zeta/Z0 have their one ghost in the even sector and none in the odd, but P_eta is photon-free so "
              "NEITHER Fricke sector of the eta orbit has a ghost. Rank: the right side of FrickeParityGram lies in span{T(l^j)P_r : j < M}, M <= floor(log(N-1)/log l) + 1, so any Gram on k odd test functions has "
              "rank <= M; if Q_eta on the odd span has more than M resolved positive eigenvalues the recipe is FALSE at that level for every Fricke-odd row, every c > 0 and every coefficient map. The fixed-map "
              "distances (lit, lin, bil, R_l; Eichler and Pen_2) stay >= 0.8 and match the random-row control.")
REFUTES    = ("Hint (b): the conductor term splitting between parities in proportion to their dimensions, or both sectors carrying conductor p (equal split). Hint (a): odd-sector distance at the random-vector "
              "control level (>= 0.7) at both levels; rank(Q_eta | odd) > M_max (recipe false for every coefficient map); fixed-map distances of the main candidate within 0.05 of the controls (random row, wrong "
              "frequency log m, parity roles swapped) or worse. Ghost claim: refuted if the eta even sector has kappa = 0. Part 0 (this driver): S != s_+ + s_- or D != s_+ - s_- beyond 1e-11, s_+ != s_- below N0, "
              "or the first deviation of S from 6 a_eta not exactly at N0.")
NODES      = ["RH_LocalWeil_pen_frickeOdd_nonneg", "RH_LocalWeil_pen_orbit_eq", "RH_LocalWeil_orbitGram_posSemidef_of_photonFree", "RH_CMStrip_F_eq_conductor_form"]
# ---- PARAMETERS AND PRECISION (this part) ----
# Brandt columns exact (Sage integers: theta series of L_i * conj(L_b)); Part 0 float64 (complex128). Window forms (mpmath, 40 digits, two quadrature levels) and the Lambda_pm zero counts (mpmath,
# 40 digits) are the agent's separate scripts, not run here. External inputs: the level caches level_<p>.npz (keys u, CM, Wperm, B<q>, primes), built by compute/sage/hecke_generator/build_level.sage
# (not in git; the agent read them from ../exp_hecke_generator/); level_<p>.json of the same level are in compute/receipts/2026-10-26_hecke_generator/. Nothing is read from new-physics by this part.
# At p = 20021 no cache exists in the agent's run: the CM cells are given on the command line (25 32 1209) and W is read off M(p) on the column set (the else-branches below).
# ---------------------------------------------------------------------------------------------------------------------------------------------------------------
import os, sys, json, time, datetime, subprocess
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
SCRIPTS = os.path.abspath(os.path.join("compute", "sage", "fricke_parity"))
sys.path.insert(0, SCRIPTS)
import fp_win
p = int(sys.argv[1]); K = int(sys.argv[2]); NCPU = int(sys.argv[3])
NAME = "fricke_parity"
DATE = datetime.date.today().isoformat()
OUT = os.path.abspath(os.environ.get("FP_OUT", os.path.join("compute", "receipts", DATE + "_" + NAME)))
LEVELS = os.path.abspath(os.environ.get("FP_LEVELS", os.path.join("..", "exp_hecke_generator")))
os.makedirs(OUT, exist_ok=True)
if os.path.exists(os.path.join(OUT, "fpb_%d.npz" % p)):
    raise SystemExit("fpb_%d.npz already exists in %s: a rerun is a new dated folder (set FP_OUT); stop, do not overwrite" % (p, OUT))
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "fpb_%d.log" % p), "w")
sys.stdout = _Tee(sys.__stdout__, _log)
# ---- the agent's fp_build.sage from here (its first lines `import sys, os, json, time` / `import numpy as np` / `HERE = os.getcwd()` / `import fp_win` / the argv line are above, edited) ----
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
HG = os.path.join(LEVELS, 'level_%d.npz' % p)
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid)
u = [2 * ZZ(x) for x in Br.monodromy_weights()]
log("H =", H)
chk = {}
if os.path.exists(HG):
    lev = np.load(HG)
    CM = [int(x) for x in lev['CM']]; Wperm = [int(x) for x in lev['Wperm']]
    assert [float(x) for x in u] == list(lev['u'])
    B2 = lev['B2']; B3 = lev['B3']; Bq = {int(q): lev['B%d' % q] for q in lev['primes']}
else:
    CM = [int(x) for x in sys.argv[4:7]]; Wperm = None
    B2 = np.array(Br.hecke_matrix(2).numpy(dtype=float)); B3 = np.array(Br.hecke_matrix(3).numpy(dtype=float)); Bq = {2: B2, 3: B3}
log("CM cells", CM, "W known globally:", Wperm is not None)
N = p // 108; N0 = N + 1
win = fp_win.Window(N)
cols, Wt = fp_win.recipe_weights(win, K, N0)
log("weights", Wt.shape)
rng = np.random.default_rng(int(20261026))
def thv(a, b, prec):
    return np.array(Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(prec), dtype=float)
def W_of(b):
    if Wperm is not None: return Wperm[b]
    th = thv(b, b, p + 1)   # W fixes b iff the left order of L_b has the norm-p element
    if th[p] != 0: return b
    return None
# control set: a W-fixed non-CM class a, a non-CM class b with Wb != b
cand = [i for i in rng.permutation(H) if i not in CM]
a_fix = None; b_pair = None
for i in cand:
    i = int(i); wi = W_of(i)
    if wi == i and a_fix is None: a_fix = i
    if wi != i and b_pair is None: b_pair = i
    if a_fix is not None and b_pair is not None: break
log("control classes: a (W-fixed) =", a_fix, " b =", b_pair)
if Wperm is not None:
    Wb = Wperm[b_pair]
else:
    @parallel(ncpus=NCPU)
    def mpw(i): return float(thv(i, b_pair, p + 1)[p])
    nz = [args[0] for (args, kw), v in mpw(list(range(H))) if v != 0]
    assert len(nz) == 1, nz
    Wb = int(nz[0])
log("W(b) =", Wb)
colset = sorted(set(CM + [a_fix, b_pair, Wb]))
Nk = N
@parallel(ncpus=NCPU)
def colwork(i):
    out = {}
    for b in colset:
        th = thv(i, b, K + 1)
        out[b] = (th[:Nk + 1].copy(), th @ Wt, (th[p] if p <= K else -1.0))
    return out
SM = {b: np.zeros((H, Nk + 1)) for b in colset}; Y = {b: np.zeros((H, Wt.shape[1])) for b in colset}; Mp = {b: np.zeros(H) for b in colset}
for (args, kw), res in colwork(list(range(H))):
    i = args[0]
    for b in colset:
        SM[b][i], Y[b][i], Mp[b][i] = res[b]
log("columns done")
# W on the column set (from M(p) at 20021, from Wperm otherwise)
Wmap = {}
for b in colset:
    if Wperm is not None: Wmap[b] = Wperm[b]
    else:
        nz = np.nonzero(Mp[b])[0]; assert len(nz) == 1, (b, nz); Wmap[b] = int(nz[0])
log("W on column set:", Wmap)
chk['W on CM'] = {int(b): int(Wmap[b]) for b in CM}
chk['control'] = {'a_fixed': int(a_fix), 'b': int(b_pair), 'Wb': int(Wmap[b_pair])}
assert Wmap[b_pair] in colset, "Wb not in column set"
# check vs cached B_q
dev = float(0)
for q, B in Bq.items():
    if q > Nk: continue
    for b in colset:
        dev = max(dev, float(np.max(np.abs(SM[b][:, q] - B[:, b] * float(u[b])))))
chk['max |M(q)_{.,b} recomputed - cached B_q diag(u)|'] = dev
log("column check vs cached B_q:", dev)
# rows on the column set to 4K+1
K4 = 4 * K + 1
rows = {}
for a in colset:
    for b in colset:
        if (b, a) in rows: rows[(a, b)] = rows[(b, a)]; continue
        rows[(a, b)] = thv(a, b, K4)
log("rows to", K4, "done")
out = dict(p=p, H=H, N=N, N0=N0, K=K, u=np.array([float(x) for x in u]), CM=np.array(CM), colset=np.array(colset),
           Wmap=np.array([[b, Wmap[b]] for b in colset]), B2=B2, B3=B3, cols=np.array([list(map(str, c)) for c in cols]))
if Wperm is not None: out['Wperm'] = np.array(Wperm)
for b in colset:
    out['SM_%d' % b] = SM[b]; out['Y_%d' % b] = Y[b]
for (a, b), v in rows.items(): out['R_%d_%d' % (a, b)] = v
np.savez(os.path.join(OUT, 'fpb_%d.npz' % p), **out)
chk["seconds"] = float(time.time() - t0)
json.dump(chk, open(os.path.join(OUT, 'fpb_%d.json' % p), 'w'), indent=1)
log("saved", chk)

# ---- Part 0 on the columns just built, then the verdict rule for THIS part only (never set by hand) ----
rc = subprocess.run(["sage", "-python", os.path.join(SCRIPTS, "fp_part0.py"), str(p)], env=dict(os.environ, FP_OUT=OUT)).returncode
assert rc == 0, "fp_part0.py failed"
ex = json.load(open(os.path.join(OUT, "fp_exact_%d.json" % p)))
print("IDENTITY (part 0) at p = %d: %s ; S = s_+ + s_- and D = s_+ - s_- to %.2g / %.2g ; first n with s_+ != s_- / D != 0 / S != 6 a_eta: %s / %s / %s (N0 = %d) ; W P_0 = P_0: %s" % (
    p, ex["verdict_part0"], ex["part0"]["max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|"][0], ex["part0"]["max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|"][1],
    ex["part0"]["first n with s+ != s-"], ex["part0"]["first n with D != 0"], ex["part0"]["first n with S(n) != 6 a_eta(n)"], ex["N0"], ex["part0"]["W P0 == P0"]))
