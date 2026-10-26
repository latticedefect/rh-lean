# compute/sage/hecke_generator.py -- driver for the Hecke-generator experiment (run 2026-10-26). NOT a .sage script: plain Python 3
# that calls Sage (build_level.sage, zeros.sage) and `sage -python` (numpy, scipy, mpmath), run from the repository root:
#     python3 compute/sage/hecke_generator.py [stage ...]        (stages below, default = all)
# It calls the Opus agent's scripts, copied UNCHANGED into compute/sage/hecke_generator/, in the order of the original run, and
# writes RUN.md / log.txt / RESULTS.md in the template's form.
# STATUS: this driver was written when the run was PACKAGED, from the logs and the agent's RESULTS.md section 10; it has been
# syntax-checked only and has never been executed. The original run happened in a scratch folder (an Opus agent's scratchpad), was
# packaged without being rerun. The command lines are the agent's own (RESULTS.md section 10). A rerun is a new dated folder.
# The agent's scripts read and write next to themselves (HERE = their own folder), so the driver runs them in a temporary COPY of
# compute/sage/hecke_generator/ and copies the outputs into the receipt folder; the committed scripts stay untouched.
#
# ---- PROPOSAL (written before the run, 2026-10-26 06:57 EDT; the full text is receipts/2026-10-26_hecke_generator/proposal.md) ----
QUESTION   = ("Is the Krein-Langer generator that realises the window kernel K_eta (L(eta), Gaussian-smoothed, eps = 0.2) as a matrix coefficient "
              "<e_eta, exp(itA) e_eta> on the Brandt module an element of the Hecke algebra (L7 'look for a v', stopped 2026-10-24 before any fit; L8; "
              "LIVE_PROOF 7.12.6 / 7.12.15) at p = 167, 1013, 5003: commutators with T(2,3,5,7), distance to the commutant, projection onto span{T(n)}, "
              "gauge-free membership on the cyclic space, window-span membership against fake eigenvalues, and the pencil Pi_1 version with the photon as ghost?")
HYPOTHESIS = ("The generator demanded by the window kernel lies in the Hecke algebra on the orbit span: gauge-minimised commutator and projection residual at the "
              "optimiser floor and decreasing with N (167 -> 1013 -> 5003); d_Gross at the d_free level and clearly below the random-mass control; "
              "d_win (A in span{T(n): n < N}) small and clearly below the fake-eigenvalue (Sato-Tate) control.")
REFUTES    = ("Gauge-minimised residuals at the random-control level (about 1 for the projection), not improving with N; d_win at the fake-eigenvalue level. "
              "Restatement (no content either way): d_Gross equally small for random masses (a large maximal abelian algebra realises any window measure). "
              "Pi_1: a Hecke element's only ghost is the photon, of fixed small pencil mass; a kernel ghost far heavier (the pole) is not Hecke.")
NODES      = []   # none: L7/L8 of LIVE_PROOF 7.10 are checklist items, not registered nodes
# Gates (T0), part of the run: K_eta from the zeros equals arch_108 - comb_eta on the window lags to <= 1e-6 relative to K(0) (measured 4e-16 to 7e-16);
# W^2 = 1, u o W = u, W T_q = T_q W at each level (20021 NOT run: its cached receipt fails W T_q = T_q W, and T_q for q < 185 at H = 1669 is outside the budget).
#
# ---- PARAMETERS AND PRECISION (the whole run) ----
LEVELS = [(167, 8, 47), (1013, 4, 47), (5003, 8, 43)]     # (p, NCPU, QMAX) for build_level.sage; Brandt matrices exact integers (Sage BrandtModule)
EPS = 0.2                     # Gaussian regulariser exp(-EPS^2 gamma^2), fixed at all levels (hg_common.EPS)
GAUGE_ITERS = 1500            # hg_run.py second argument (all three levels)
WINFIT_STARTS = {167: 40, 1013: 40, 5003: 150}            # winfit.py second argument (the 40-start 5003 run is also in the receipt)
SEED = 20261026               # numpy default_rng in hg_run.py
ZEROS = "PARI lfunzeros to height 60, 38 digits: L(eta) = zeta_{Q(cbrt 2)}/zeta (69 zeros), zeta (13), L(chi_-3) (22)"
PRECISION = "fits, commutators, projections float64 (numpy/scipy); Toeplitz minors and moments mpmath 60 digits; Brandt matrices exact"
ABS_INPUTS = ["/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24/pontryagin_index/mp_window.py  (in this repo; imported read-only by hg_common.lambdas, Lambda tables)"]
# hg_common.py hard-codes that absolute path (copied unchanged); a rerun on another machine edits the temporary copy, not this line.
# ---------------------------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, shutil, tempfile

NAME = os.path.splitext(os.path.basename(__file__))[0]            # hecke_generator
DATE = datetime.date.today().isoformat()
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "hecke_generator")                        # the agent's scripts, unchanged
OUT = os.path.abspath(os.path.join("compute", "receipts", f"{DATE}_{NAME}"))
os.makedirs(OUT, exist_ok=True)
WORK = tempfile.mkdtemp(prefix="hecke_generator_")                 # temporary copy of the scripts; outputs land here, then are copied to OUT
for f in os.listdir(SCR):
    shutil.copy(os.path.join(SCR, f), WORK)

class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "log.txt"), "a")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()
commands = []

def run(cmd, stdout_to=None):
    """Run one command with cwd = WORK; log header + output."""
    commands.append(" ".join(cmd))
    print("\n" + "=" * 80 + "\n== " + commands[-1] + "\n" + "=" * 80, flush=True)
    t = time.time()
    r = subprocess.run(cmd, cwd=WORK, capture_output=True, text=True)
    print(r.stdout, end=""); print(r.stderr, end="")
    if stdout_to: open(os.path.join(WORK, stdout_to), "w").write(r.stdout)
    print(f"[{cmd[1] if len(cmd) > 1 else cmd[0]}: exit {r.returncode}, {time.time()-t:.0f} s]", flush=True)
    if r.returncode != 0: raise SystemExit(f"{commands[-1]} failed (exit {r.returncode}); stop, do not fix forward")

STAGES = ["build", "zeros", "hg_run", "winfit", "tables"]
want = sys.argv[1:] or STAGES
PS = [p for p, _, _ in LEVELS]

if "build" in want:        # Brandt data, CM cells, Fricke W, gates -> level_<p>.npz / .json  (about 18 s, 1.5 min, 5 min)
    for p, ncpu, qmax in LEVELS:
        run(["sage", "build_level.sage", str(p), str(ncpu), str(qmax)])
if "zeros" in want:        # zeros of L(eta), zeta, L(chi_-3) to height 60 -> zeros.json
    run(["sage", "zeros.sage"])
if "hg_run" in want:       # parts A-F at each level -> hg_<p>.json  (17 s, 3.5 min, 12 min)
    for p in PS:
        run(["sage", "-python", "hg_run.py", str(p), str(GAUGE_ITERS)])
if "winfit" in want:       # deeper search for the window-Hecke generator, true vs fake eigenvalues -> winfit_<p>.json
    for p in PS:
        run(["sage", "-python", "winfit.py", str(p), str(WINFIT_STARTS[p])])
if "tables" in want:       # tables.md
    run(["python3", "hg_tables.py"] + [str(p) for p in PS], stdout_to="tables.md")

# copy outputs: files under 2 MB into OUT, larger ones stay in WORK and are listed with sha256
big = []
for f in sorted(os.listdir(WORK)):
    if f in os.listdir(SCR): continue
    src = os.path.join(WORK, f)
    if os.path.getsize(src) < 2_000_000: shutil.copy(src, OUT)
    else: big.append((f, os.path.getsize(src), subprocess.run(["shasum", "-a", "256", src], capture_output=True, text=True).stdout.split()[0]))

# ---- results: the verdict is set from the measurement (rule below), never by hand afterwards ----
# NEGATIVE if, at the honest window (the largest p, N = 46), the true Hecke eigenvalues do not fit the window kernel clearly better than the
# fake Sato-Tate ones (d_win_true >= min d_win_fake) AND the projection residual of A_fit onto span{I, T(n)} is >= 0.9 (random-control level).
# POSITIVE if both fail; otherwise INCONCLUSIVE.
results = {}
VERDICT = "inconclusive"
try:
    P = max(PS)
    wf = json.load(open(os.path.join(OUT, f"winfit_{P}.json")))
    hg = json.load(open(os.path.join(OUT, f"hg_{P}.json")))
    dt = wf["true"]["d"]; dfake = [x["d"] for x in wf["fake"]]
    results[f"p={P}: d_win true Hecke eigenvalues"] = dt
    results[f"p={P}: d_win fake (Sato-Tate) eigenvalues"] = dfake
    results[f"p={P}: d_Gross (Hecke member, Gross masses)"] = hg["B_crit_Z"]["d_Gross"]
    results[f"p={P}: d_random_masses (5 seeds)"] = hg["B_crit_Z"]["d_random_masses (5 seeds, same search effort)"]
    results[f"p={P}: photon pencil mass (q = 2)"] = hg["C"]["q=2"]["photon pencil mass"]
    resid = hg["B"][next(k for k in hg["B"] if k.startswith("V_N"))]["measurements"]["A_fit"]["proj_resid_span"]   # projection of A_fit onto span{I, T(n)|_V : n < N}
    results[f"p={P}: projection residual of A_fit (V_N)"] = resid
    if dt >= min(dfake) and (resid is None or resid >= 0.9):
        VERDICT = "negative"
    elif dt < min(dfake) and resid is not None and resid < 0.9:
        VERDICT = "positive"
except Exception as e:
    print("verdict rule could not be evaluated:", repr(e))
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
vers = {}
for m in ("numpy", "scipy", "mpmath"):
    r = subprocess.run(["sage", "-python", "-c", f"import {m}; print({m}.__version__)"], capture_output=True, text=True)
    vers[m] = r.stdout.strip() or "?"
sagev = subprocess.run(["sage", "--version"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} -- {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `python3 {sys.argv[0]} {' '.join(sys.argv[1:])}`\n"
            f"- stages: {', '.join(want)}\n- script commands:\n" + "".join(f"  - `{c}`\n" for c in commands) +
            f"- sage: {sagev}; numpy/scipy/mpmath under sage -python: {json.dumps(vers)}\n- machine: {platform.platform()}\n- repo commit: {commit}\n"
            f"- parameters: LEVELS={LEVELS}, EPS={EPS}, GAUGE_ITERS={GAUGE_ITERS}, WINFIT_STARTS={WINFIT_STARTS}, SEED={SEED}\n"
            f"- zeros: {ZEROS}\n- precision: {PRECISION}\n- external inputs: {ABS_INPUTS}\n"
            f"- files over 2 MB (not in git): {big}\n- wall time: {time.time()-t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"VERDICT: {VERDICT}\n\n# {NAME} -- results ({DATE})\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
