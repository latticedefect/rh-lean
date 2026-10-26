# compute/sage/dual_remainder.py — driver for the dual-remainder experiment (2026-10-25). NOT a .sage script: plain Python 3
# (mpmath, numpy, and FLINT/arb ball arithmetic through Sage's Python), run as
#     sage -python compute/sage/dual_remainder.py [stage ...]        (from the repository root; stages below, default = all)
# It calls the Opus agent's scripts, copied UNCHANGED into compute/sage/dual_remainder/ (dr_*.py), in the order of the original run,
# each with its working directory = the new receipt folder, and writes RUN.md / log.txt / RESULTS.md in the template's form.
# STATUS: this driver was written when the run was PACKAGED, from the logs and RESULTS.md; it has been syntax-checked only and
# has never been executed. The original run happened in a scratch folder, was packaged without being rerun, and its command lines
# were not recorded; the ones below are reconstructed (see receipts/2026-10-25_dual_remainder/RUN.md). A rerun is a new dated folder.
#
# ---- PROPOSAL (written before the run, 2026-10-25; the full text is receipts/2026-10-25_dual_remainder/proposal.md) ----
QUESTION   = ("Is the dual remainder R_level of the eta level's own explicit formula (level_explicit section B: second comb copy and Gamma-shift), "
              "as a window form on the thesis (M = 6) and cosine (M = 16) spans at p = 5003 (N = 46), positive semidefinite, so that the level's "
              "full window form Q_level = Q_eta + R_level has kappa = 0 (LIVE_PROOF 7.13 last paragraph / 7.14 'The one connection not established', dual-side form)?")
HYPOTHESIS = ("The dual remainder's contribution is the conductor shift plus a remainder positive on every window, uniformly in the level: "
              "kappa(R_level) = 0 and lambda_min(R_level) >= 0, inertia(Q_level) = inertia(Q_eta) = (M, 0, 0), kappa(Q_level) = 0, ||R_level|| bounded in p.")
REFUTES    = ("Refuted as stated (NEG) if at any N, on either span, lambda_min(R_level) < 0 beyond the error bar (kappa(R_level) >= 1), in particular "
              "if kappa(Q_level) >= 1; one level refutes 'uniformly in p'. Consistent (not proved) if R_level is PSD at all three levels. "
              "TEST if the two evaluations disagree beyond their error bars or the binned dual cannot be converged.")
NODES      = []   # none: the kappa route is not a registered node (dag/plans/2026-10-25_kappa_to_rh_assessment.md section 4 item 1)
# Pairing correction, stated in the proposal before the run: at centre 1/2 the window formula is bilinear,
#   Q_level(g_k, g_l) = sum over ALL zeros rho of Lambda_S of  ghat_k(gamma_rho) ghat_l(gamma_rho),  gamma_rho = -i(rho - 1/2);
# in sesquilinear form the partner of rho is rho* = 1 - conj(rho) (reflection across Re s = 1/2), NOT the functional-equation partner
# 2 - conj(rho) (that one maps Z(Lambda_S) to Z(Lambda_D) and does not enter). A conjugate pair on Re s = 1/2 adds 2 v v^T (v real, PSD);
# a pair at beta != 1/2 adds 2(a a^T - b b^T), v = a + i b (signature (1,1)), of size about e^{|beta - 1/2| L/2} * (decay of ghat).
#
# ---- PARAMETERS AND PRECISION (the whole run) ----
P = 5003                      # level; N = P // 108 = 46, N0 = 47, D = -108, eta row (p = 20021, 50021: dual-free pieces only, see below)
MF2, MLEVELS = 19, "17,18,19" # fine grid 2^19; comb_D^rem binned at 2^17, 2^18, 2^19 (Delta = L/M, L = log N)
PREC_BITS = 400               # arb ball precision for the formal log of 1 + R (PREC of dr_forms.py)
BG_BITS = 350                 # fixed-point bits for the exact integer correlations (read off RESULTS.md section 2: 'fixed point, 350 bits')
FARZEROS = [(5, 20, 1200, None), (15, 32, 3500, "0.1 1199.95"), (20, 32, 1200, None)]   # (Re w lo, Re w hi, Im max, extra args H [Y0])
CHECK5 = dict(X=5, TAUMAX=3500)   # contour shift to Re w = X; |ghat|^2 at TAUMAX is 3e-24
SPANS = "thesis (M = 6) and cosine (M = 16) of joint_weil's basis; beta(w) = S((L/2-|w|)/delta), delta = min(L/4, 1/4); inertia tolerance 10x error bar"
ABS_INPUTS = ["/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz  (OUTSIDE this repo; sha256 not recorded)",
              "intake/raw/research/sage_2026-10-24/{forward_zeros/zeros_<p>.json, level_explicit/dual_<p>.json, joint_weil/lfun_zeros.json, pontryagin_index/mp_window_<N>.json}"]
# The dr_*.py scripts hard-code those absolute paths (copied unchanged); a rerun on another machine edits the copies, not this line.
# ---------------------------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, shutil

NAME = os.path.splitext(os.path.basename(__file__))[0]            # dual_remainder
DATE = datetime.date.today().isoformat()
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "dual_remainder")                         # the agent's scripts, unchanged
OUT = os.path.abspath(os.path.join("compute", "receipts", f"{DATE}_{NAME}"))
PRIOR = os.path.abspath(os.path.join("compute", "receipts", "2026-10-25_dual_remainder", "quarantined"))   # void-run forms files (dual-free pieces valid)
os.makedirs(OUT, exist_ok=True)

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

def run(script, *args, stdout_to=None):
    """Run one of the agent's scripts under Sage's Python with cwd = OUT; log header + output."""
    cmd = ["sage", "-python", os.path.join(SCR, script)] + [str(a) for a in args]
    commands.append(" ".join(["sage -python", "dual_remainder/" + script] + [str(a) for a in args]))
    print("\n" + "=" * 80 + "\n== " + commands[-1] + "\n" + "=" * 80, flush=True)
    t = time.time()
    r = subprocess.run(cmd, cwd=OUT, capture_output=True, text=True)
    print(r.stdout, end=""); print(r.stderr, end="")
    if stdout_to: open(os.path.join(OUT, stdout_to), "w").write(r.stdout)
    print(f"[{script}: exit {r.returncode}, {time.time()-t:.0f} s]", flush=True)
    if r.returncode != 0: raise SystemExit(f"{script} failed (exit {r.returncode}); stop, do not fix forward")

STAGES = ["validate", "forms", "farzeros", "zeroside", "check5", "analyse", "strip", "weights"]
want = sys.argv[1:] or STAGES
FORMS = f"forms_{P}_{MF2}.json"
ALLZ = f"farzeros_{P}_all.json"

if "validate" in want:       # synthetic dual with known zeros: binned arb pipeline vs exact comb vs contour shift (defaults N=46, a=1.2, MF2=17)
    run("dr_test.py")
if "forms" in want:          # Q_eta, Gamma_corr, comb_D^rem at three binnings (arb log of 1 + R), strip/L(eta) zero sides -> forms_5003_19.json
    run("dr_forms.py", P, MF2, PREC_BITS, MLEVELS, BG_BITS)
if "farzeros" in want:       # zeros of P_D (= zeros of Lambda_S at s = 2 - w) by phase winding + Newton -> farzeros_5003_<lo>_<hi>_<T>[_from<Y0>].json
    for lo, hi, T, extra in FARZEROS:
        run("dr_farzeros.py", P, lo, hi, T, *(extra.split() if extra else []))
    # Merge step: done inline in the original run (no script was saved); this is a reconstruction of farzeros_5003_all.json.
    parts = [f for f in sorted(os.listdir(OUT)) if f.startswith(f"farzeros_{P}_") and f.endswith(".json") and "_all" not in f]
    zs = []
    for f in parts:
        zs += json.load(open(os.path.join(OUT, f)))["zeros"]
    zs.sort(key=lambda z: z["w_im"])
    json.dump({"p": P, "sources": parts, "zeros": zs}, open(os.path.join(OUT, ALLZ), "w"), indent=1)
    print(f"merged {len(zs)} zeros of P_D into {ALLZ}")
if "zeroside" in want:       # zero-side matrices for the first far-zero list and for the merged list -> zeroside_5003_<list>.json
    run("dr_zeroside.py", P, f"farzeros_{P}_5_20_1200.json")
    run("dr_zeroside.py", P, ALLZ)
if "check5" in want:         # independent contour-shift evaluation of comb_D^rem -> check5_5003.json
    run("dr_check5.py", FORMS, ALLZ, CHECK5["X"], CHECK5["TAUMAX"])
if "analyse" in want:        # spectra, inertia, mirror overlaps -> analyse_5003_19.txt, summary_5003.json
    run("dr_analyse.py", FORMS, f"zeroside_{P}_{ALLZ}", stdout_to=f"analyse_{P}_{MF2}.txt")
if "strip" in want:          # dual-free strip-zero part, all three levels (forms files of 20021 / 50021 are taken from the quarantined void run)
    run("dr_strip.py", FORMS, os.path.join(PRIOR, "forms_20021_19.json"), os.path.join(PRIOR, "forms_50021_19.json"), stdout_to="strip.txt")
if "weights" in want:        # single-zero weights and truncation profile
    run("dr_zweights.py", FORMS, f"zeroside_{P}_{ALLZ}", stdout_to="zero_weights.txt")
    run("dr_profile.py", FORMS, stdout_to="profile.txt")
# Not run by default, documented: the corrected comb_D^rem at p = 20021 did not converge (window coefficients 2e132, 3e141, 3e164 at 2^15..2^17):
#   sage -python compute/sage/dual_remainder/dr_forms.py 20021 17 640 15,16,17     (needs ~1000-bit arithmetic and M >> 2^19)

# ---- results: the verdict is set from the measurement (summary_5003.json: per-eigenvalue inertia of Q_level on each span) ----
results = {}
VERDICT = "inconclusive"
sp = os.path.join(OUT, f"summary_{P}.json")
if os.path.exists(sp):
    S = json.load(open(sp))
    for span, d in S["spans"].items():
        results[f"{span}: inertia Q_level (n+,n0,n-)"] = d.get("inertia_Q_pe")
        results[f"{span}: inertia R_level (n+,n0,n-)"] = d.get("inertia_R_pe")
        results[f"{span}: lambda_min Q_level"] = d["forms"]["Q_level (ii)"]["lam_min"]
        results[f"{span}: lambda_min R_level"] = d["forms"]["R_level (ii)"]["lam_min"]
    if any(d.get("inertia_Q_pe", [0, 0, 0])[2] >= 1 for d in S["spans"].values()):
        VERDICT = "negative"          # kappa(Q_level) >= 1 on some span: refuted as stated
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
vers = {}
for m in ("numpy", "mpmath"):
    try: vers[m] = __import__(m).__version__
    except Exception as e: vers[m] = f"? ({e})"
sagev = subprocess.run(["sage", "--version"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python {sys.argv[0]} {' '.join(sys.argv[1:])}`\n"
            f"- stages: {', '.join(want)}\n- script commands:\n" + "".join(f"  - `{c}`\n" for c in commands) +
            f"- sage: {sagev}; numpy/mpmath under sage -python: {json.dumps(vers)}\n- machine: {platform.platform()}\n- repo commit: {commit}\n"
            f"- parameters: P={P}, MF2={MF2}, MLEVELS={MLEVELS}, PREC_BITS={PREC_BITS}, BG_BITS={BG_BITS}, FARZEROS={FARZEROS}, CHECK5={CHECK5}\n"
            f"- spans/tolerance: {SPANS}\n- external inputs: {ABS_INPUTS}\n- wall time: {time.time()-t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"VERDICT: {VERDICT}\n\n# {NAME} — results ({DATE})\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
