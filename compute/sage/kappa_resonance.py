# compute/sage/kappa_resonance.py -- driver for the kappa-conservation / primes-as-resonances experiment (run 2026-10-26). NOT a .sage
# script: plain Python 3 that calls Sage (get_zeros.sage) and `sage -python` (mpmath, numpy, scipy, matplotlib), run from the repository root:
#     sage -python compute/sage/kappa_resonance.py [stage ...]        (stages below, default = all)
# It calls the Opus agent's scripts, copied UNCHANGED into compute/sage/kappa_resonance/ (dhc/ = the dh_control instrument, see below), in
# a logical order, and writes RUN.md / log.txt / RESULTS.md in the template's form.
# STATUS: this driver was written when the run was PACKAGED, from the agent's logs, its scripts' argument parsing and its RESULTS.md;
# it has been syntax-checked only and has NEVER been executed. The original run happened in a scratch folder (an Opus agent's
# scratchpad), by hand, script by script, and was packaged without being rerun. The agent did not record its command lines; the ones
# below are RECONSTRUCTED (see receipts/2026-10-26_kappa_resonance/RUN.md). The order here is logical, not chronological.
# The agent's scripts read and write next to themselves (cwd), so the driver runs them in a temporary COPY of compute/sage/kappa_resonance/
# with data/ and logs/ folders and copies the outputs into the receipt folder; the committed scripts stay untouched. A rerun is a new
# dated folder. gate_ef.py reads compute/receipts/2026-10-25_dh_control/zeros_DH.json by an absolute path (in this repository).
#
# ---- PROPOSAL (written before the run, 2026-10-26 ~08:07 local; the full text is receipts/2026-10-26_kappa_resonance/proposal.md) ----
QUESTION   = ("As the window length L grows continuously (L in [0.5, 7.0], step 0.005, fixed-shape 16-cosine spans rescaled with L), where do the "
              "generalized eigenvalues of the pole-free window form Q = arch - comb come closest to zero for zeta (second eigenvalue; the first is "
              "the pole), L(eta) (first eigenvalue) and Davenport-Heilbronn (control; off-line pairs at 85.70 and 114.16)? Are those near-degeneracies "
              "at the resonances L = log(prime power) entering the comb ('primes are resonances', hint H16), does kappa change anywhere "
              "('kappa is conserved ... a zero-energy resonance', H15), and is the single negative square the pole's mirror mode at every L "
              "('it's the photon, perfectly colour balanced', H14)? (hints register C1)")
HYPOTHESIS = ("Tom's reading (LIVE_PROOF 7.12.6): for zeta and L(eta) kappa stays 1 and 0 at every L, and the local minima of the near-zero eigenvalue "
              "sit at L = log(prime power); for DH kappa changes exactly once per off-line pair, through an eigenvalue passing through zero, at an L "
              "consistent with dh_control's reach bracket (85.7 in (3.83, 4.61), 114.16 in (4.61, 5.22)); the negative eigenvector of zeta is the "
              "mirror mode cosh(u/2) at every L.")
REFUTES    = ("Near-degeneracy features (minima of the near-zero eigenvalue, avoided crossings, steepest descents) for zeta / L(eta) no closer to "
              "log(prime powers) than for a comb with the same values at shuffled positions (the true comb not among the 2 closest of 11, 10 seeds) "
              "or than uniform random points; DH's kappa changing outside its instrument's bracket, with no eigenvalue crossing zero, or more than "
              "once per pair; any kappa change for zeta or L(eta) is an instrument error, not evidence. A-priori remark (proposal): kappa changing "
              "only through an eigenvalue crossing zero is automatic for a continuous pencil with positive Gram.")
NODES      = []   # none: the kappa chain is not registered (hints register C1: unit 4 KappaRH, PhotonLevelExplicit)
# Gates, part of the run: explicit formula Q + Pole = sum over zeros of 2 Re ghat ghat at L = 2.5, 4, 6 (gate_ef.py): zeta 2000 zeros <= 8e-17,
# L(eta) 700 zeros <= 1.8e-12, DH <= 7e-10 (span S_T); dps 80 vs 120 at every 20th L (dpscheck.py); the dh_control beta instrument reproduces
# +0.414 / -0.334 as +0.413 / -0.333 (hf_bracket.py via interpolation). The 6-function thesis span was NOT run.
#
# ---- PARAMETERS AND PRECISION (the whole run) ----
SPANS = {"T": "g_k(u) = cos(2 pi k u / L) cos^2(pi u / L), k = 0..15", "0": "g_k(u) = cos(2 pi k u / L), k = 0..15 (untapered)"}
GRID = (0.5, 7.0, 0.005)              # L from, to, step: 1301 points (sweep.py arguments)
DPS = 80                              # mpmath digits of the sweeps; 120 at every 20th L for the check (EVERY = 20, 66 points)
NPROC = 7; NPROC_CHECK = 6
NSEED = 10                            # shuffled combs, random.Random(1001..1010), inside dyadic blocks (sweep.py)
TARGETED = {"85": "85.6993484853776", "114": "114.16334273075698"}        # span centres (omega_c), L in [2, 7] step 0.005, tapers cos2 and none
HF = [("85.69935", "3.8", "4.7", "10"), ("114.16334", "4.5", "5.4", "10")]  # hf_bracket.py: omega_c, L1, L2, number of scan points (dh_control's beta instrument)
PRECISION = "sweeps mpmath 80 digits (120 at 66 L), arch integral Gauss-Legendre 240 nodes; targeted spans float64 closed forms; hf_bracket float64 (dh_control's code)"
ZEROS = "zeta: 2000 zeros, first 400 mpmath zetazero, rest lcalc (to 2515); L(eta) = zeta_{Q(cbrt 2)}/zeta: 700 PARI lfunzeros (to 400); DH: dh_control/zeros_DH.json"
ABS_INPUTS = ["/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-25_dh_control/zeros_DH.json  (in this repo; read by gate_ef.py)"]
# ---------------------------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, shutil, tempfile

NAME = os.path.splitext(os.path.basename(__file__))[0]            # kappa_resonance
DATE = datetime.date.today().isoformat()
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "kappa_resonance")                        # the agent's scripts, unchanged (dhc/ inside)
OUT = os.path.abspath(os.path.join("compute", "receipts", f"{DATE}_{NAME}"))
os.makedirs(OUT, exist_ok=True)
WORK = tempfile.mkdtemp(prefix="kappa_resonance_")                 # temporary copy of the scripts; outputs land here, then are copied to OUT
shutil.copytree(SCR, WORK, dirs_exist_ok=True)
os.makedirs(os.path.join(WORK, "data"), exist_ok=True)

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

def run(cmd, cwd=None, stdout_to=None):
    """Run one command (cwd = WORK unless given); log header + output."""
    commands.append(" ".join(cmd) + (f"   [cwd {os.path.relpath(cwd, WORK)}]" if cwd and cwd != WORK else ""))
    print("\n" + "=" * 80 + "\n== " + commands[-1] + "\n" + "=" * 80, flush=True)
    t = time.time()
    r = subprocess.run(cmd, cwd=cwd or WORK, capture_output=True, text=True)
    print(r.stdout, end=""); print(r.stderr, end="")
    if stdout_to: open(os.path.join(WORK, stdout_to), "w").write(r.stdout)
    print(f"[{cmd[1] if len(cmd) > 1 else cmd[0]}: exit {r.returncode}, {time.time()-t:.0f} s]", flush=True)
    if r.returncode != 0: raise SystemExit(f"{commands[-1]} failed (exit {r.returncode}); stop, do not fix forward")

def py(*a, **k): run(["sage", "-python"] + [str(x) for x in a], **k)

STAGES = ["zeros", "gate", "precision", "sweep", "analyse", "controls", "check120", "targeted", "hf", "extras", "figures"]
want = sys.argv[1:] or STAGES
LMIN, LMAX, STEP = (str(x) for x in GRID)

if "zeros" in want:        # zeros for the explicit-formula gate -> data/zeros_gate.json (lcalc zeta, PARI L(eta)); then the first 400 zeta zeros from mpmath
    run(["sage", "get_zeros.sage"])
    py("fix_zeros.py")
if "gate" in want:         # explicit formula Q + Pole against the zero side, L = 2.5, 4, 6, on both spans
    py("gate_ef.py", "T"); py("gate_ef.py", "0")
if "precision" in want:    # dps / quadrature-node comparisons at L = 3 (span, dps, nodes)
    for sp, dps, gln in [("T", 60, 320), ("T", 100, 320), ("T", 100, 240), ("T", 140, 320), ("0", 60, 320), ("0", 100, 320)]:
        py("prec_test.py", sp, dps, gln)
if "sweep" in want:        # the full L-sweep, 27 forms per L, 7 processes (about 18 min per span on a loaded machine)
    for sp in ("T", "0"):
        py("sweep.py", sp, DPS, LMIN, LMAX, STEP, 1, NPROC, f"data/sweep_{sp}.jsonl")
if "analyse" in want:      # kappa tracks, crossings, feature statistics, mirror mode -> data/analysis_<span>.json, crossing_stats.json
    for sp in ("T", "0"): py("analyse.py", sp)
    py("crossing_stats.py")
if "controls" in want:     # kink tests (true comb, shuffled combs, DH)
    for sp in ("T", "0"): py("kinks.py", sp); py("kinks_shuf.py", sp)
    py("kinks_dh.py")
if "check120" in want:     # 120-digit recomputation at every 20th L, compared with the 80-digit sweep
    for sp in ("T", "0"):
        py("sweep.py", sp, 120, LMIN, LMAX, STEP, 20, NPROC_CHECK, f"data/check120_{sp}.jsonl", "zeta,eta,DH")
    py("dpscheck.py")
if "targeted" in want:     # DH on spans centred on the off-line heights, closed-form float64
    for key, oc in TARGETED.items():
        for tp in ("cos2", "none"):
            py("targeted.py", oc, tp, 2, 7, STEP, f"data/targeted_{key}_{tp}.jsonl")
    py("targeted_analyse.py"); py("targeted_split.py")
if "hf" in want:           # dh_control's own beta instrument (copy in dhc/), fine in L, to place its reach threshold
    for oc, l1, l2, ns in HF:
        py("hf_bracket.py", oc, l1, l2, ns, cwd=os.path.join(WORK, "dhc"))
if "extras" in want:       # sharp avoided crossings, local maxima
    py("sharp_ac.py"); py("sharp_list.py"); py("maxima.py")
if "figures" in want:      # four figures and tables.md
    py("plots.py"); py("tables.py")

# copy outputs: files under 2 MB into OUT, larger ones stay in WORK and are listed with sha256
big = []
os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
for sub, dst in (("data", os.path.join(OUT, "data")), (".", OUT)):
    d = os.path.join(WORK, sub)
    for f in sorted(os.listdir(d)):
        src = os.path.join(d, f)
        if not os.path.isfile(src) or os.path.exists(os.path.join(SCR, sub, f)): continue
        if not (f.endswith((".json", ".jsonl", ".png", ".md"))): continue
        if os.path.getsize(src) < 2_000_000: shutil.copy(src, dst)
        else: big.append((f, os.path.getsize(src), subprocess.run(["shasum", "-a", "256", src], capture_output=True, text=True).stdout.split()[0]))

# ---- results: the verdict is set from the measurement (rules below), never by hand afterwards ----
# Resonance half (pre-registered, proposal.md 'What refutes it'): for the true zeta comb, type-A features (interior minima of lambda_2, L in [1, 3.6]):
#   NEGATIVE if on BOTH spans the median distance to the nearest log(prime power) is >= the uniform-points null AND the true comb is not among the
#   2 closest of the 11 combs (true + 10 shuffled); POSITIVE if on both spans it is below the null AND among the 2 closest; otherwise INCONCLUSIVE.
# Conservation half: CONSISTENT if kappa is constant on both spans (zeta 1; W = Q + Pole, Q on M0-perp, L(eta), DH 0) and DH on each targeted span changes
#   kappa exactly once (0 -> 1); otherwise NOT CONSISTENT (an instrument alarm to trace, not evidence).
results = {}
VERDICT = "inconclusive"; CONSERVATION = "not evaluated"
try:
    flags = []
    for sp in ("T", "0"):
        A = json.load(open(os.path.join(OUT, "data", f"analysis_{sp}.json")))
        null = A["null"]["median_d_primepow_uniform"]
        st = A["stats"]["zeta"]["A"]
        sh = [A["stats"][f"zeta_shuf{i}"]["A"]["median_d_primepow"] for i in range(1, 11) if A["stats"][f"zeta_shuf{i}"]["A"].get("n", 0) > 0]
        rank = 1 + sum(m < st["median_d_primepow"] for m in sh)
        results[f"span {sp}: zeta type A, true comb: n, median d to log p^k"] = f"{st['n']}, {st['median_d_primepow']:.4f}"
        results[f"span {sp}: uniform-points null median d"] = f"{null:.4f}"
        results[f"span {sp}: rank of the true comb among 11 (1 = closest)"] = rank
        flags.append((st["median_d_primepow"] >= null and rank > 2, st["median_d_primepow"] < null and rank <= 2))
        k = A["kappa"]
        results[f"span {sp}: kappa zeta / W / Q on M0perp / eta / DH (min..max)"] = " / ".join(f"{k[x]['min']}..{k[x]['max']}" for x in ("zeta", "W_zeta", "zeta_perpM0", "eta", "DH"))
    if all(a for a, _ in flags): VERDICT = "negative"
    elif all(b for _, b in flags): VERDICT = "positive"
    cons = True
    for sp in ("T", "0"):
        k = json.load(open(os.path.join(OUT, "data", f"analysis_{sp}.json")))["kappa"]
        cons &= (k["zeta"]["min"] == k["zeta"]["max"] == 1) and all(k[x]["min"] == k[x]["max"] == 0 for x in ("W_zeta", "zeta_perpM0", "eta", "DH"))
    tc = json.load(open(os.path.join(OUT, "data", "targeted_crossings.json")))
    for key, v in tc.items():
        d = v["DH"]; cons &= (d["n_changes"] == 1 and d["kappa_first"] == 0 and d["kappa_last"] == 1)
        results[f"targeted {key}: DH kappa changes, first crossing L*"] = f"{d['n_changes']}, {d['changes'][0]['L']:.6f}" if d["changes"] else f"{d['n_changes']}"
    CONSERVATION = "consistent" if cons else "NOT consistent"
except Exception as e:
    print("verdict rule could not be evaluated:", repr(e))
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
vers = {}
for m in ("numpy", "scipy", "mpmath", "matplotlib"):
    r = subprocess.run(["sage", "-python", "-c", f"import {m}; print({m}.__version__)"], capture_output=True, text=True)
    vers[m] = r.stdout.strip() or "?"
sagev = subprocess.run(["sage", "--version"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} -- {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage -python {sys.argv[0]} {' '.join(sys.argv[1:])}`\n"
            f"- stages: {', '.join(want)}\n- script commands:\n" + "".join(f"  - `{c}`\n" for c in commands) +
            f"- sage: {sagev}; packages under sage -python: {json.dumps(vers)}\n- machine: {platform.platform()}\n- repo commit: {commit}\n"
            f"- parameters: SPANS={SPANS}, GRID={GRID}, DPS={DPS}, NSEED={NSEED}, TARGETED={TARGETED}, HF={HF}\n"
            f"- zeros: {ZEROS}\n- precision: {PRECISION}\n- external inputs: {ABS_INPUTS}\n"
            f"- files over 2 MB (not in git): {big}\n- wall time: {time.time()-t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"VERDICT: {VERDICT}\nconservation: {CONSERVATION}\n\n# {NAME} -- results ({DATE})\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT}; conservation: {CONSERVATION})")
