# compute/sage/ward_identity.sage -- driver for the Ward-identity experiment (run 2026-10-26, hints register C2 / H22).
# Usage (from the repository root, Sage on PATH):   sage compute/sage/ward_identity.sage [stage ...]     (stages: build parts verdict; default all)
# STATUS: this driver was written when the run was PACKAGED, from the agent's logs and RESULTS.md; it has been read through but NEVER EXECUTED.
# The original run (an Opus agent, in a scratch folder outside this repository, by hand, script by script) is what the receipt records; it was
# packaged without being rerun. The four part scripts, compute/sage/ward_identity/part{A,B,D,E}.sage, are byte-identical to the scratch copies
# (sha256 in the receipt's RUN.md). They read and write next to themselves and partA/partB/partE load the level caches level_<p>.npz from a
# hard-coded scratch path (`HG = ...exp_hecke_generator/`); this driver therefore runs them in a TEMPORARY COPY, rewrites that one line in the copy
# to point at the copy, and builds the caches there with compute/sage/hecke_generator/build_level.sage (the same script and arguments the
# hecke_generator receipt used). The committed scripts stay untouched. Sage may write ward_identity.sage.py beside this file: delete it.
# A rerun is a new dated folder; the old one stays.
#
# ---- PROPOSAL (written before the run, 2026-10-26 08:09 EDT; the full text is receipts/2026-10-26_ward_identity/proposal.md) ----
QUESTION   = ("Are the three photon-line subtractions one identity of Dirichlet series (hints register C2 / H22 / H23; LIVE_PROOF 0.4 item 2, 7.5, 7.9): "
              "(a) Ward centering on the Brandt tower (PhotonWardCentering: the photon eigenvalue subtracted at T_1), (b) the Grassmann counterterm "
              "R_P(s) = prod_{l<=P}(1 - l^-s) exp(li(P^{1-s})) (WardGrassmann), (c) the photon renormalisation of the levels (PhotonRenorm, E = heckePoly 0 2 * heckePoly 1 3), "
              "checked exactly at p = 167, 1013, 5003 on the Brandt photon line Euler factor by Euler factor, on a cusp eigenform as control, on the CM(-108) row, "
              "and the Grassmann counterterm symbolically and to 60 digits?")
HYPOTHESIS = ("The record's: the local factors of (a), (b), (c) agree prime by prime for every l not dividing 6p, up to the counterterm's archimedean piece, "
              "so 'three coats' is an identity and the mass shift mu = -3 is its local form. Expected from reading before the run: the photon line is "
              "zeta(s)zeta(s-1)(1 - p^{1-s}) (not times E); Ward centering is additive and kills the whole photon line (C(1) = 0, not an Euler product); "
              "the pole at s = 1 is cancelled on the Brandt line by the level factor; the only exact link is (I) 1 - P^{1-s} = -(s-1) d/ds K_{log P}(s).")
REFUTES    = ("A prime l not dividing 6p where the three local factors differ in exact arithmetic, or agreement only after a non-multiplicative correction. "
              "Identity (I) is refuted by any mismatch beyond 1e-40 at the listed s (it is a tautology of the definitions once d/ds K is computed, to be said plainly).")
NODES      = []   # none registered (PhotonRenorm, WardGrassmann, Corner are unit 4/5 intake)
#
# ---- PARAMETERS AND PRECISION (the whole run) ----
LEVELS = [(167, 8, 47), (1013, 4, 47), (5003, 8, 43)]      # (p, NCPU, QMAX) for build_level.sage (Brandt matrices exact integers, Sage BrandtModule)
PARTA_NMAX = {167: 10000, 1013: 2000, 5003: 2000}          # partA.sage second argument (5003: the 819 43-smooth n <= 2000, by recursion)
PRECISION = "exact integers / exact number fields (Sage) for parts A, B, E; mpmath 60 digits and symbolic Sage for part D"
ABS_INPUTS = "none read from outside this repository by the part scripts after the one rewritten line; build_level.sage is compute/sage/hecke_generator/build_level.sage"
# ---------------------------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform, shutil, tempfile
NAME = "ward_identity"
DATE = datetime.date.today().isoformat()
HERE = os.path.dirname(os.path.abspath(__file__))
SCR = os.path.join(HERE, "ward_identity")                   # the agent's part scripts, unchanged
BUILD = os.path.join(HERE, "hecke_generator", "build_level.sage")
OUT = os.path.abspath(os.path.join("compute", "receipts", DATE + "_" + NAME))
os.makedirs(OUT, exist_ok=True)
WORK = tempfile.mkdtemp(prefix="ward_identity_")
for f in os.listdir(SCR):
    if f.endswith(".sage"): shutil.copy(os.path.join(SCR, f), WORK)
shutil.copy(BUILD, WORK)
for f in ("partA.sage", "partB.sage", "partE.sage"):         # the one line that points at the level caches
    src = open(os.path.join(WORK, f)).read().split("\n")
    src = ["HG = " + repr(WORK + "/") if l.startswith("HG = ") else l for l in src]
    open(os.path.join(WORK, f), "w").write("\n".join(src))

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

def run(cmd):
    commands.append(" ".join(cmd))
    print("\n" + "=" * 80 + "\n== " + commands[-1] + "\n" + "=" * 80, flush=True)
    t = time.time()
    r = subprocess.run(cmd, cwd=WORK, capture_output=True, text=True)
    print(r.stdout, end=""); print(r.stderr, end="")
    print("[" + cmd[1] + ": exit " + str(r.returncode) + ", " + str(int(time.time() - t)) + " s]", flush=True)
    if r.returncode != 0: raise SystemExit(commands[-1] + " failed (exit " + str(r.returncode) + "); stop, do not fix forward")

want = sys.argv[1:] or ["build", "parts", "verdict"]
PS = [p for p, _, _ in LEVELS]
if "build" in want:        # level_<p>.npz: B_q for primes q <= QMAX, W, u, CM cells  (about 18 s, 1.5 min, 5 min)
    for p, ncpu, qmax in LEVELS:
        run(["sage", "build_level.sage", str(p), str(ncpu), str(qmax)])
if "parts" in want:        # A: photon line / (a) as an operation; B: centerings on a cusp eigenform, CM row; D: Grassmann counterterm, identity (I), poles; E: CM row at 5003
    for p in PS:
        run(["sage", "partA.sage", str(p), str(PARTA_NMAX[p])])
    for p in PS:
        run(["sage", "partB.sage", str(p)])
    run(["sage", "partD.sage"])
    run(["sage", "partE.sage", "5003"])
for f in sorted(os.listdir(WORK)):                            # outputs: json under 2 MB into the receipt, larger ones listed
    if f.endswith(".json") and f.startswith("part"):
        if os.path.getsize(os.path.join(WORK, f)) < 2000000: shutil.copy(os.path.join(WORK, f), OUT)

# ---- verdict, set from the measurement by this rule, never by hand afterwards ----
# NEGATIVE (the register's hypothesis 'the three local factors agree prime by prime' refuted) if, in exact arithmetic,
#   (1) the photon line is zeta(s)zeta(s-1)(1 - p^{1-s}) at every level (candidate alpha agrees at all tested n) and zeta(s)zeta(s-1)E fails (candidate gamma first fails at some n);
#   (2) Ward centering has no constant term and is not multiplicative: C(1) = 0 and C(6) != C(2)C(3) (partA at 167, 1013);
#   (3) the Ward-centred CM row does not equal 6 b(n) on the window (partE, 5003);
#   and the one identity (I) holds to < 1e-40 at all listed s and levels (partD, worst relative error).
# POSITIVE if C(6) == C(2)C(3) and gamma agrees at every tested n; otherwise INCONCLUSIVE.
results = {}
VERDICT = "inconclusive"
try:
    A = {p: json.load(open(os.path.join(OUT, "partA_" + str(p) + ".json"))) for p in PS}
    Bq = json.load(open(os.path.join(OUT, "partE_5003.json")))
    D = json.load(open(os.path.join(OUT, "partD.json")))
    ff = {p: A[p]["first failing n (None = all tested n agree)"] for p in PS}
    alpha_ok = all(ff[p]["alpha zeta zeta(s-1)(1-p^{1-s})"] is None for p in PS)
    gamma_first = {p: ff[p]["gamma zeta zeta(s-1) E"] for p in PS}
    cc = {p: (A[p]["C(1) == 0"], A[p]["C(6) == C(2)C(3) ?"]) for p in (167, 1013)}
    row_ok = Bq["Ward-centred row G0 - w_ph sigma1 == 6b at any tested n"]
    idI = float(D["worst relative errors"]["identity (I)"])
    results["photon line = zeta zeta(s-1)(1 - p^{1-s}) at all tested n (167, 1013, 5003)"] = alpha_ok
    results["zeta zeta(s-1) E: first failing n"] = gamma_first
    results["Ward centering C(1) == 0 ; C(6) == C(2)C(3)  (167, 1013)"] = cc
    results["Ward-centred CM row equals 6b on the window (5003)"] = row_ok
    results["identity (I): worst relative error (3 levels, 6 s values, 60 digits)"] = idI
    if (alpha_ok and all(v is not None for v in gamma_first.values()) and all(c[0] and not c[1] for c in cc.values()) and not row_ok and idI < 1e-40):
        VERDICT = "negative"
    elif all(v is None for v in gamma_first.values()) and all(c[1] for c in cc.values()):
        VERDICT = "positive"
except Exception as e:
    print("verdict rule could not be evaluated:", repr(e))
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write("# " + NAME + " -- " + DATE + "\n\n## Proposal\n- QUESTION: " + QUESTION + "\n- HYPOTHESIS: " + HYPOTHESIS + "\n- REFUTES: " + REFUTES + "\n"
            "- NODES: (none)\n\n## Run\n- command: `sage " + " ".join(sys.argv) + "`\n- stages: " + ", ".join(want) + "\n- script commands:\n" +
            "".join("  - `" + c + "`\n" for c in commands) + "- sage: " + version() + "\n- machine: " + platform.platform() + "\n- repo commit: " + commit + "\n"
            "- parameters: LEVELS=" + str(LEVELS) + ", PARTA_NMAX=" + str(PARTA_NMAX) + "\n- precision: " + PRECISION + "\n- external inputs: " + ABS_INPUTS + "\n"
            "- wall time: " + ("%.1f" % (time.time() - t0)) + " s\n- log: log.txt\n")
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write("VERDICT: " + VERDICT + "\n\n# " + NAME + " -- results (" + DATE + ")\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write("| " + k + " | " + str(v) + " |\n")
print("receipt written to " + OUT + " (verdict: " + VERDICT + ")")
