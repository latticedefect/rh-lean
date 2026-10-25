# compute/sage/_template.sage — receipt-writing skeleton for every generator in this folder.
# Usage: sage compute/sage/<name>.sage   (run from the repository root)
#
# ---- PROPOSAL (fill in BEFORE running; copied verbatim into the receipt's RUN.md) ----
QUESTION   = "One sentence: what is being measured and why."
HYPOTHESIS = "What we expect, as a checkable statement."
REFUTES    = "What observation would refute the hypothesis."
NODES      = []   # ids from dag/nodes.yaml this run bears on, e.g. ["RH_kappaOne_tower_exists"]
# -----------------------------------------------------------------------------------------
import os, sys, time, json, subprocess, datetime, platform
NAME = os.path.splitext(os.path.basename(__file__))[0]
DATE = datetime.date.today().isoformat()
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(OUT, exist_ok=True)
# every print goes to the terminal AND to log.txt
class _Tee:
    def __init__(self, *s): self.s = s
    def write(self, x):
        for f in self.s: f.write(x); f.flush()
    def flush(self):
        for f in self.s: f.flush()
_log = open(os.path.join(OUT, "log.txt"), "w")
sys.stdout = _Tee(sys.__stdout__, _log); sys.stderr = _Tee(sys.__stderr__, _log)
t0 = time.time()
params = {}  # every parameter of the run, named
# ---- computation goes here; append measured values to `results` (name -> value) ----
results = {}
VERDICT = "inconclusive"   # positive | negative | inconclusive — set from the measurement, never by hand afterwards
# ---- receipts ----
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n## Proposal\n- QUESTION: {QUESTION}\n- HYPOTHESIS: {HYPOTHESIS}\n- REFUTES: {REFUTES}\n"
            f"- NODES: {', '.join(NODES) if NODES else '(none)'}\n\n## Run\n- command: `sage {sys.argv[0]} {' '.join(sys.argv[1:])}`\n"
            f"- sage: {version()}\n- machine: {platform.platform()}\n- repo commit: {commit}\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time()-t0:.1f} s\n- log: log.txt\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump({"verdict": VERDICT, "results": results}, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\nVERDICT: {VERDICT}\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
print(f"receipt written to {OUT} (verdict: {VERDICT})")
