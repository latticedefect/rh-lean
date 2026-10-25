# compute/sage/_template.sage — receipt-writing skeleton for every generator in this folder.
# Usage: sage compute/sage/<name>.sage   (run from the repository root)
import os, sys, time, json, subprocess, datetime, platform
NAME = os.path.splitext(os.path.basename(__file__))[0]
DATE = datetime.date.today().isoformat()
OUT = os.path.join("compute", "receipts", f"{DATE}_{NAME}")
os.makedirs(OUT, exist_ok=True)
t0 = time.time()
params = {}  # every parameter of the run, named
# ---- computation goes here; append measured values to `results` (name -> value) ----
results = {}
# ---- receipts ----
commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
with open(os.path.join(OUT, "RUN.md"), "w") as f:
    f.write(f"# {NAME} — {DATE}\n\n- command: `sage {sys.argv[0]} {' '.join(sys.argv[1:])}`\n- sage: {version()}\n"
            f"- machine: {platform.platform()}\n- repo commit: {commit}\n- parameters: `{json.dumps(params)}`\n"
            f"- wall time: {time.time()-t0:.1f} s\n")
with open(os.path.join(OUT, "results.json"), "w") as f:
    json.dump(results, f, indent=1, default=str)
with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
    f.write(f"# {NAME} — results ({DATE})\n\n| quantity | value |\n|---|---|\n")
    for k, v in results.items():
        f.write(f"| {k} | {v} |\n")
print(f"receipt written to {OUT}")
