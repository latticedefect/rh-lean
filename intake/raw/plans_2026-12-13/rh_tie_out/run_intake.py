"""Run the tie-out on each compiled intake module that holds an equivalence, a door, an open statement or a negation
(read off dag/intake_graph.jsonl), one Lean process per module as scripts/intake_graph.py reads them.

Each run imports the built tie-out (TieOutBuilt, compiled to .lake/rh_tie_out_scratch/), so the statements already proved
from RH seed the closure, and the module; the module's own equivalences extend the closure; its doors, open statements and
negations are read. When the joint import fails (a name declared in both), the module is run without TieOutBuilt (the
closure is then rebuilt from the module's own environment). Output: intake/<module>.jsonl. Modules not compiled in
.lake/intake_build/ are listed in intake/NOT_READ.txt.

Usage (repository root): python3 -I intake/raw/plans_2026-12-13/rh_tie_out/run_intake.py [M1 M2 …]
"""
import json
import os
import subprocess
import sys

D = "intake/raw/plans_2026-12-13/rh_tie_out"
O = ".lake/rh_tie_out_scratch"
OUT = ".lake/intake_build"
EXTRA = {"ym": ".lake/intake_ym", "thesis": ".lake/intake_thesis"}
LIBS = {"Init", "Lean", "Std", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
        "LeanSearchClient", "ImportGraph", "Architect", "P2M", "TieOutMeta", "TieOutBuilt", "Solutions", "Definitions",
        "Certificates", "Checkdecls", "LeanArchitect"}

BODY = '''open Lean Meta

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let libs : List Name := [{libs}]
  let mut st : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := mods[i.toNat]!
    if libs.contains m.getRoot then continue
    if (`Vendor).isPrefixOf m && !(`Vendor.Whole).isPrefixOf m then continue
    if let .thmInfo _ := ci then st := st.push (n, m)
  st := st.qsort (fun a b => a.1.toString < b.1.toString)
  RH.TieOut.tieOut st "{out}" (fun m => m == `{mod})
'''


def tsv_rows():
    rs = []
    for line in open("scripts/intake_modules.tsv", encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        c = line.rstrip("\n").split("\t") + [""] * 7
        if c[0] == "module":
            continue
        rs.append(dict(zip(("module", "source", "search", "root", "aliases", "imports", "spans"), c)))
    return rs


def wanted_sources():
    src = set()
    for l in open("dag/intake_graph.jsonl", encoding="utf-8"):
        if not l.strip():
            continue
        r = json.loads(l)
        c = r["concl"].strip()
        if "↔" in c or r["door"] or r["open"] or c.startswith("¬") or c == "False":
            src.add(r["source"])
            src.update(r.get("also_in", []))
    return src


def run(r, with_built):
    m = r["module"]
    os.makedirs(f"{D}/intake", exist_ok=True)
    out = f"{D}/intake/{m}.jsonl"
    g = f"{O}/I_{m.replace('.', '_')}.lean"
    libs = ", ".join("`" + x for x in sorted(LIBS))
    head = ("import TieOutBuilt\n" if with_built else "import TieOutMeta\n") + f"import {m}\n"
    open(g, "w", encoding="utf-8").write(head + BODY.replace("{libs}", libs).replace("{out}", out).replace("{mod}", m))
    dirs = [os.path.abspath(O), os.path.abspath(OUT)] + ([os.path.abspath(EXTRA[r["search"]])] if r["search"] in EXTRA else [])
    cmd = 'LEAN_PATH="$LEAN_PATH:' + ":".join(dirs) + f'" lean {g}'
    if os.path.exists(out):
        os.remove(out)
    p = subprocess.run(["lake", "env", "sh", "-c", cmd], capture_output=True, text=True)
    ok = p.returncode == 0 and os.path.exists(out)
    return ok, (p.stdout + p.stderr)


# intake files not listed in scripts/intake_modules.tsv, compiled here into .lake/rh_tie_out_scratch/ (their imports are
# built modules): the refutations of the VACUOUS doors, read for clashes with RH
EXTRA_FILES = [("VacuousDoors", "intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.lean")]


def compile_extra(m, src):
    o = f"{O}/{m}.olean"
    if os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(src):
        return True
    p = subprocess.run(["lake", "env", "lean", "-o", o, "-i", f"{O}/{m}.ilean", src], capture_output=True, text=True)
    return p.returncode == 0


def main():
    only = set(sys.argv[1:])
    want = wanted_sources()
    rows = [r for r in tsv_rows() if r["source"] in want and (not only or r["module"] in only)]
    for m, src in EXTRA_FILES:
        if (not only or m in only) and compile_extra(m, src):
            rows.append({"module": m, "source": src, "search": "", "_extra": True})
    not_read = []
    for r in rows:
        m = r["module"]
        o = os.path.join(O if r.get("_extra") else OUT, *m.split(".")) + ".olean"
        if not os.path.exists(o):
            not_read.append(f"{m}\t{r['source']}\tnot compiled in .lake/intake_build/")
            continue
        ok, log = run(r, True)
        how = "with TieOutBuilt"
        if not ok:
            ok, log2 = run(r, False)
            how = "alone (joint import failed: " + next((l for l in log.splitlines() if "error" in l), "?")[:160] + ")"
            log = log2
        if ok:
            print(f"read     {m} {how}: " + next((l for l in log.splitlines() if "tieOut:" in l), "").strip(), flush=True)
        else:
            first = next((l for l in log.splitlines() if "error" in l), "").strip()
            not_read.append(f"{m}\t{r['source']}\trun failed: {first[:200]}")
            print(f"FAILED   {m}: {first[:200]}", flush=True)
    if not only:
        open(f"{D}/intake/NOT_READ.txt", "w", encoding="utf-8").write(
            "# intake modules with an equivalence, door, open statement or negation that the tie-out did not read\n"
            + "\n".join(not_read) + "\n")
    print(f"{len(rows) - len(not_read)} of {len(rows)} intake modules read; {len(not_read)} not read")


main()
