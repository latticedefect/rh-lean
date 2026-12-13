"""Remove from TieOut.lean the theorems that do not compile from their printed text (and every theorem citing one), until the
file compiles. The removed names go to TieOut.pruned.txt with the first error. Usage (repository root):
python3 -I intake/raw/plans_2026-12-13/rh_tie_out/prune_source.py"""
import os, re, subprocess
D = "intake/raw/plans_2026-12-13/rh_tie_out"; O = ".lake/rh_tie_out_scratch"
src = f"{D}/TieOut.lean"
pruned = []
for it in range(10):
    text = open(src, encoding="utf-8").read()
    lines = text.split("\n")
    # blocks: a docstring line `/-- ` followed by `theorem NAME`
    starts = [i for i, l in enumerate(lines) if l.startswith("/-- ") and i + 1 < len(lines) and (lines[i + 1].startswith("theorem ") or "-/" not in l)]
    blocks = []
    for k, a in enumerate(starts):
        z = starts[k + 1] if k + 1 < len(starts) else len(lines)
        t = next((j for j in range(a, z) if lines[j].startswith("theorem ")), None)
        if t is None: continue
        blocks.append((a, z, lines[t].split()[1]))
    r = subprocess.run(["lake", "env", "sh", "-c", f"LEAN_PATH={os.getcwd()}/{O}:$LEAN_PATH lean -DautoImplicit=false {src}"], capture_output=True, text=True)
    errs = {}
    for m in re.finditer(r"TieOut\.lean:(\d+):\d+: error[^\n]*", r.stdout + r.stderr):
        ln = int(m.group(1)) - 1
        for a, z, n in blocks:
            if a <= ln < z: errs.setdefault(n, m.group(0).split("error", 1)[1][:160])
    if not errs:
        print(f"clean after {it} rounds; {len(pruned)} removed; {len(blocks)} theorems")
        break
    bad = set(errs)
    # every theorem citing a removed one goes too
    changed = True
    while changed:
        changed = False
        for a, z, n in blocks:
            if n in bad: continue
            body = "\n".join(lines[a:z])
            if any(re.search(r"(?<![\w.])" + re.escape(b) + r"(?![\w.'])", body.split(":= by", 1)[-1]) for b in bad):
                bad.add(n); errs.setdefault(n, " cites a removed theorem"); changed = True
    keep = []; cur = 0
    for a, z, n in blocks:
        keep.extend(lines[cur:a])
        if n in bad: pruned.append((n, errs[n]))
        else: keep.extend(lines[a:z])
        cur = z
    keep.extend(lines[cur:])
    open(src, "w", encoding="utf-8").write("\n".join(keep))
    print(f"round {it}: removed {len(bad)}")
open(f"{D}/TieOut.pruned.txt", "w", encoding="utf-8").write(
    "# tie-outs kernel-checked in the run (built.jsonl) whose printed statement does not compile back from text; not filed\n"
    + "\n".join(f"{n}\t{e.strip()}" for n, e in pruned) + "\n")
