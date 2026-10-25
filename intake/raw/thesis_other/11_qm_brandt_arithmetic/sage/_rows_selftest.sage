# _rows_selftest.sage (2026-09-05): proves the RowLog resumes -- run twice; the second run skips the saved rows.
import os
load("_rows.py")
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out"); os.makedirs(OUT, exist_ok=True)
log = RowLog(os.path.join(OUT, "_rows_selftest.rows.jsonl"))
for p in prime_range(2, 30):
    if log.done(int(p)): continue
    log.add(int(p), {"p": int(p), "trB": int(BrandtModule(int(p)).hecke_matrix(2).trace()) if int(p) > 3 else None})
print("rows now on disk:", len(log.rows))
