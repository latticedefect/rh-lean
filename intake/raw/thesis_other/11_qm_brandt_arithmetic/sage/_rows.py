# _rows.py (2026-09-05): incremental, resumable row log for receipts.  Tom: "make sure you're saving the rows
# incrementally… so you can pause and restart and it doesn't print at the end."
# Usage in a .sage receipt:
#     load("_rows.py")                       # or: from _rows import RowLog (sage -python)
#     log = RowLog(os.path.join(OUT, "NN_name.rows.jsonl"))
#     for key in keys:
#         if log.done(key): continue         # resume: skip rows already on disk
#         row = compute(key)
#         log.add(key, row)                  # append + flush + print immediately
#     log.finish()                           # optional: also write NN_name.json from the accumulated rows
# Each line of the .jsonl is {"key": ..., "row": ...}; keys are JSON-serialisable (int/str/list).
import json, os

class RowLog:
    def __init__(self, path, echo=True):
        self.path = path; self.echo = echo; self.rows = {}
        if os.path.exists(path):
            with open(path) as fh:
                for line in fh:
                    line = line.strip()
                    if not line: continue
                    try:
                        d = json.loads(line); self.rows[json.dumps(d["key"])] = d["row"]
                    except Exception:
                        pass
            if echo: print("[RowLog] resumed %d rows from %s" % (len(self.rows), os.path.basename(path)))
        self.fh = open(path, "a")
    def done(self, key): return json.dumps(key) in self.rows
    def add(self, key, row):
        self.rows[json.dumps(key)] = row
        self.fh.write(json.dumps({"key": key, "row": row}, default=str) + "\n"); self.fh.flush(); os.fsync(self.fh.fileno())
        if self.echo: print("[row] %s -> %s" % (key, json.dumps(row, default=str)[:160]))
    def finish(self, json_path=None):
        self.fh.close()
        if json_path:
            with open(json_path, "w") as fh: json.dump({"rows": [{"key": json.loads(k), "row": v} for k, v in self.rows.items()]}, fh, indent=1, default=str)
        return self.rows
