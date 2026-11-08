import os, sys, hashlib, subprocess, re, json
REPO = "/Users/tomblackburn/Developer/rh-lean"
SCR = "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad"
DEST = os.path.join(REPO, "intake/raw/scratch_2026-11-07b")
EXT = {".lean", ".py", ".sh", ".md", ".json", ".txt", ".tex", ".tsv", ".sage", ".template", ".js", ".list", ".ext"}
SKIPDIR = {"build", "run", "log", "out", "src", ".lake", "__pycache__"}
SECRET = re.compile(r"(?i)(bearer\s+[A-Za-z0-9\-_\.=]{20,}|ghp_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-[A-Za-z0-9]{20,}|xox[bpa]-[A-Za-z0-9-]{10,}|(api[_-]?key|access[_-]?token|refresh[_-]?token|client[_-]?secret)\s*[\"':=]+\s*[\"']?[A-Za-z0-9\-_\.]{16,})")
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""): h.update(b)
    return h.hexdigest()
known = set()
for root, dirs, files in os.walk(os.path.join(REPO, "intake")):
    for fn in files: known.add(sha(os.path.join(root, fn)))
cands = []
# 1. session scratchpad
for root, dirs, files in os.walk(SCR):
    dirs[:] = [d for d in dirs if d not in SKIPDIR]
    for fn in files:
        p = os.path.join(root, fn); rel = os.path.relpath(p, SCR)
        cands.append((p, os.path.join("session_92ee3691", rel)))
# 2. untracked work_* sources
out = subprocess.run(["git", "-C", REPO, "ls-files", "--others", "--exclude-standard"], capture_output=True, text=True).stdout.split("\n")
for rel in out:
    if not rel.startswith("work_"): continue
    parts = rel.split("/")
    if any(x in SKIPDIR for x in parts[:-1]): continue
    cands.append((os.path.join(REPO, rel), rel))
keep, skipped_ext, dup, secret = [], 0, 0, []
for src, dst in cands:
    base = os.path.basename(src)
    ext = os.path.splitext(base)[1]
    if base.endswith(".sage.py"): ext = ".py"
    if ext not in EXT: skipped_ext += 1; continue
    h = sha(src)
    if h in known: dup += 1; continue
    try: txt = open(src, encoding="utf-8", errors="replace").read()
    except Exception: txt = ""
    m = SECRET.search(txt)
    if m: secret.append((src, m.group(0)[:60])); continue
    if dst in ('work_scan/sealed.tsv', 'work_unit48/u48_fp.tsv'): continue
    keep.append((src, dst, h, os.path.getsize(src)))
    known.add(h)
print("candidates", len(cands), "kept", len(keep), "skipped by extension", skipped_ext, "duplicates of intake", dup, "secret hits", len(secret))
for s in secret: print("SECRET?", s)
tot = sum(k[3] for k in keep); print("total bytes", tot)
from collections import Counter
print(Counter(d.split("/")[0] for _, d, _, _ in keep).most_common())
big = sorted(keep, key=lambda k: -k[3])[:10]
for b in big: print("big", b[1], b[3])
if len(sys.argv) > 1 and sys.argv[1] == "--copy":
    import shutil
    rows = []
    for src, dst, h, sz in keep:
        d = os.path.join(DEST, dst); os.makedirs(os.path.dirname(d), exist_ok=True)
        shutil.copy2(src, d)
        assert sha(d) == h
        rows.append(f"{dst}\t{sz}\t{h}")
    open(os.path.join(DEST, "FILES.tsv"), "w").write("path\tbytes\tsha256\n" + "\n".join(sorted(rows)) + "\n")
    print("copied", len(rows))
