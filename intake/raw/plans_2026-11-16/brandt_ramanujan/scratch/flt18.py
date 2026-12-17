import os, re, sys, collections
root = sys.argv[1]; names = [l.strip() for l in open(sys.argv[2]) if l.strip()]
sol = os.path.join(root, "P2M/Sol"); thm = os.path.join(root, "Theorems")
imp = re.compile(r"^import\s+(\S+)", re.M)
deps = {}      # theorem name -> theorem names its solution imports
missing = []
for f in os.listdir(sol):
    if not f.startswith("S_") or not f.endswith(".lean"): continue
    name = f[2:-5]; p = os.path.join(sol, f)
    try: txt = open(p, encoding="utf-8").read()
    except FileNotFoundError: missing.append(name); continue
    deps[name] = [m[len("Theorems.Thm_"):] for m in imp.findall(txt) if m.startswith("Theorems.Thm_")]
# cone of fermat_last_theorem
cone, todo = set(), ["fermat_last_theorem"]
while todo:
    n = todo.pop()
    if n in cone: continue
    cone.add(n); todo += deps.get(n, [])
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern)\b")
print(f"solutions read: {len(deps)}, unreadable: {len(missing)}, FLT proof cone: {len(cone)} theorems")
for n in names:
    t = os.path.exists(os.path.join(thm, f"Thm_{n}.lean")); s = os.path.join(sol, f"S_{n}.lean")
    flags = ""
    if os.path.exists(s):
        body = re.sub(r"--.*|/-.*?-/", "", open(s, encoding="utf-8").read(), flags=re.S)
        flags = ",".join(sorted(set(bad.findall(body)))) or "clean"
    print(f"{'yes' if n in cone else 'NO ':3}  stmt={'y' if t else 'n'}  proof={'y' if os.path.exists(s) else 'n'}  scan={flags:10}  {n}")

# sub-cone needed by the 18, and a scan of every solution in it
sub, todo = set(), list(names)
while todo:
    n = todo.pop()
    if n in sub: continue
    sub.add(n); todo += deps.get(n, [])
hits = collections.Counter()
for n in sub:
    p = os.path.join(sol, f"S_{n}.lean")
    if os.path.exists(p):
        body = re.sub(r"--.*|/-.*?-/", "", open(p, encoding="utf-8").read(), flags=re.S)
        for w in set(bad.findall(body)): hits[w] += 1
print(f"\nthe 18 need {len(sub)} of the FLT project's {len(deps)} proved theorems")
print("forbidden words in that sub-cone's proofs:", dict(hits) or "none")
