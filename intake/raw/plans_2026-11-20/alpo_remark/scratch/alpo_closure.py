# Static import graph of the alpo.ge tree (reads files as text; runs nothing). Usage: alpo_closure.py SRC TARGET... [--out F]
import os, sys, re, json, collections
src = sys.argv[1]; args = sys.argv[2:]
out = None
if "--out" in args:
    i = args.index("--out"); out = args[i+1]; args = args[:i] + args[i+2:]
mods = {}
imp_re = re.compile(r"^\s*import\s+(.+)$")
for root, _, files in os.walk(src):
    for f in files:
        if not f.endswith(".lean"): continue
        p = os.path.join(root, f)
        m = os.path.relpath(p, src)[:-5].replace(os.sep, ".")
        imps = []
        with open(p, encoding="utf-8", errors="replace") as fh:
            in_comment = False
            for line in fh:
                s = line.strip()
                if in_comment:
                    if "-/" in s: in_comment = False
                    continue
                if s.startswith("/-"):
                    if "-/" not in s: in_comment = True
                    continue
                if not s or s.startswith("--"): continue
                mm = imp_re.match(line)
                if mm: imps += mm.group(1).split(); continue
                if s.startswith("module") or s.startswith("prelude"): continue
                break
        mods[m] = imps
print(len(mods), "modules")
def closure(t):
    seen, stack = set(), [t]
    ext = set()
    while stack:
        x = stack.pop()
        if x in seen: continue
        seen.add(x)
        for y in mods.get(x, []):
            if y in mods: stack.append(y)
            else: ext.add(y)
    return seen, ext
res = {}
for t in args:
    s, e = closure(t)
    roots = collections.Counter(x.split(".")[0] for x in s)
    print(f"{t}: {len(s)} modules in tree; external imports {sorted(set(x.split('.')[0] for x in e))}; by top dir {dict(roots)}")
    res[t] = sorted(s)
if out:
    json.dump({"mods": {k: v for k, v in mods.items()}, "closures": res}, open(out, "w"))
