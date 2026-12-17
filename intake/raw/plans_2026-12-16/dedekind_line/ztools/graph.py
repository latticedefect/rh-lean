import sys, re, os, json
ROOT = sys.argv[1]
imp_re = re.compile(r"^\s*(public\s+)?import\s+(\S+)")
G={}; size={}
for d in ("P","Q","Statements"):
    for f in os.listdir(os.path.join(ROOT,d)):
        if not f.endswith(".lean"): continue
        mod=d+"."+f[:-5]
        txt=open(os.path.join(ROOT,d,f),encoding="utf-8").read().split("\n")
        size[mod]=len(txt)
        G[mod]=[m.group(2) for l in txt for m in [imp_re.match(l)] if m and not m.group(2).startswith("Mathlib")]
json.dump({"G":G,"size":size},open(sys.argv[2],"w"))
