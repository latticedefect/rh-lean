import sys, re, os
ROOT = sys.argv[1]
names = sys.argv[2:]
maxlines = int(os.environ.get("MAXL", "40"))
decl_re = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|public|nonrec|partial|scoped)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive|instance|irreducible_def)\s+(_root_\.)?([A-Za-z0-9_.']+)")
start_re = re.compile(r"^(@\[|theorem|lemma|def|abbrev|structure|class|inductive|instance|noncomputable|private|protected|end |namespace|section|open |variable|irreducible_def|set_option|public|/--|--|#)")
files = []
for d in ("P","Q","Statements"):
    for f in os.listdir(os.path.join(ROOT,d)):
        if f.endswith(".lean"): files.append(os.path.join(d,f))
cache = {}
for name in names:
    short = name.split(".")[-1]
    for f in files:
        if f not in cache:
            with open(os.path.join(ROOT,f), encoding="utf-8") as fh: cache[f]=fh.read().split("\n")
        lines = cache[f]
        for i,l in enumerate(lines):
            m = decl_re.match(l)
            if m and m.group(6).split(".")[-1]==short:
                # namespace context
                ns=[]
                for j in range(i):
                    mm=re.match(r"^namespace\s+(\S+)",lines[j])
                    if mm: ns.append(mm.group(1))
                    me=re.match(r"^end\s+(\S+)",lines[j])
                    if me and ns: ns.pop()
                out=[l]
                for k in range(i+1,min(len(lines),i+maxlines)):
                    if start_re.match(lines[k]) and not lines[k].startswith("  "): break
                    out.append(lines[k])
                print(f"### {f}:{i+1}  ns={'.'.join(ns)}  ({len(lines)} lines in file)")
                print("\n".join(out))
                print()
