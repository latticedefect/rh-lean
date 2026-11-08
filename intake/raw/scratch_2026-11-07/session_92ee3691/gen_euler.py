import re, subprocess
out = subprocess.run(["/usr/bin/python3", "-I", "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/euler23e.py"], capture_output=True, text=True).stdout
rP = eval(re.search(r"rP = (\[.*\])", out).group(1))
rC = eval(re.search(r"rC = (\[.*\])", out).group(1))
golden = eval(re.search(r"golden = (\[.*\])", out).group(1))
def lst(xs): return "[" + ", ".join(str(v) for v in xs) + "]"
def wrap(s, width=116, indent="    "):
    parts = s.split(", "); lines = []; cur = indent
    for i, p in enumerate(parts):
        tok = p + (", " if i < len(parts) - 1 else "")
        if len(cur) + len(tok) > width: lines.append(cur.rstrip()); cur = indent
        cur += tok
    lines.append(cur.rstrip()); return "\n".join(lines)
gl = "[" + ", ".join(f"({x}, {y})" for x, y in golden) + "]"
src = open("/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/92ee3691-58ad-45c5-9490-ae5d6d746b0b/scratchpad/Euler23.template").read()
src = src.replace("@@RP@@", wrap(lst(rP))).replace("@@RC@@", wrap(lst(rC))).replace("@@GOLDEN@@", wrap(gl))
open("/Users/tomblackburn/Developer/rh-lean/intake/raw/plans_2026-11-07/fold_rungs/Euler23.lean", "w").write(src)
print("written", len(src))
