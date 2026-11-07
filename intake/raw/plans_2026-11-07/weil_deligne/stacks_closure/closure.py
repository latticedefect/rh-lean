"""BFS over the import graph from one Weil file; Weil files read locally, StacksFrontier/Stacks files via gh api (read only).
Prints counts of Weil and Stacks modules in the closure (Mathlib imports are not followed)."""
import re, subprocess, sys, base64, json, os
WEIL = sys.argv[1]; START = sys.argv[2]; CAP = int(sys.argv[3])
REF = "012108f61d7f92a6ffc35ec3f263b6da5d438125"
imp = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)', re.M)
def src(mod):
    path = mod.replace('.', '/') + '.lean'
    if mod.startswith('Weil.') or mod == 'Weil':
        p = os.path.join(WEIL, path)
        return open(p).read() if os.path.exists(p) else None
    out = subprocess.run(['gh','api',f'repos/AxiomMath/Stacks/contents/{path}?ref={REF}','--jq','.content'],capture_output=True,text=True)
    if out.returncode: return None
    return base64.b64decode(out.stdout).decode()
seen, todo, stacks, weil, missing = set(), [START], [], [], []
while todo and len(stacks) < CAP:
    m = todo.pop()
    if m in seen: continue
    seen.add(m)
    s = src(m)
    if s is None: missing.append(m); continue
    (weil if m.startswith('Weil') else stacks).append(m)
    for d in imp.findall(s):
        if d.split('.')[0] in ('Weil','Stacks','StacksFrontier') and d not in seen: todo.append(d)
print(json.dumps({'weil': len(weil), 'stacks': len(stacks), 'missing': missing[:10], 'capped': bool(todo)}))
open(sys.argv[4],'w').write('\n'.join(sorted(stacks)))
