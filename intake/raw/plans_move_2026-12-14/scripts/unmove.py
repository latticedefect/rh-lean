# unmove.py <module> "<reason>" : delete the moved file and any moved file importing it (cascade), record skips
import os, sys, json
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
from closure import imports
plans=json.load(open(W+'plans.json')); mv=json.load(open(W+'moved_map.json'))
inv={v:k for k,v in mv.items()}
root=sys.argv[1]; reason=sys.argv[2]
todo=[(root,reason)]; done=set()
while todo:
    m,r=todo.pop()
    if m in done: continue
    done.add(m)
    p=m.replace('.','/')+'.lean'
    if not os.path.exists(p): continue
    os.remove(p)
    for ext in ['.olean','.ilean','.trace','.olean.hash','.ilean.hash','.c','.c.hash']:
        q='.lake/build/lib/lean/'+m.replace('.','/')+ext
        if os.path.exists(q): pass  # leave build artefacts alone
    src=inv[m]; parts=src.split('/')
    folder=parts[2]+'/'+parts[3]; rel='/'.join(parts[4:])
    open(W+'skipped.tsv','a').write(f'{folder}\t{rel}\t{r}\n')
    del mv[src]; plans.pop(src,None)
    print('removed',m)
    for s2,m2 in list(mv.items()):
        p2=m2.replace('.','/')+'.lean'
        if os.path.exists(p2) and m in imports(p2):
            todo.append((m2, f'imports {m.split(".")[-1]}, which failed to build'))
json.dump(mv,open(W+'moved_map.json','w'),indent=0); json.dump(plans,open(W+'plans.json','w'),indent=0)
