# redo.py <module list file> : rewrite these moved modules with expanded pipeline imports
import sys, json, os; sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
import mover
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
extra=json.load(open(W+'moved_map.json'))
inv={v:k for k,v in extra.items()}
mods=[l.strip() for l in open(sys.argv[1]) if l.strip()]
srcs=[inv[m] for m in mods]
o=mover.plan(srcs, extra, expand=True)
for s,i in o.items():
    i['problems']=[p for p in i['problems'] if p!='path exists']
    if i['problems']: print('BAD',s,i['problems']); continue
    old=open(i['path']).read(); new=mover.rewrite(i)
    if '-- MOVE: one comment reworded' in old: print('SKIP reworded file',i['mod']); continue
    if old!=new:
        assert not mover.tracked(i['path']), i['path']
        os.remove(i['path']); mover.write(i); print('rewrote',i['mod'])
