import sys, json; sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
import mover, os
key=sys.argv[1]
extra=json.load(open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/moved_map.json')) if os.path.exists('/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/moved_map.json') else {}
srcs=[l.strip() for l in open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/cand.txt') if '/'+key+'/' in l]
if len(sys.argv)>2 and sys.argv[2]: srcs=[s for s in srcs if not any(x in s for x in sys.argv[2].split(","))]
if len(sys.argv)>3: srcs=[s for s in srcs if s.split("/")[-1][:-5] in sys.argv[3].split(",")]
o=mover.plan(srcs, extra)
for s,i in o.items():
    nb=[v for v in i['map'].values() if not v.startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq')) and not os.path.exists('.lake/build/lib/lean/'+v.replace('.','/')+'.olean') and v not in [j['mod'] for j in o.values()]]
    print(s.split(key+'/')[1], i['mod'].split('.')[-1], 'thm=%d'%i['nthm'], 'P:',i['problems'] or '', 'F:',i['forbidden'][:4] or '', 'C:',i['clash'][:6] or '', 'UNBUILT:',nb or '')
