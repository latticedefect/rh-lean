import sys, json, os; sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
import mover
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
key=sys.argv[1]; excl=sys.argv[2].split(',') if len(sys.argv)>2 and sys.argv[2] else []
extra=json.load(open(W+'moved_map.json')) if os.path.exists(W+'moved_map.json') else {}
srcs=[l.strip() for l in open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/cand.txt') if '/'+key+'/' in l]
srcs=[s for s in srcs if not any(x in s for x in excl)]
only=sys.argv[3].split(",") if len(sys.argv)>3 else None
if only: srcs=[s for s in srcs if s.split("/")[-1][:-5] in only]
o=mover.plan(srcs, extra)
taken=[s for s,i in o.items() if mover.tracked(i['path']) or os.path.exists(i['path'])]
for s in taken:
    parts=s.split('/'); open(W+'skipped.tsv','a').write(f"{parts[2]}/{parts[3]}\t{'/'.join(parts[4:])}\ttarget path taken: {o[s]['path']}\n"); print('TAKEN',o[s]['path'])
o={s:i for s,i in o.items() if s not in taken}
bad={s:i for s,i in o.items() if i['problems'] or (i['forbidden'] and not os.environ.get('ALLOWF')) or i['clash']}
if bad:
    for s,i in bad.items(): print('BAD',s,i['problems'],i['forbidden'][:3],i['clash'][:3])
    raise SystemExit(1)
for s,i in o.items():
    mover.write(i); extra[s]=i['mod']
json.dump(extra,open(W+'moved_map.json','w'),indent=0)
plans=json.load(open(W+'plans.json')) if os.path.exists(W+'plans.json') else {}
for s,i in o.items(): plans[s]={k:v for k,v in i.items() if k!='decls'}|{'thms':[d for d,k in i['decls'] if k in ('theorem','lemma')]}
json.dump(plans,open(W+'plans.json','w'),indent=0)
open(W+f'mods_{key}.txt','w').write('\n'.join(i['mod'] for i in o.values())+'\n')
print('moved',len(o))
