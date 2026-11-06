# unit 23 wave 2 (after unit 17): lay out each module = config preamble + spans/lines of the intake copy + source patches (the rule stubs_plan.py/gen.py check)
import json,os,sys
REPO=sys.argv[1]; W=sys.argv[2]; C=json.load(open(os.path.join(REPO,'scripts/pipeline/units/unit29.json'),encoding='utf-8'))
for c in C['modules']:
    t=open(os.path.join(REPO,c.get('root',C['source_root']),c['file']),'rb').read()
    if 'lines' in c: a,z=c['lines']; t=b''.join(t.splitlines(keepends=True)[a-1:z])
    if 'spans' in c: L=t.splitlines(keepends=True); t=b''.join(b''.join(L[a-1:z]) for a,z in c['spans'])
    for k in c.get('source_patches',[]):
        assert t.count(k['old'].encode())==1,(c['module'],k['name']); t=t.replace(k['old'].encode(),k['new'].encode())
    p=os.path.join(W,'src',c['module'].replace('.','/')+'.lean'); os.makedirs(os.path.dirname(p),exist_ok=True)
    open(p,'wb').write(c['preamble'].encode()+t); print(c['module'],len(t.splitlines()))
open(os.path.join(W,'order.txt'),'w').write('\n'.join(c['module'] for c in C['modules'])+'\n')
