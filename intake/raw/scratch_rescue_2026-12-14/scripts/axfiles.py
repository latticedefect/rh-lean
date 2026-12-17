import os,sys,collections
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/scr')
from cands import C
from leanparse import decls
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
moved=sys.argv[1:]   # basenames that were placed
groups=collections.defaultdict(list)
for src,tdir,imap in C:
    b=os.path.basename(src)
    if b not in moved: continue
    mod=(tdir+'/'+b[:-5]).replace('/','.')
    thms=[n for k,n in decls(open('intake/raw/'+src).read()) if k in('theorem','lemma') and n]
    groups[os.path.dirname('intake/raw/'+src)].append((mod,thms))
for d,items in groups.items():
    lines=['-- Axiom check of the scratch files moved raw into the tree (2026-12-14). Run: lake env lean %s/MOVED_axioms.lean'%d]
    lines+=['import '+m for m,_ in items]
    for m,ts in items:
        lines.append('-- '+m)
        lines+=['#print axioms '+t for t in ts]
    import subprocess
    if os.path.exists(d+'/MOVED_axioms.lean') or subprocess.run(['git','ls-files',d+'/MOVED_axioms.lean',d+'/MOVED_axioms.out'],capture_output=True,text=True).stdout.strip(): print('EXISTS',d); continue
    open(d+'/MOVED_axioms.lean','w').write('\n'.join(lines)+'\n')
    print(d+'/MOVED_axioms.lean', sum(len(t) for _,t in items))
