import os, sys, json, re
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
OUT='/private/tmp/claude-501/s/824713970963/scratchpad/intake/'
import describe
plans=json.load(open(W+'plans.json'))
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
rows=[]; notbuilt=[]
for s,i in sorted(plans.items(), key=lambda x:x[1]['mod']):
    if not os.path.exists(i['path']): continue
    if not built(i['mod']): notbuilt.append(i['mod']); continue
    rows.append((i['mod'], i['path'], s, str(len(i['thms'])), describe.describe(s).replace('\t',' ')))
with open(OUT+'MOVED.tsv','w') as f:
    f.write('module\tpath\tsource\ttheorems\tdescription\n')
    for r in rows: f.write('\t'.join(r)+'\n')
sk=[l.rstrip('\n').split('\t') for l in open(W+'skipped.tsv')]
with open(OUT+'SKIPPED.tsv','w') as f:
    f.write('folder\tfile\treason\n')
    for r in sk: f.write('\t'.join(r)+'\n')
print('moved rows',len(rows),'theorems',sum(int(r[3]) for r in rows),'not built',len(notbuilt),'skipped rows',len(sk))
if notbuilt: print('NOT BUILT:', notbuilt[:20])
