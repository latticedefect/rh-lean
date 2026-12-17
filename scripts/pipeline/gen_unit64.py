import json, os, re, collections
REPO='/Users/tomblackburn/Developer/rh-lean'; R=REPO+'/intake/raw'
rows=[l.rstrip('\n').split('\t') for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'closure_order.txt'))]
deps={}; order=[]
for r in rows:
    f=r[0]; order.append(f); deps[f]=[tuple(x.split('=',1)) for x in (r[1].split(' ') if len(r)>1 and r[1] else [])]
G='plans_2026-12-12/glued_genus'
order.insert(0,G+'/Designs.lean'); deps[G+'/Designs.lean']=[]
OCT='plans_2026-11-01/connect_groups/Octavians.lean'
MON={'11':'Nov','12':'Dec'}
def root(f):
    if '/grh_port/src/' in f: return f.split('/grh_port/src/')[0]+'/grh_port/src'
    return '/'.join(f.split('/')[:2])
def module(f):
    d=f.split('/')[0]; y,m,dd=d.split('_')[1].split('-'); pre=f'Plans.{MON[m]}{dd}'
    rel=f[len(root(f))+1:-5].replace('/','.')
    if '/grh_port/src/' in f: pre+='.GrhPort'
    return pre+'.'+rel
# HeckeMatch's (L4) gets HeckeCosets' proof: HeckeCosets before HeckeMatch
HM='plans_2026-11-07/weil_positivity/HeckeMatch.lean'; HC=G+'/HeckeCosets.lean'
deps[HM]=deps[HM]+[('Plans.Dec12.HeckeCosets', HC)]
files=[f for f in order if f!=OCT]
# topological order, stable in the DFS order
idx={f:i for i,f in enumerate(files)}; done=set(); topo=[]
def visit(f):
    if f in done: return
    done.add(f)
    for _,r in sorted(deps[f], key=lambda x: idx.get(x[1],0)):
        if r in idx: visit(r)
    topo.append(f)
for f in files: visit(f)
assert len(topo)==len(files)==len(set(topo))
mods=[module(f) for f in topo]; assert len(set(mods))==len(mods)
for m in mods:
    v=REPO+'/Vendor/'+'/'.join(m.split('.')[1:])+'.lean'; assert not os.path.exists(v), v
spec_files=[]
for f in topo:
    src=open(R+'/'+f,encoding='utf-8').read(); patches=[]
    for imp,r in deps[f]:
        if f==HM and imp=='Plans.Dec12.HeckeCosets': continue
        new = 'Theorems.Thm_RH_Connect_Octavians_Omega_length' if r==OCT else module(r)
        old=f'import {imp}\n'; assert src.count(old)==1, (f, imp)
        patches.append({'name': f'import {imp}', 'old': old, 'new': f'import {new}\n'})
    opts=''
    if '/grh_port/src/' in f: opts='set_option maxHeartbeats 4000000\nset_option maxSynthPendingDepth 3\n'
    elif f.startswith(('plans_2026-11-16/brandt_ramanujan/','plans_2026-11-19/flt_ramanujan/')): opts='set_option maxHeartbeats 4000000\n'
    if opts:
        last=[l for l in src.split('\n') if l.startswith('import ')][-1]+'\n'
        hit=[q for q in patches if q['old']==last]
        if hit: hit[0]['new']+=opts
        else:
            assert src.count(last)==1, (f,last); patches.append({'name':'build options','old':last,'new':last+opts})
    e={'module': module(f), 'file': f, 'why': f"{f.split('/')[0].replace('_',' ')}/{f.split('/')[1].replace('_',' ')}: {os.path.basename(f)[:-5]}"}
    if f==HM:
        L=src.split('\n'); i=725
        assert L[i-1].strip()=='sorry' and L[i-2].rstrip().endswith(':= by') and 'finiteIdeleStabilizer R)) := by' in L[i-2], L[i-2:i]
        last=[k for k,l in enumerate(L,1) if l.startswith('#print axioms HeckeMatch.geomFibreCount')][0]-1
        assert all(l.startswith('#print axioms') or not l.strip() for l in L[last:])
        e['spans']=[[1,i-1],[i+1,last]]
        old=L[i-2]+'\n'
        assert '\n'.join(L[:i-1]+L[i:]).count(old)==1
        patches.append({'name':'(L4) from HeckeCosets','old':old,
            'new':L[i-2].replace(':= by',':=')+'\n  RH.GluedGenus.exists_primeHeckeSet_injective_cosets q\' hdef Λ₁ hΛ₁ N m hm₁ hmN R hR ℓ hℓ hℓq\' hℓN\n'})
        patches.insert(0,{'name':'import Plans.Dec12.HeckeCosets','old':'import Mathlib\n','new':'import Mathlib\nimport Plans.Dec12.HeckeCosets\n'})
    if patches: e['source_patches']=patches
    spec_files.append(e)
folders=sorted({'/'.join(f.split('/')[:2]) for f in topo})
intro='From intake/raw: '+', '.join(d.replace('_','\\_') for d in folders)+'. The glued genus of plans\\_2026-12-12/glued\\_genus (the Brandt genus and the shtuka at $q\'$, the Hecke cosets at $\\ell \\ne q\'$, the supersingular and octonion genera, the ladders, rank-16 holonomy, Myers--Perry, golden chirality, the designs) with every intake file it imports; the coset input (L4) of HeckeMatch is the proof of HeckeCosets. The descent (FrobBridge, Intertwiner, Invariance, SignChoice) imports the grh-compact library and is filed after it.'
spec={'unit':'unit64',
 'why':"Tom 2026-12-13 ('no move from intake in the theory everything'): unit 64 files the glued genus folder and every intake file it imports, except the four descent files that import the grh-compact library (filed after it), so the shtuka joins, the Hecke cosets, the supersingular and octonion genera, the ladders, rank-16 holonomy, Myers-Perry and golden chirality are statements of the DAG; HeckeMatch's coset input takes the HeckeCosets proof, and its geometric fibre count (G) and the target that uses it stay open.",
 'tom':"Tom 2026-12-13: 'no move from intake in the theory everything'",
 'source_root':'intake/raw','namespace_renames':{},'triage':[],'drop':['IN_DAG','IN_MATHLIB','COPY'],
 'open':['HeckeMatch.geomFibreCount','HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet'],
 'bundle_prefix':'Def_U64_','chapter':'c68_unit64_glued_genus',
 'title':'Unit 64: the glued genus and the files it imports (2026-12-13)','intro':intro,'files':spec_files}
s=json.dumps({**{k:v for k,v in spec.items() if k!="files"},"review":["dag/triage/docstrings_u64.tsv"],"files":spec["files"]},indent=1,ensure_ascii=False)
assert not re.search(r'\bsorry\b|\baxiom\b|native_decide|\bunsafe\b|#eval', s)
open(REPO+'/scripts/pipeline/units/unit64.spec.json','w',encoding='utf-8').write(s+'\n')
print(len(spec_files),'files;',sum(len(e.get('source_patches',[])) for e in spec_files),'patches')
c=collections.Counter(m.rsplit('.',1)[0] if 'GrhPort' not in m else 'Plans.Dec12.GrhPort' for m in mods)
print(dict(c))
