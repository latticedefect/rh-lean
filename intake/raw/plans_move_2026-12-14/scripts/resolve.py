import os, re, json, sys, collections
R='/Users/tomblackburn/Developer/rh-lean'
os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
M=json.load(open(W+'mapping.json'))
src2mod=M['src2mod']; bare=M['bare']
cands=[l.strip() for l in open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/cand.txt') if l.strip()]
EXCL_PREFIX=['intake/raw/plans_2026-11-02/sphere_packing','intake/raw/plans_2026-11-01/packing/','intake/raw/plans_2026-11-12/thesis_unit11_layout/','intake/raw/lattice_collab','intake/raw/scratch_','intake/raw/thesis_']
allintake=[l.strip() for l in open(W+'allintake.txt')]
stem_all=collections.defaultdict(list)
for p in allintake: stem_all[os.path.basename(p)[:-5]].append(p)
candset=set(cands)
STD=('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq','Plausible','ProofWidgets','LeanSearchClient','ImportGraph','Architect','LeanArchitect','Checkdecls')
TREE=('Vendor','Definitions','Theorems','Solutions','Certificates','P2M','ForMathlib','Refutations')
def plan_of(p): return '/'.join(p.split('/')[:4])
def camel(s): return ''.join(w[:1].upper()+w[1:] for w in re.split(r'[_\-]',s) if w)
MON={'10':'Oct','11':'Nov','12':'Dec'}
def newmod(src):
    parts=src.split('/')
    date=parts[2][len('plans_'):]; y,m,d=date.split('-')
    folder=camel(parts[3])
    rest=parts[4:]
    stem=rest[-1][:-5]
    # subdirs within the plan folder: flatten? keep as is in camel
    sub=[camel(x) if not x[0].isupper() else x for x in rest[:-1]]
    return '.'.join(['Vendor','Whole',MON[m]+d,folder]+sub+[stem])
def excluded(p): return any(p.startswith(x) for x in EXCL_PREFIX)
def imports(p):
    out=[]
    for line in open(p,errors='replace'):
        s=line.strip()
        m=re.match(r'^(public\s+)?import\s+(.*)$',s)
        if m: out+=m.group(2).split()
    return out
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
MANUAL={'Plans.Nov01.Ruelle.PrimonFerromagnet':'intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean'}
def resolve_src(i, c):
    if i in MANUAL: return MANUAL[i]
    """bare intake import -> intake source path or None"""
    if i in bare: return bare[i]
    stem=i.split('.')[-1]
    for cand_stem in [stem, stem[3:] if stem.startswith('RH_') else None]:
        if not cand_stem: continue
        same=[x for x in stem_all.get(cand_stem,[]) if plan_of(x)==plan_of(c) and '/scratch' not in x]
        if len(same)==1: return same[0]
        if len(same)>1:
            # prefer same dir
            d=os.path.dirname(c)
            sd=[x for x in same if os.path.dirname(x)==d]
            if len(sd)==1: return sd[0]
            return ('AMBIG',same)
        anyw=[x for x in stem_all.get(cand_stem,[]) if '/scratch' not in x and '/upstream/' not in x]
        if len(anyw)==1: return anyw[0]
        if len(anyw)>1: return ('AMBIG',anyw)
    return None
def classify(c):
    out=[]
    for i in imports(c):
        top=i.split('.')[0]
        if top in STD: out.append((i,'std',i)); continue
        if top in TREE:
            p=i.replace('.','/')+'.lean'
            out.append((i,'tree' if os.path.exists(p) else 'tree-missing', i)); continue
        if top in ('RHWindow','RiemannHypothesis'): out.append((i,'thesis',None)); continue
        s=resolve_src(i,c)
        if s is None: out.append((i,'unresolved',None)); continue
        if isinstance(s,tuple): out.append((i,'ambig',s[1])); continue
        if excluded(s): out.append((i,'excluded-src',s)); continue
        tm=[m for m in src2mod.get(s,[]) if m.startswith('Vendor.')]
        if tm: out.append((i,'vendored',tm[0])); continue
        if s in candset: out.append((i,'cand',s)); continue
        out.append((i,'intake-other',s))
    return out
if __name__=='__main__':
    res={c:classify(c) for c in cands if not excluded(c)}
    json.dump(res,open(W+'imports2.json','w'),indent=0)
    # movability: all deps ok recursively
    status={}
    def ok(c,stack=()):
        if c in status: return status[c]
        if c in stack: return 'cycle'
        reasons=[]
        for i,k,x in res.get(c,[]):
            if k in ('std','tree','vendored'): continue
            if k=='cand':
                if x not in res: reasons.append('dep excluded '+x); continue
                r=ok(x,stack+(c,))
                if r!='ok': reasons.append('dep '+x+': '+r.split(';')[0])
                continue
            reasons.append(k+' '+i)
        status[c]='ok' if not reasons else '; '.join(reasons)
        return status[c]
    for c in res: ok(c)
    json.dump(status,open(W+'status.json','w'),indent=0)
    per=collections.defaultdict(lambda:[0,0])
    for c,s in status.items():
        f=plan_of(c)[len('intake/raw/'):]
        per[f][0 if s=='ok' else 1]+=1
    tot=[0,0]
    for f,(a,b) in sorted(per.items(), key=lambda x:-(x[1][0]+x[1][1])):
        print(f'{a:4d} ok {b:4d} blocked  {f}'); tot[0]+=a; tot[1]+=b
    print(tot)
