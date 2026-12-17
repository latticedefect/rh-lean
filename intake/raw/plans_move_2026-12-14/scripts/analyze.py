import os, re, json, sys, collections
R='/Users/tomblackburn/Developer/rh-lean'
os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
M=json.load(open(W+'mapping.json'))
src2mod=M['src2mod']; bare=M['bare']
cands=[l.strip() for l in open('/private/tmp/claude-501/s/824713970963/scratchpad/intake/cand.txt') if l.strip()]
candset=set(cands)
STD=('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq','Plausible','ProofWidgets','LeanSearchClient','ImportGraph','Architect','LeanArchitect','Checkdecls')
def imports(p):
    out=[]
    txt=open(p,errors='replace').read()
    # strip block comments at top crudely
    for line in txt.split('\n'):
        s=line.strip()
        m=re.match(r'^(public\s+)?import\s+(.*)$',s)
        if m: out+=m.group(2).split()
    return out
def treemod(src):
    mods=[m for m in src2mod.get(src,[]) if m.startswith('Vendor.')]
    return mods
# candidate stem index (by folder)
stem_idx=collections.defaultdict(list)
for c in cands: stem_idx[os.path.basename(c)[:-5]].append(c)
res={}
for c in cands:
    imps=imports(c)
    cls=[]
    for i in imps:
        top=i.split('.')[0]
        if top in STD: cls.append((i,'std',None)); continue
        if top in ('Vendor','Definitions','Theorems','Solutions','Certificates','P2M','ForMathlib','Refutations'):
            p=i.replace('.','/')+'.lean'
            built=os.path.exists('.lake/build/lib/lean/'+i.replace('.','/')+'.olean')
            cls.append((i,'tree' if os.path.exists(p) else 'tree-missing', built)); continue
        # thesis?
        if top in ('RHWindow','RiemannHypothesis'): cls.append((i,'thesis',None)); continue
        # bare intake
        src=bare.get(i)
        if src is None:
            # try same folder stem
            d=os.path.dirname(c)
            cand_same=[x for x in stem_idx.get(i.split('.')[-1],[]) if x.startswith(d)]
            if cand_same: cls.append((i,'cand-same',cand_same[0])); continue
            cls.append((i,'unresolved',None)); continue
        tm=treemod(src)
        if tm: cls.append((i,'vendored',tm[0])); continue
        if src in candset: cls.append((i,'cand',src)); continue
        cls.append((i,'intake-other',src))
    res[c]=cls
json.dump(res,open(W+'imports.json','w'),indent=0)
