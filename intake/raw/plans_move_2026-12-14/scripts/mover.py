import os, re, json, sys, collections
sys.path.insert(0,'/private/tmp/claude-501/s/824713970963/scratchpad/intake/work')
import resolve as RS
from decls import decls
R='/Users/tomblackburn/Developer/rh-lean'; os.chdir(R)
W='/private/tmp/claude-501/s/824713970963/scratchpad/intake/work/'
SHA='b75b7a677'
TREEDECLS=json.load(open(W+'treedecls.json'))
FORB=re.compile(r'\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|\bsorry\b|ofReduceBool')
def newmod_flat(src):
    parts=src.split('/')
    y,m,d=parts[2][len('plans_'):].split('-')
    return '.'.join(['Vendor','Whole',RS.MON[m]+d,RS.camel(parts[3]),parts[-1][:-5]])
def _vsrc(mod):
    p=mod.replace('.','/')+'.lean'
    if not os.path.exists(p): return None, ''
    hdr=open(p,errors='replace').read(800)
    m=re.search(r'VENDORED from (intake/raw/\S+?\.lean)@',hdr)
    return (m.group(1) if m else None), hdr
def expand_pipeline(x):
    from closure import imports as _imps
    ex=[]; seen=set(); st=[x]
    while st:
        mod=st.pop()
        if mod in seen: continue
        seen.add(mod)
        src,hdr=_vsrc(mod)
        if not src or 'scripts/pipeline/vendor.py' not in hdr: continue
        for m in RS.src2mod.get(src,[]):
            if m.startswith(('Theorems.','Definitions.')) and m not in ex: ex.append(m)
        for d in _imps(mod.replace('.','/')+'.lean'):
            if d.startswith('Vendor.'): st.append(d)
    return ex
def plan(srcs, extra_map=None, expand=False):
    """srcs: candidate sources to move together. extra_map: src->module for files moved earlier."""
    extra_map=dict(extra_map or {})
    newm={s:newmod_flat(s) for s in srcs}
    # collisions of new module names within batch
    cnt=collections.Counter(newm.values())
    out={}
    for s in srcs:
        info={'src':s,'mod':newm[s],'path':newm[s].replace('.','/')+'.lean','problems':[]}
        if cnt[newm[s]]>1: info['problems'].append('module name collision in batch')
        if os.path.exists(info['path']): info['problems'].append('path exists')
        cls=RS.classify(s)
        mp={}
        for i,k,x in cls:
            if k=='std' or k=='tree': mp[i]=i
            elif k=='vendored':
                mp[i]=x
                if expand:
                    ex=expand_pipeline(x)
                    if ex: mp[i]=' import '.join([x]+ex)
            elif k=='cand':
                if x in newm: mp[i]=newm[x]
                elif x in extra_map: mp[i]=extra_map[x]
                else: info['problems'].append(f'dep not in batch: {i} -> {x}')
            elif k=='intake-other' and x in extra_map: mp[i]=extra_map[x]
            else: info['problems'].append(f'import {k}: {i} {x if x else ""}')
            if k=='tree-missing': info['problems'].append(f'tree module missing {i}')
        info['map']=mp
        txt=open(s,errors='replace').read()
        # forbidden
        hits=[(n+1,l.strip()[:120]) for n,l in enumerate(txt.split('\n')) if FORB.search(l)]
        info['forbidden']=hits
        # decls
        ds=decls(s)
        info['ndecl']=len(ds); info['nthm']=sum(1 for d,k in ds if k in ('theorem','lemma'))
        info['clash']=[d for d,k in ds if d in TREEDECLS]
        info['decls']=ds
        out[s]=info
    # within-batch decl clashes
    seen=collections.defaultdict(list)
    for s,info in out.items():
        for d,k in info['decls']: seen[d].append(s)
    for d,ss in seen.items():
        if len(set(ss))>1:
            for s in set(ss): out[s]['problems'].append(f'batch decl clash {d} with {[x for x in set(ss) if x!=s][0]}')
    return out
def rewrite(info):
    s=info['src']; mp=info['map']
    lines=open(s,errors='replace').read().split('\n')
    res=[]
    for l in lines:
        m=re.match(r'^(\s*)(public\s+)?import\s+(.*?)(\s*)$',l)
        if m:
            toks=m.group(3).split()
            # keep trailing comment? import lines shouldn't have them
            new=[mp.get(t,t) for t in toks]
            l=m.group(1)+(m.group(2) or '')+'import '+' '.join(new)
        res.append(l)
    hdr=f'-- MOVED from {s}@{SHA} (whole file, raw).'
    return hdr+'\n'+'\n'.join(res)
import subprocess
def tracked(p):
    return subprocess.run(['git','ls-files','--error-unmatch','--',p],capture_output=True).returncode==0
def write(info):
    p=info['path']
    if tracked(p) or os.path.exists(p): raise SystemExit('exists or tracked '+p)
    os.makedirs(os.path.dirname(p),exist_ok=True)
    open(p,'w').write(rewrite(info))
    return p
