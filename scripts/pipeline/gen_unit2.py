"""Unit 2 generator, Gate A half: Def bundles (per concept) and Thm stubs by skeleton subtraction from Stage 1/2 facts.
Usage: gen_unit2.py <scratch> <source_root> <repo_root> <commit> [--with-solutions]"""
import json,os,re,sys,collections
S,SRC,REPO,COMMIT=sys.argv[1:5]
MODS=['BrandtTower','Target','Theta','Level','Spectral','LevelFull','Window','BrandtProbe','StripLevel','StripTendsto','StripRow','ForwardZeros','Hurwitz']
PIN_MATHLIB=os.path.join(REPO,'.lake/packages/mathlib')
text={m:open(f'{SRC}/BrandtBridge/{m}.lean',encoding='utf-8').read() for m in MODS}
btext={m:t.encode('utf-8') for m,t in text.items()}
rows=[json.loads(l) for l in open(S+'/decl_graph.jsonl') if l.strip()]
rows=[r for r in rows if r['startLine']>0]
byname={r['userName']:r for r in rows}
modof=lambda n: byname[n]['module'].replace('BrandtBridge.','')
used={}
for l in open(S+'/used_mods.jsonl'):
    if l.strip():
        u=json.loads(l); used[u['name']]=u
facts={};refs={}
for m in MODS:
    facts[m]=[];refs[m]=[]
    for l in open(f'{S}/sketch_info.{m}.jsonl'):
        if l.strip():
            f=json.loads(l); (facts if f['kind']=='decl' else refs)[m].append(f)
def fact_of(n):
    r=byname[n]; m=modof(n)
    for f in facts[m]:
        if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']: return f
    raise KeyError(n)
def rows_in(m,f):
    return [r for r in rows if modof(r['userName'])==m and f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
# ---------- naming
def mapname(n):
    parts=n.split('.')
    if parts and parts[0]=='BrandtBridge': parts=parts[1:]
    if parts and parts[0]=='Bridge': parts=parts[1:]
    return 'RH.'+'.'.join(parts)
def maptext(t):
    root=''
    if t.startswith('_root_.'): root='_root_.'; t=t[len('_root_.'):]
    if t.startswith('BrandtBridge.'):
        t=t[len('BrandtBridge.'):]
        if t.startswith('Bridge.'): t=t[len('Bridge.'):]
        return root+'RH.'+t
    if t.startswith('Bridge.'): return root+t[len('Bridge.'):]
    return None
# ---------- bundles (per concept)
P='BrandtBridge.Bridge.'
BUNDLES=collections.OrderedDict([
 ('Def_RH_Target',('Target',['BrandtBridge.Target'])),
 ('Def_RH_Theta',('Theta',['BrandtBridge.Theta.theta','BrandtBridge.Theta.completed'])),
 ('Def_RH_CMWindow_Level',('Level',[P+'CMWindow.Level',P+'CMWindow.Level.coeff'])),
 ('Def_RH_BrandtTower_Tower',('BrandtTower',[P+'BrandtTower.eip',P+'BrandtTower.photon',P+'BrandtTower'])),
 ('Def_RH_BrandtTower_Metric',('BrandtTower',[P+'BrandtTower.ip',P+'BrandtTower.mass',P+'BrandtTower.sigma',P+'BrandtTower.photonCoeff',P+'BrandtTower.cusp',P+'BrandtTower.sq'])),
 ('Def_RH_BrandtTower_Euclid',('BrandtTower',[P+'BrandtTower.toE',P+'BrandtTower.fromE',P+'BrandtTower.Op',P+'BrandtTower.K'])),
 ('Def_RH_BrandtProbe_RowFamily',('BrandtProbe',[P+'BrandtProbe.RowFamily',P+'BrandtProbe.RowFamily.cuspRow',P+'BrandtProbe.RowFamily.cuspMass',P+'BrandtProbe.RowFamily.coeff'])),
 ('Def_RH_BrandtProbe_DualRow',('BrandtProbe',[P+'BrandtProbe.DualRow'])),
 ('Def_RH_CMStrip_StripTarget',('StripLevel',[P+'CMStrip.StripTarget'])),
 ('Def_RH_CMStrip_StripLevel',('StripLevel',[P+'CMStrip.LevelOf',P+'CMStrip.StripLevel',P+'CMStrip.StripLevel.F'])),
 ('Def_RH_CMStrip_StripTendsto',('StripTendsto',[P+'CMStrip.scale',P+'CMStrip.diffCoeff',P+'CMStrip.tailConst',P+'CMStrip.LogWindow'])),
])
# constant -> bundle (every graph row inside a kept decl span of the bundle)
const2bundle={}
bundle_facts={}
for b,(m,names) in BUNDLES.items():
    fs=[]
    for n in names:
        f=fact_of(n)
        if f not in fs: fs.append(f)
    bundle_facts[b]=fs
    for f in fs:
        for r in rows_in(m,f): const2bundle[r['userName']]=b
# ---------- nodes
NODES=[  # (source name, blueprint label, proof-lines, prose)
 ('BrandtBridge.exists_joint_basis','thm:joint-basis'),
 (P+'BrandtTower.ip_mulVec_left','thm:brandt-ip-mulvec-left'),
 (P+'BrandtTower.ip_eq_inner','thm:brandt-ip-eq-inner'),
 (P+'BrandtTower.eigen_all','thm:brandt-eigen-all'),
 (P+'Hurwitz.hurwitz_ne_zero_local','thm:hurwitz-local'),
 (P+'CMStrip.norm_theta_le','thm:strip-norm-theta-le'),
 (P+'CMStrip.StripTarget.L_differentiableOn','thm:strip-l-differentiable'),
 (P+'CMStrip.StripLevel.F_differentiableOn','thm:strip-f-differentiable'),
 (P+'CMStrip.StripTarget.a_zero','thm:strip-a-zero'),
 (P+'BrandtTower.prime_pow_norm_bound','thm:brandt-prime-pow-norm-bound'),
 (P+'CMStrip.F_sub_L_eq','thm:strip-f-sub-l-eq'),
 (P+'BrandtTower.cusp_norm_bound','thm:brandt-cusp-norm-bound'),
 (P+'CMStrip.norm_F_sub_L_le','thm:strip-norm-f-sub-l-le'),
 (P+'BrandtTower.cusp_bound_full','thm:brandt-cusp-bound-full'),
 (P+'CMStrip.strip_tendsto_of_log','thm:strip-tendsto-of-log'),
 (P+'BrandtTower.exists_cusp_spectral_data_full','thm:brandt-spectral-data-full'),
 (P+'CMStrip.strip_tendsto','thm:strip-tendsto'),
 (P+'BrandtTower.exists_level_full','thm:brandt-exists-level-full'),
 (P+'CMStrip.strip_zeros_light_up','thm:strip-zeros-light-up'),
 (P+'BrandtProbe.exists_stripLevel_principal','thm:brandt-strip-level-principal'),
 (P+'CMStrip.strip_zeroFree_iff_at','thm:strip-zerofree-iff-at'),
 (P+'BrandtProbe.brandt_rows_zeroFree_iff','thm:brandt-rows-zerofree-iff'),
]
node_names=[n for n,_ in NODES]
def node_id(n): return mapname(n).replace('.','_')
# ---------- project import closure (source module -> modules it imports, transitively)
def proj_imports(m):
    return [x.split('import BrandtBridge.')[1].strip() for x in text[m].split('\n') if x.startswith('import BrandtBridge.')]
def closure(m):
    out=[];work=[m]
    while work:
        x=work.pop()
        if x in out or x not in text: continue
        out.append(x); work+=proj_imports(x)
    return out
BUNDLE_ORDER=list(BUNDLES.keys())
def bundles_of_modules(ms):
    return [b for b in BUNDLE_ORDER if BUNDLES[b][0] in ms]
NS_IMPORT={'Asymptotics':'Mathlib.Analysis.Asymptotics.Defs','Filter':'Mathlib.Order.Filter.Basic','Topology':'Mathlib.Topology.Defs.Filter',
           'MeasureTheory':'Mathlib.MeasureTheory.Integral.Bochner.Basic','Metric':'Mathlib.Topology.MetricSpace.Pseudo.Defs','Matrix':'Mathlib.Data.Matrix.Basic',
           'Real':'Mathlib.Data.Real.Basic','Complex':'Mathlib.Data.Complex.Basic','Set':'Mathlib.Data.Set.Defs','Module':'Mathlib.Algebra.Module.Defs',
           'BigOperators':'Mathlib.Algebra.BigOperators.Basic','Classical':'Mathlib.Logic.Basic'}
def ns_imports(body):
    out=set()
    for ln in body.split('\n'):
        if ln.startswith('open '):
            for tok in ln.replace('open scoped','open').split('open ')[1].replace(' in','').split():
                if tok in NS_IMPORT and mathlib_exists(NS_IMPORT[tok]): out.add(NS_IMPORT[tok])
    return sorted(out)
# ---------- Mathlib imports
TACTICS=['Mathlib.Tactic.Linarith','Mathlib.Tactic.NormNum','Mathlib.Tactic.Ring','Mathlib.Tactic.Positivity','Mathlib.Tactic.LinearCombination','Mathlib.Tactic.FieldSimp']
def mathlib_exists(m): return os.path.exists(os.path.join(PIN_MATHLIB,m.replace('.','/')+'.lean'))
# source pin (Mathlib d13f23b, Lean v4.34.1) -> target pin (0df444a) module renames; anything else missing is reported
RENAME={'Mathlib.Algebra.Group.DivInvMonoid':'Mathlib.Algebra.Group.Defs','Mathlib.Algebra.Group.Monoid':'Mathlib.Algebra.Group.Defs',
        'Mathlib.Algebra.Group.Semigroup':'Mathlib.Algebra.Group.Defs','Mathlib.Basic.Logic.Basic':'Mathlib.Logic.Basic',
        'Mathlib.Topology.Algebra.Group.ContinuousInv':'Mathlib.Topology.Algebra.Group.Basic'}
UNMAPPED=set()
def translate(m):
    if mathlib_exists(m): return m
    if m in RENAME and mathlib_exists(RENAME[m]): return RENAME[m]
    alt=m.replace('Mathlib.Basic.','Mathlib.Data.')
    if mathlib_exists(alt): return alt
    UNMAPPED.add(m); return None
def mathlib_imports(consts,with_values,with_tactics):
    mods=set()
    for c in consts:
        u=used.get(c)
        if not u: continue
        mods|=set(u['typeMods'])
        if with_values: mods|=set(u['valueMods'])
    tr=[translate(m) for m in mods if m.startswith('Mathlib.') and not m.startswith('Mathlib.Tactic')]
    keep=sorted(set(m for m in tr if m))
    # drop the deepest-foundational ones that any Analysis import implies anyway (keeps lists short); never the number types
    if any(m.startswith('Mathlib.Analysis') for m in keep):
        keep=[m for m in keep if not m.startswith(('Mathlib.Algebra.Group.','Mathlib.Algebra.Ring.','Mathlib.Order.Defs','Mathlib.Order.Basic','Mathlib.Data.Nat.','Mathlib.Data.Int.','Mathlib.Logic.'))]
    return keep+(TACTICS if with_tactics else [])
# ---------- skeleton
def body_start(m):
    t=text[m]; imps=[x for x in t.split('\n') if x.startswith('import ')]
    i=max(t.find(x)+len(x) for x in imps)
    j=t.find('/-!',i)
    if j!=-1 and t[i:j].strip()=='': i=t.find('-/',j)+2
    return len(t[:i].encode('utf-8'))
def kept_decl_text(m,f,mode,label=None,newname=None):
    """text of one kept declaration with ref rewrites; stub mode cuts the proof"""
    b=btext[m]; s=f['declStart']['offset']; e=f['declEnd']['offset']
    end=f['valStart']['offset'] if mode=='stub' else e
    seg=b[s:end]; edits=[]
    for r in refs[m]:
        a,z=r['start']['offset'],r['end']['offset']
        if s<=a and z<=end:
            t=b[a:z].decode()
            if r['const']=='BrandtBridge.Bridge.CMWindow.Level.ι' and t=='ι': edits.append((a-s,z-s,b'iota')); continue
            mt=maptext(t)
            if mt: edits.append((a-s,z-s,mt.encode()))
    if newname:
        bind=[r for r in refs[m] if r['start']['offset']>=s and r['start']['offset']<f['valStart']['offset'] and byname.get(r['const'],{}).get('startLine')==byname[newname[0]]['startLine'] and r['const']==newname[0]]
        assert len(bind)==1,(newname,len(bind))
        edits.append((bind[0]['start']['offset']-s,bind[0]['end']['offset']-s,newname[1].encode()))
    if mode=='stub':  # blueprint attribute as a byte-level insertion right after the docstring (or at the start)
        cut=(f['docstring']['end']['offset']-s) if f['docstring'] else 0
        edits.append((cut,cut,(('\n' if f['docstring'] else '')+'@[blueprint "'+label+'"]'+('' if f['docstring'] else '\n')).encode()))
    for a,z,rep in sorted(set(edits),key=lambda e:(e[0],e[1]),reverse=True): seg=seg[:a]+rep+seg[z:]
    out=seg.decode('utf-8')
    if m in ('Level','LevelFull','StripLevel'): out=re.sub(r'(?<![A-Za-z0-9_.])ι(?![A-Za-z0-9_])','iota',out)
    if mode=='stub': out=out.rstrip()+' := by sorry\n'
    return out
def proj_namespaces(m):
    out=set()
    for ln in text[m].split('\n'):
        mm=re.match(r'^namespace (\S+)$',ln)
        if mm:
            nm=mm.group(1)
            if nm=='BrandtBridge': continue
            nm=nm[len('Bridge.'):] if nm.startswith('Bridge.') else nm
            for i in range(1,len(nm.split('.'))+1): out.add('.'.join(nm.split('.')[:i]))
    return out
ALL_PROJ_NS=set().union(*[proj_namespaces(x) for x in MODS])
def skeleton(m,keep_facts,mode,labels=None,renames=None,avail_ns=None):
    b=btext[m]; start=body_start(m); out=b''; pos=start
    for f in sorted(facts[m],key=lambda f:f['declStart']['offset']):
        s,e=f['declStart']['offset'],f['declEnd']['offset']
        if s<pos: continue
        out+=b[pos:s]
        if f in keep_facts:
            lab=labels.get(id(f)) if labels else None
            rn=renames.get(id(f)) if renames else None
            out+=kept_decl_text(m,f,mode,lab,rn).encode()
        pos=e
    out+=b[pos:]
    t=out.decode('utf-8')
    lines=[]
    for ln in t.split('\n'):
        if ln.startswith('#print') or ln.startswith('#check') or ln.startswith('#eval'): continue
        ln=re.sub(r'^namespace BrandtBridge$','namespace RH',ln); ln=re.sub(r'^end BrandtBridge$','end RH',ln)
        ln=re.sub(r'^namespace Bridge\.','namespace ',ln); ln=re.sub(r'^end Bridge\.','end ',ln)
        if ln.startswith('open ') or ln.startswith('open scoped '):
            ln=re.sub(r'\bBridge\.','',ln)
            if avail_ns is not None:
                head,_,rest=ln.partition('open ')
                toks=rest.split(); suffix=''
                if toks and toks[-1]=='in': suffix=' in'; toks=toks[:-1]
                scoped=toks and toks[0]=='scoped'
                if scoped: toks=toks[1:]
                toks=[t for t in toks if not (t in ALL_PROJ_NS and t not in avail_ns)]
                if not toks: continue
                ln='open '+('scoped ' if scoped else '')+' '.join(toks)+suffix
        lines.append(ln)
    t='\n'.join(lines)
    # drop `attribute [instance] X.y` lines whose structure X is not declared in this file
    kept_structs=set()
    for f in keep_facts:
        for r in rows_in(m,f):
            if r['kind']=='inductive': kept_structs.add(r['userName'].split('.')[-1])
    t='\n'.join(ln for ln in t.split('\n') if not (ln.startswith('attribute [instance]') and ln.split('attribute [instance]')[1].strip().split('.')[0] not in kept_structs))
    # remove namespace/section blocks that contain no declaration (only blank, open, variable lines), repeatedly
    changed=True
    while changed:
        changed=False
        ls=t.split('\n'); i=0
        while i<len(ls):
            mm=re.match(r'^(namespace|section)\s*(\S*)\s*$',ls[i])
            if mm:
                name=mm.group(2); depth=0
                for j in range(i,len(ls)):
                    if re.match(r'^(namespace|section)\b',ls[j]): depth+=1
                    elif re.match(r'^end\b',ls[j]):
                        depth-=1
                        if depth==0: break
                else: j=None
                if j is not None and all(re.match(r'^(\s*$|open\b|variable\b|omit\b|include\b)',x) for x in ls[i+1:j]):
                    del ls[i:j+1]; changed=True; t='\n'.join(ls); break
            i+=1
    t=re.sub(r'\n{3,}','\n\n',t)
    return t.strip('\n')+'\n'
HDR=lambda src,what:(f"-- GENERATED from new-physics/brandt_bridge/BrandtBridge/{src}.lean @ {COMMIT}\n"
  f"-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). {what}\n"
  "-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);\n"
  "-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).\n"
  "-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.\n")
written=[]
def write(rel,s):
    p=os.path.join(REPO,rel); os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(s); written.append(rel)
# ---------- Def bundles
bundle_deps={}
for b,(m,names) in BUNDLES.items():
    fs=bundle_facts[b]; consts=[r['userName'] for f in fs for r in rows_in(m,f)]
    deps=set()
    for c in consts:
        for d in byname[c]['typeDeps']+byname[c]['valueDeps']:
            if d in const2bundle and const2bundle[d]!=b: deps.add(const2bundle[d])
            elif d not in const2bundle and d in byname and byname[d]['kind']!='theorem': raise SystemExit(f'{b}: def {c} depends on unbundled def {d}')
            elif d in byname and byname[d]['kind']=='theorem': raise SystemExit(f'{b}: Def-embedded theorem {d} used by {c}')
    bundle_deps[b]=sorted(deps)
    cl=[x for x in closure(m) if x!=m]
    bimps=[x for x in bundles_of_modules(cl)]+[x for x in BUNDLE_ORDER[:BUNDLE_ORDER.index(b)] if BUNDLES[x][0]==m]
    avail=set().union(*[proj_namespaces(BUNDLES[x][0]) for x in bimps])|proj_namespaces(m)
    body=skeleton(m,fs,'def',avail_ns=avail)
    for d in deps: assert d in bimps,(b,d)
    imps=[f'import Definitions.{d}' for d in bimps]+[f'import {x}' for x in sorted(set(mathlib_imports(consts,True,True))|set(ns_imports(body)))]
    write(f'Definitions/{b}.lean',HDR(m,f"Def bundle {b}: "+', '.join(n.split('.')[-1] for n in names)+'.')+'\n'.join(imps)+'\n\n'+body)
# ---------- Thm stubs
stub_deps={}
for n,label in NODES:
    m=modof(n); f=fact_of(n)
    tdeps=set(const2bundle[d] for d in byname[n]['typeDeps'] if d in const2bundle)
    # also bundles of the section variables' types: the statement's typeDeps already include them (elaborated type)
    stub_deps[n]=sorted(tdeps)
    bimps=bundles_of_modules(closure(m))
    avail=set().union(*[proj_namespaces(BUNDLES[x][0]) for x in bimps])|proj_namespaces(m)
    body=skeleton(m,[f],'stub',labels={id(f):label},avail_ns=avail)
    imps=['import Architect']+[f'import Definitions.{d}' for d in bimps]+[f'import {x}' for x in sorted(set(mathlib_imports([n],False,False))|set(ns_imports(body)))]
    write(f'Theorems/Thm_{node_id(n)}.lean',HDR(m,f"statement stub of {n} as {mapname(n)} (proof cut at `:=`, `by sorry`).")+'\n'.join(imps)+'\n\n'+body)
json.dump({'bundles':{b:{'module':m,'names':names,'deps':bundle_deps[b]} for b,(m,names) in BUNDLES.items()},
           'nodes':{n:{'id':node_id(n),'name':mapname(n),'label':l,'module':modof(n),'lines':[fact_of(n)['declStart']['line'],fact_of(n)['declEnd']['line']],'bundles':stub_deps[n]} for n,l in NODES},
           'const2bundle':const2bundle},open(S+'/unit2_plan.json','w'),indent=1)
print(len(written),'files written'); print('unmapped source modules (dropped):',sorted(UNMAPPED))
