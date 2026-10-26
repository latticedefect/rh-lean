"""The generator, generalised from gen_unit2.py (kept unchanged for the record): Def bundles (per concept), Thm stubs and
Solutions by skeleton subtraction from the Stage 1/2 facts, driven by per-unit JSON configurations.

Usage: gen.py <scratch> <source_root> <repo_root> <commit> --units unit2,unit3 [--wave N] [--only-new] [--solutions]

  --units   comma-separated list of scripts/pipeline/units/<unit>.json, merged in order (bundles of a later unit import
            those of an earlier one through the source module import closure; nodes may depend on earlier nodes)
  --wave N  restrict generation to the bundles/nodes of wave <= N of the LAST unit (earlier units are taken whole;
            an entry without a wave is wave 1)
  --only-new  never overwrite an existing file (replan/ runs); the solutions pass never writes Theorems/ or Definitions/
  --regen ID,...  (with --solutions) also rewrite these existing solutions; the solutions pass writes only the solutions of
            the active wave (the LAST unit's wave N with --wave N, the whole LAST unit without it) plus --regen; every other
            existing solution (earlier units, earlier waves) is never rewritten, only compared (drift report, modulo the header)
  Recorded repairs (per-unit config, applied to solutions only, each reported per solution): `patches` (a declaration's
  whole text replaced; optional `wave`), `mathlib_renames` ({old: {to, why}}, identifier-exact inside proofs; `to: null` =
  handled by a proof patch), `proof_patches` ({decl: [{name, why, old, new} | {name, why, prepend}]}: `old` must occur exactly
  once; `prepend` is a private local lemma emitted just before the declaration)
  <commit>  the source commit cited in new headers when a unit config has no `source_commit` (it must match the last
            unit's when both are given)

Changes against gen_unit2.py (each one a generalisation, nothing unit-specific): configs instead of hard-coded tables;
MODS = every module of any bundle or node plus their project import closure; `decl_renames` (the declaration and every
reference, through the Stage 2 ref ranges, as the `ι -> iota` edit); rule J2 (a bundle whose body cites a theorem that is a
node imports that node's Theorems/ stub, and generation REFUSES if the stub still ends in `by sorry`); a statement that
cites a node theorem in its type imports that node's stub (Thm -> Thm, plan unit 3 §5); one-line `namespace
BrandtBridge.Bridge.X` / `BrandtBridge.X` and fully qualified `open BrandtBridge...` rewritten like the nested forms; the
blueprint attribute is placed after any leading `open/include/omit ... in` prefix and merged into an existing `@[...]`
block; the header records the source commit and the config/wave; existing files that would be regenerated differently
are reported (never rewritten); a bundle, stub or solution of the LAST unit imports only the bundles of that unit's waves <=
its own wave (earlier units' bundles in full), so files of an earlier wave regenerate byte-identically in a later wave's run;
the solutions pass writes only the active wave's solutions (plus --regen) and only compares every other existing one."""
import json,os,re,sys,collections
S,SRC,REPO,COMMIT=sys.argv[1:5]
def opt(name,default=None):
    if name in sys.argv:
        i=sys.argv.index(name); return sys.argv[i+1]
    return default
UNITS=opt('--units','unit2').split(',')
WAVE=opt('--wave'); WAVE=int(WAVE) if WAVE is not None else None
LAST=UNITS[-1]
PIN_MATHLIB=os.path.join(REPO,'.lake/packages/mathlib')
# ---------- configs
CFG={u:json.load(open(os.path.join(REPO,'scripts/pipeline/units',u+'.json'),encoding='utf-8')) for u in UNITS}
if CFG[LAST].get('source_commit') and CFG[LAST]['source_commit']!=COMMIT:
    raise SystemExit(f'commit {COMMIT} given but {LAST}.json says source_commit {CFG[LAST]["source_commit"]}')
UNIT_COMMIT={u:CFG[u].get('source_commit',COMMIT) for u in UNITS}
BUNDLES=collections.OrderedDict(); BUNIT={}; BWAVE={}
NODES=[]; NUNIT={}; NWAVE={}
DECL_RENAMES={}; RENAME={}
PATCHES={}; ML_RENAMES={}; PROOF_PATCHES={}
for u in UNITS:
    c=CFG[u]
    for b,v in c['bundles'].items():
        assert b not in BUNDLES,('bundle in two units',b)
        BUNDLES[b]=(v['module'],v['names']); BUNIT[b]=u; BWAVE[b]=v.get('wave',1)
    for v in c['nodes']:
        n=v['src']; assert n not in NUNIT,('node in two units',n)
        NODES.append((n,v['label'])); NUNIT[n]=u; NWAVE[n]=v.get('wave',1)
    DECL_RENAMES.update(c.get('decl_renames',{}))
    RENAME.update(c.get('mathlib_module_renames',{}))
    for k,v in c.get('patches',{}).items(): PATCHES[k]=dict(v,unit=u)
    for k,v in c.get('mathlib_renames',{}).items():
        if isinstance(v,dict) and v.get('to'): ML_RENAMES[k]=v['to']
    for k,v in c.get('proof_patches',{}).items(): PROOF_PATCHES.setdefault(k,[]).extend(v)
def active_bundle(b): return BUNIT[b]!=LAST or WAVE is None or BWAVE[b]<=WAVE
def active_node(n): return NUNIT[n]!=LAST or WAVE is None or NWAVE[n]<=WAVE
def active_patch(k):   # a recorded declaration patch of a later wave of the last unit is not applied
    v=PATCHES[k]; return v['unit']!=LAST or WAVE is None or v.get('wave',1)<=WAVE
ML_RE=re.compile(r"(?<![\w.'])("+'|'.join(re.escape(k) for k in sorted(ML_RENAMES,key=len,reverse=True))+r")(?![\w'])") if ML_RENAMES else None
APPLIED=collections.defaultdict(list)   # solution id -> recorded patches/renames applied while generating it
CUR=[None]
CFGTAG=lambda u:(f"scripts/pipeline/units/{u}.json"+(f", wave <= {WAVE}" if u==LAST and WAVE is not None else '')+
                   f" (gen.py --units {','.join(UNITS)}"+(f" --wave {WAVE}" if WAVE is not None else '')+")")
# ---------- Stage 1 facts
rows=[json.loads(l) for l in open(S+'/decl_graph.jsonl') if l.strip()]
rows=[r for r in rows if r['startLine']>0]
byname={r['userName']:r for r in rows}
modof=lambda n: byname[n]['module'].replace('BrandtBridge.','')
def src_text(m): return open(f'{SRC}/BrandtBridge/{m}.lean',encoding='utf-8').read()
def proj_imports_t(t):
    return [x.split('import BrandtBridge.')[1].strip() for x in t.split('\n') if x.startswith('import BrandtBridge.')]
# MODS: every module of any bundle or node, plus the project import closure
_seed=[m for m,_ in BUNDLES.values()]+[modof(n) for n,_ in NODES]
MODS=[]; work=list(dict.fromkeys(_seed))
while work:
    x=work.pop(0)
    if x in MODS: continue
    MODS.append(x); work+=proj_imports_t(src_text(x))
text={m:src_text(m) for m in MODS}
btext={m:t.encode('utf-8') for m,t in text.items()}
used={}
for l in open(S+'/used_mods.jsonl'):
    if l.strip():
        u=json.loads(l); used[u['name']]=u
facts={};refs={}
for m in MODS:
    facts[m]=[];refs[m]=[]
    p=f'{S}/sketch_info.{m}.jsonl'
    if not os.path.exists(p): continue   # a module in the closure none of whose declarations is kept
    for l in open(p):
        if l.strip():
            f=json.loads(l); (facts if f['kind']=='decl' else refs)[m].append(f)
def fact_of(n):
    r=byname[n]; m=modof(n)
    if not facts[m]: raise SystemExit(f'no Stage 2 facts for module {m} (needed by {n})')
    for f in facts[m]:
        if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']: return f
    raise KeyError(n)
def rows_in(m,f):
    return [r for r in rows if modof(r['userName'])==m and f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
# ---------- naming
def mapname(n):
    if n in DECL_RENAMES: return DECL_RENAMES[n]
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
for u in UNITS:   # the config's RH names must be what the generator produces
    for v in CFG[u]['nodes']:
        if 'rh' in v: assert mapname(v['src'])==v['rh'],(v['src'],mapname(v['src']),v['rh'])
# ---------- bundles (per concept)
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
node_names=[n for n,_ in NODES]
NODESET=set(node_names)
def node_id(n): return mapname(n).replace('.','_')
# ---------- project import closure (source module -> modules it imports, transitively)
def proj_imports(m): return proj_imports_t(text[m])
def closure(m):
    out=[];work=[m]
    while work:
        x=work.pop()
        if x in out or x not in text: continue
        out.append(x); work+=proj_imports(x)
    return out
BUNDLE_ORDER=[b for b in BUNDLES if active_bundle(b)]
def bundles_of_modules(ms,cap=None):
    # cap: the wave of the importing file when it belongs to the LAST unit; it then imports only the bundles of the last
    # unit's waves <= cap (so a wave-1 file regenerates identically after wave-2 bundles exist)
    return [b for b in BUNDLE_ORDER if BUNDLES[b][0] in ms and (cap is None or BUNIT[b]!=LAST or BWAVE[b]<=cap)]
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
# source pin (Mathlib d13f23b, Lean v4.34.1) -> target pin (0df444a) module renames (merged from the unit configs);
# anything else missing is reported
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
PREFIX_RE=re.compile(rb'(?:[ \t]*(?:open|include|omit)\b[^\n]*\bin[ \t]*\n)*')
def kept_decl_text(m,f,mode,label=None,newname=None):
    """text of one kept declaration with ref rewrites; stub mode cuts the proof"""
    b=btext[m]; s=f['declStart']['offset']; e=f['declEnd']['offset']
    end=f['valStart']['offset'] if mode=='stub' else e
    seg=b[s:end]; edits={}
    for r in refs[m]:
        a,z=r['start']['offset'],r['end']['offset']
        if s<=a and z<=end:
            t=b[a:z].decode()
            if r['const']=='BrandtBridge.Bridge.CMWindow.Level.ι' and t=='ι': edits[(a-s,z-s)]=b'iota'; continue
            if r['const'] in DECL_RENAMES:   # the declaration (its binder) and every reference to it
                old=r['const'].split('.')[-1]; new=DECL_RENAMES[r['const']].split('.')[-1]
                if t.endswith(old):
                    head=t[:-len(old)]; mh=maptext(head) if head else None
                    edits[(a-s,z-s)]=((mh if mh is not None else head)+new).encode(); continue
            mt=maptext(t)
            if mt: edits[(a-s,z-s)]=mt.encode()
    if newname:
        bind=[r for r in refs[m] if r['start']['offset']>=s and r['start']['offset']<f['valStart']['offset'] and byname.get(r['const'],{}).get('startLine')==byname[newname[0]]['startLine'] and r['const']==newname[0]]
        assert len(bind)==1,(newname,len(bind))
        edits[(bind[0]['start']['offset']-s,bind[0]['end']['offset']-s)]=newname[1].encode()   # overrides a decl rename
    edits=[(a,z,rep) for (a,z),rep in edits.items()]
    if mode=='stub':  # blueprint attribute: after the docstring, or after a leading `open/include/omit ... in` prefix
        if f['docstring']: cut=f['docstring']['end']['offset']-s; lead='\n'
        else: cut=PREFIX_RE.match(seg).end(); lead=''
        if seg[cut:].lstrip().startswith(b'@['):   # merge into the existing attribute block
            k=cut+(len(seg[cut:])-len(seg[cut:].lstrip()))+2
            edits.append((k,k,('blueprint "'+label+'", ').encode()))
        else:
            edits.append((cut,cut,(lead+'@[blueprint "'+label+'"]'+('' if f['docstring'] else '\n')).encode()))
    for a,z,rep in sorted(edits,key=lambda e:(e[0],e[1]),reverse=True): seg=seg[:a]+rep+seg[z:]
    out=seg.decode('utf-8')
    if m in ('Level','LevelFull','StripLevel'): out=re.sub(r'(?<![A-Za-z0-9_.])ι(?![A-Za-z0-9_])','iota',out)
    if mode=='stub': out=out.rstrip()+' := by sorry\n'
    if mode=='sol':
        names=[r['userName'] for r in rows_in(m,f)]
        for k in names:   # a recorded whole-declaration patch (the source text replaced, e.g. a forbidden set_option)
            if k in PATCHES and active_patch(k):
                out=PATCHES[k]['text']; APPLIED[CUR[0]].append(f"patch {k.split('.')[-1]}")
        if ML_RE is not None:   # Mathlib renames source pin -> 0df444a, identifier-exact, inside proofs
            hits=ML_RE.findall(out)
            if hits:
                out=ML_RE.sub(lambda mm: ML_RENAMES[mm.group(1)],out)
                for h in sorted(set(hits)): APPLIED[CUR[0]].append(f"rename {h} -> {ML_RENAMES[h]} ({names[0].split('.')[-1]}, x{hits.count(h)})")
        for k in names:   # recorded textual proof repairs: each `old` must occur exactly once in the declaration
            for pp in PROOF_PATCHES.get(k,[]):
                if 'old' not in pp: continue
                assert out.count(pp['old'])==1,('proof patch does not apply exactly once',k,pp['old'][:80],out.count(pp['old']))
                out=out.replace(pp['old'],pp['new']); APPLIED[CUR[0]].append(f"proof patch {pp['name']} ({k.split('.')[-1]})")
    return out
def strip_root(nm):
    for p in ('BrandtBridge.Bridge.','BrandtBridge.','RH.','Bridge.'):
        if nm.startswith(p): return nm[len(p):]
    return nm
def namespaces_in_text(t,root_names=('BrandtBridge','RH')):
    """full namespace names declared in a Lean text, nesting-aware; the root wrapper (BrandtBridge or RH) and `Bridge.` dropped"""
    out=set(); stack=[]
    for ln in t.split('\n'):
        mm=re.match(r'^namespace (\S+)\s*$',ln)
        me=re.match(r'^end(?:\s+(\S+))?\s*$',ln)
        ms=re.match(r'^(noncomputable )?section\b',ln)
        if mm:
            nm=mm.group(1)
            if nm in root_names: stack.append(None); continue
            nm=strip_root(nm)
            stack.append(nm)
            full='.'.join(x for x in stack if x)
            parts=full.split('.')
            for i in range(1,len(parts)+1): out.add('.'.join(parts[:i]))
        elif ms: stack.append(None)
        elif me:
            if stack: stack.pop()
    return out
def proj_namespaces(m): return namespaces_in_text(text[m])
ALL_PROJ_NS=set().union(*[proj_namespaces(x) for x in MODS])
def skeleton(m,keep_facts,mode,labels=None,renames=None,avail_ns=None,privatize=None):
    b=btext[m]; start=body_start(m); out=b''; pos=start
    for f in sorted(facts[m],key=lambda f:f['declStart']['offset']):
        s,e=f['declStart']['offset'],f['declEnd']['offset']
        if s<pos: continue
        out+=b[pos:s]
        if f in keep_facts:
            lab=labels.get(id(f)) if labels else None
            rn=renames.get(id(f)) if renames else None
            kt=kept_decl_text(m,f,mode,lab,rn)
            if privatize and id(f) in privatize and not re.search(r'(?m)^\s*(?:@\[[^\]]*\]\s*)*private\b',kt):
                kt,nsub=re.subn(r'(?m)^(\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?)(theorem|lemma|def|abbrev|instance)\b',r'\1private \2',kt,count=1)
                assert nsub==1,('privatize failed',m,kt[:120])
            if mode=='sol':   # recorded local lemmas (a Mathlib lemma absent at the pin), emitted private just before their user
                for r in rows_in(m,f):
                    for pp in PROOF_PATCHES.get(r['userName'],[]):
                        if 'prepend' in pp:
                            kt=pp['prepend'].rstrip('\n')+'\n\n'+kt; APPLIED[CUR[0]].append(f"local lemma {pp['name']} ({r['userName'].split('.')[-1]})")
            out+=kt.encode()
        pos=e
    out+=b[pos:]
    t=out.decode('utf-8')
    lines=[]
    for ln in t.split('\n'):
        if ln.startswith('#print') or ln.startswith('#check') or ln.startswith('#eval'): continue
        ln=re.sub(r'^namespace BrandtBridge$','namespace RH',ln); ln=re.sub(r'^end BrandtBridge$','end RH',ln)
        ln=re.sub(r'^(namespace|end) BrandtBridge\.(?:Bridge\.)?',r'\1 RH.',ln)
        ln=re.sub(r'^namespace Bridge\.','namespace ',ln); ln=re.sub(r'^end Bridge\.','end ',ln)
        if ln.startswith('open ') or ln.startswith('open scoped '):
            ln=re.sub(r'\bBrandtBridge\.(?:Bridge\.)?','RH.',ln)
            ln=re.sub(r'(?<![.\w])Bridge\.','',ln)
            if avail_ns is not None:
                head,_,rest=ln.partition('open ')
                toks=rest.split(); suffix=''
                if toks and toks[-1]=='in': suffix=' in'; toks=toks[:-1]
                scoped=toks and toks[0]=='scoped'
                if scoped: toks=toks[1:]
                toks=[t for t in toks if not (strip_root(t) in ALL_PROJ_NS and strip_root(t) not in avail_ns)]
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
def HDR(src,what,u):
    return (f"-- GENERATED from new-physics/brandt_bridge/BrandtBridge/{src}.lean @ {UNIT_COMMIT[u]}\n"
  f"-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). {what}\n"
  f"-- Generator: scripts/pipeline/gen.py; config {CFGTAG(u)}.\n"
  "-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);\n"
  "-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).\n"
  "-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.\n")
written=[]; kept_differs=[]
def norm(t):
    """compare regenerated vs committed modulo the header comment, a Gate B closing line and its two imports"""
    ls=t.split('\n')
    while ls and ls[0].startswith('--'): ls.pop(0)
    ls=[l for l in ls if not (l=='import P2M.Util' or l.startswith('import Solutions.S_'))]
    return re.sub(r'by p2m_exact_reverting @P2MW\.S_\w+\.solution','by sorry','\n'.join(ls))
def write(rel,s):
    p=os.path.join(REPO,rel)
    if os.path.exists(p) and ('--only-new' in sys.argv or ('--solutions' in sys.argv and rel.startswith(('Theorems/','Definitions/')))):
        # never touch a committed statement or bundle: replan/ runs write only new stubs; node/ runs write only Solutions/
        if not rel.startswith('Solutions/') and norm(open(p,encoding='utf-8').read())!=norm(s): kept_differs.append(rel)
        return
    os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(s); written.append(rel)
def stub_is_sealed(nid):
    p=os.path.join(REPO,f'Theorems/Thm_{nid}.lean')
    if not os.path.exists(p): return False
    t=open(p,encoding='utf-8').read()
    return 'p2m_exact_reverting' in t and not re.search(r'by\s+sorry\s*$',t.rstrip()+'\n',re.M)
# ---------- Def bundles
bundle_deps={}; bundle_thm={}
for b,(m,names) in BUNDLES.items():
    if not active_bundle(b): continue
    fs=bundle_facts[b]; consts=[r['userName'] for f in fs for r in rows_in(m,f)]
    deps=set(); thm_imps=set()
    for c in consts:
        for d in byname[c]['typeDeps']+byname[c]['valueDeps']:
            if const2bundle.get(d)==b: continue
            if d in const2bundle:
                if not active_bundle(const2bundle[d]): raise SystemExit(f'{b}: {c} needs {d} of inactive bundle {const2bundle[d]}')
                deps.add(const2bundle[d])
            elif d in byname and byname[d]['kind']=='theorem':
                if d in NODESET:   # rule J2: a Definitions/ bundle may import a SEALED Theorems/ stub its body cites
                    if not stub_is_sealed(node_id(d)):
                        raise SystemExit(f'J2 REFUSED: bundle {b} ({c}) cites {mapname(d)}, whose stub Theorems/Thm_{node_id(d)}.lean is missing or still `by sorry`')
                    thm_imps.add(node_id(d))
                else: raise SystemExit(f'{b}: Def-embedded theorem {d} used by {c}')
            elif d in byname: raise SystemExit(f'{b}: def {c} depends on unbundled def {d}')
    bundle_deps[b]=sorted(deps); bundle_thm[b]=sorted(thm_imps)
    cl=[x for x in closure(m) if x!=m]
    bcap=BWAVE[b] if BUNIT[b]==LAST else None
    bimps=[x for x in bundles_of_modules(cl,bcap)]+[x for x in BUNDLE_ORDER[:BUNDLE_ORDER.index(b)] if BUNDLES[x][0]==m and (bcap is None or BUNIT[x]!=LAST or BWAVE[x]<=bcap)]
    avail=set().union(*[proj_namespaces(BUNDLES[x][0]) for x in bimps])|proj_namespaces(m)
    body=skeleton(m,fs,'def',avail_ns=avail)
    for d in deps: assert d in bimps,(b,d)
    imps=([f'import Definitions.{d}' for d in bimps]+[f'import Theorems.Thm_{t}' for t in sorted(thm_imps)]
          +[f'import {x}' for x in sorted(set(mathlib_imports(consts,True,True))|set(ns_imports(body)))])
    what=f"Def bundle {b}: "+', '.join(n.split('.')[-1] for n in names)+'.'
    if thm_imps: what+=f" Rule J2: imports the sealed statement stub(s) {', '.join('Thm_'+t for t in sorted(thm_imps))} its body cites."
    write(f'Definitions/{b}.lean',HDR(m,what,BUNIT[b])+'\n'.join(imps)+'\n\n'+body)
# ---------- Thm stubs
stub_deps={}; stub_thm={}
for n,label in NODES:
    if not active_node(n): continue
    m=modof(n); f=fact_of(n)
    tdeps=set(); thm=set()
    for d in byname[n]['typeDeps']:
        if d in const2bundle:
            if not active_bundle(const2bundle[d]): raise SystemExit(f'{n}: statement needs {d} of inactive bundle {const2bundle[d]}')
            tdeps.add(const2bundle[d])
        elif d in byname and byname[d]['kind']=='theorem':
            if d in NODESET and active_node(d): thm.add(node_id(d))   # Thm -> Thm: the statement cites a node theorem
            else: raise SystemExit(f'{n}: statement cites theorem {d}, which is not an active node')
    stub_deps[n]=sorted(tdeps); stub_thm[n]=sorted(thm)
    bimps=bundles_of_modules(closure(m),NWAVE[n] if NUNIT[n]==LAST else None)
    for d in tdeps: assert d in bimps,(n,d)
    avail=set().union(*[proj_namespaces(BUNDLES[x][0]) for x in bimps])|proj_namespaces(m)
    body=skeleton(m,[f],'stub',labels={id(f):label},avail_ns=avail)
    imps=(['import Architect']+[f'import Definitions.{d}' for d in bimps]+[f'import Theorems.Thm_{t}' for t in sorted(thm)]
          +[f'import {x}' for x in sorted(set(mathlib_imports([n],False,False))|set(ns_imports(body)))])
    what=f"statement stub of {n} as {mapname(n)} (proof cut at `:=`, `by sorry`)."
    if n in DECL_RENAMES: what+=f" Declaration renamed (decl_renames): `{n.split('.')[-1]}` -> `{mapname(n).split('.')[-1]}`."
    if thm: what+=f" Its statement cites the node theorem(s) {', '.join(sorted(thm))}: their stubs are imported."
    write(f'Theorems/Thm_{node_id(n)}.lean',HDR(m,what,NUNIT[n])+'\n'.join(imps)+'\n\n'+body)
json.dump({'units':UNITS,'wave':WAVE,
           'bundles':{b:{'module':m,'names':names,'unit':BUNIT[b],'wave':BWAVE[b],'deps':bundle_deps.get(b),'thm_imports':bundle_thm.get(b)} for b,(m,names) in BUNDLES.items() if active_bundle(b)},
           'nodes':{n:{'id':node_id(n),'name':mapname(n),'label':l,'unit':NUNIT[n],'wave':NWAVE[n],'module':modof(n),'lines':[fact_of(n)['declStart']['line'],fact_of(n)['declEnd']['line']],'bundles':stub_deps[n],'thm_imports':stub_thm[n]} for n,l in NODES if active_node(n)},
           'const2bundle':const2bundle},open(S+'/gen_plan.json','w'),indent=1,ensure_ascii=False)
print(len(written),'files written'); print('\n'.join('  + '+w for w in written))
print('existing files kept although regeneration differs:',len(kept_differs)); print('\n'.join('  ~ '+w for w in kept_differs))
print('unmapped source modules (dropped):',sorted(UNMAPPED))

# ======================================================================================================================
# Gate B half: one generated solution per node (unchanged from gen_unit2.py except for the per-unit commit in the header).
if '--solutions' in sys.argv:
    name2row={}
    for r in rows: name2row[r['name']]=r; name2row[r['userName']]=r
    def cls_of(n):
        r=name2row.get(n)
        if r is None: return None
        u=r['userName']
        if u in NODESET and active_node(u): return 'NODE'
        if u in const2bundle: return 'DEF'
        if r['kind']=='theorem': return 'INLINE'
        return 'DEF?'  # a def/structure outside every bundle
    def refs_in(n):
        """project constants referenced inside the declaration span of n (Stage 2 refs; catches rfl lemmas in simp sets)"""
        r=name2row[n]; m=modof(r['userName']); f=fact_of(r['userName'])
        s,e=f['declStart']['offset'],f['declEnd']['offset']
        out=set()
        for rf in refs[m]:
            if s<=rf['start']['offset'] and rf['end']['offset']<=e and rf['const'] in name2row:
                u=name2row[rf['const']]['userName']
                if u!=r['userName']: out.add(u)
        return out
    def inline_closure(n):
        inl=set(); nodes=set(); unbundled=set(); work=[n]; seen=set()
        while work:
            x=work.pop()
            if x in seen: continue
            seen.add(x)
            for d in refs_in(x)|set(byname[x]['valueDeps'])|set(byname[x]['typeDeps']):
                c=cls_of(d)
                if c=='NODE': nodes.add(name2row[d]['userName'])
                elif c=='INLINE':
                    u=name2row[d]['userName']
                    if u not in inl: inl.add(u); work.append(u)
                elif c=='DEF?': unbundled.add(d)
        return inl,nodes,unbundled
    sol_written=[]; sol_kept=[]; sol_drift=[]
    REGEN=set(x for x in (opt('--regen','') or '').split(',') if x)
    for n,label in NODES:
        if not active_node(n): continue
        m=modof(n); nid=node_id(n); CUR[0]=nid
        inl,nodedeps,unb=inline_closure(n)
        assert not unb, (n, unb)
        keep_by_mod=collections.defaultdict(list)
        for h in inl: keep_by_mod[modof(h)].append(fact_of(h))
        keep_by_mod[m].append(fact_of(n))
        order=[x for x in reversed(closure(m)) if x in keep_by_mod]
        for x in keep_by_mod:
            if x not in order: order.append(x)
        order=[x for x in order if x!=m]+[m]
        bimps=bundles_of_modules(closure(m),NWAVE[n] if NUNIT[n]==LAST else None)
        avail=set().union(*[proj_namespaces(BUNDLES[x][0]) for x in bimps])|set().union(*[proj_namespaces(x) for x in order])
        for d in nodedeps: avail|=proj_namespaces(modof(d))
        root_ns=set()
        for b in bimps: root_ns|=namespaces_in_text(open(os.path.join(REPO,f'Definitions/{b}.lean')).read())
        for d in nodedeps: root_ns|=namespaces_in_text(open(os.path.join(REPO,f'Theorems/Thm_{node_id(d)}.lean')).read())
        blocks=[]; declared=set(root_ns)
        for x in order:
            fs=[f for f in keep_by_mod[x] if f is not None]
            fs=list({id(f):f for f in fs}.values())
            nodef=fact_of(n)
            ren={id(nodef):(n,'_root_.P2MW.S_'+nid+'.solution')} if x==m else None
            priv={id(f) for f in fs if not (x==m and f is nodef)}
            blk=skeleton(x,fs,'sol',renames=ren,avail_ns=declared|proj_namespaces(x),privatize=priv)
            blocks.append(f"-- ---- from {x}.lean\n"+blk)
            declared|=namespaces_in_text(blk)
        consts=[n]+sorted(inl)
        mimps=sorted(set(mathlib_imports(consts,True,True))|set(ns_imports('\n'.join(blocks))))
        imps=[f'import Definitions.{b}' for b in bimps]+[f'import Theorems.Thm_{node_id(d)}' for d in sorted(nodedeps)]+[f'import {x}' for x in mimps]
        hdr=(f"-- GENERATED from new-physics/brandt_bridge/BrandtBridge/{m}.lean @ {UNIT_COMMIT[NUNIT[n]]} :: {n}\n"
             f"-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its\n"
             f"-- inline helpers {sorted(h.split('.')[-1] for h in inl)} (each module's skeleton kept: namespaces, variables, opens),\n"
             f"-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_{nid}.solution`;\n-- node dependencies imported as their Theorems/ stubs: {sorted(node_id(d) for d in nodedeps)}.\n"
             f"-- Generator: scripts/pipeline/gen.py; config {CFGTAG(NUNIT[n])}.\n"
             "-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.\n")
        body=hdr+'\n'.join(imps)+'\n\n'+'\n\n'.join(blocks)
        rel=f'Solutions/S_{nid}.lean'; p=os.path.join(REPO,rel)
        if os.path.exists(p) and not (NUNIT[n]==LAST and (WAVE is None or NWAVE[n]==WAVE)) and nid not in REGEN:
            # a sealed solution outside the active wave (earlier unit or earlier wave): never rewritten; reported if
            # regeneration would differ (drift check)
            (sol_kept if norm(open(p,encoding='utf-8').read())==norm(body) else sol_drift).append(rel); continue
        assert nid not in REGEN or os.path.exists(p),('--regen of a missing solution',nid)
        os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(body)
        sol_written.append((nid,sorted(inl),sorted(nodedeps),APPLIED.get(nid,[])))
    json.dump(sol_written,open(S+'/gen_solutions.json','w'),indent=1,ensure_ascii=False)
    print(len(sol_written),'solutions written (regenerated: '+', '.join(sorted(REGEN))+')')
    print('existing solutions outside the active wave kept, regeneration identical:',len(sol_kept))
    print('existing solutions outside the active wave kept although regeneration differs (drift):',len(sol_drift)); print('\n'.join('  ~ '+w for w in sol_drift))
    print('patches/renames applied:'); print('\n'.join(f'  {k}: {v}' for k,v in sorted(APPLIED.items()) if v))
