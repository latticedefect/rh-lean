"""Gate A half for a plan-kind unit whose modules have an `origin` (unit 10): the Definitions bundles (`external_bundles`,
each declaration verbatim with its docstring) and the Theorems/ stubs (each node's declaration verbatim up to `:=`, then
`by sorry`, `@[blueprint "<label>"]` inserted after its docstring), cut from the Stage 2 spans of the laid-out modules.

Usage: stubs_plan.py <scratch>/run <repo_root> --units unit10 [--labels <json>]
  <scratch>/run/<Module>/{decl_graph,used_mods,sketch_info}.jsonl as written by the unit's stage script; the laid-out
  module is <scratch>/src/<Module path>.lean (checked against config preamble + `lines` + `source_patches` + intake copy).
Rules (each mechanical): namespace/end/open lines and qualified reference texts through `namespace_renames`; a file holds
the source module's `namespace`, the top-level `open` and `variable` lines that precede the declaration(s), then the
declaration(s); imports = Architect (stubs) + the bundles whose declarations the text references (Stage 2 refs) + the
Mathlib modules of the kept constants (used-modules pass: type modules for stubs, type and value modules for bundles,
filtered to the pin) + (unit 12) the rh-lean modules (`Definitions.*`, `Theorems.*`) the same pass records, the rule gen.py's
plan kind applies to solutions: a source compiled against the frozen repository imports its bundles and sealed statements
as they are, never a copy (each must exist; a `Theorems.` module a bundle imports must be sealed, rule J2). A stub that
references another node theorem is refused (Thm -> Thm not needed here). Existing files are never overwritten."""
import json,os,re,sys
S,REPO=sys.argv[1:3]
def opt(n,d=None): return sys.argv[sys.argv.index(n)+1] if n in sys.argv else d
U=opt('--units'); C=json.load(open(os.path.join(REPO,'scripts/pipeline/units',U+'.json'),encoding='utf-8'))
PIN=os.path.join(REPO,'.lake/packages/mathlib'); NS=C.get('namespace_renames',{})
MOD={m['module']:m for m in C['modules']}
def jl(p): return [json.loads(l) for l in open(p,encoding='utf-8') if l.strip()]
def src(m):
    c=MOD[m]; t=open(os.path.join(REPO,c.get('root',C['source_root']),c['file']),'rb').read()
    if 'lines' in c: a,z=c['lines']; t=b''.join(t.splitlines(keepends=True)[a-1:z])
    if 'spans' in c: L=t.splitlines(keepends=True); t=b''.join(b''.join(L[a-1:z]) for a,z in c['spans'])   # unit 17: several 1-based inclusive spans of the copy, in order (a pasted duplicate left out)
    for k in c.get('source_patches',[]):
        assert t.count(k['old'].encode())==1,k['name']; t=t.replace(k['old'].encode(),k['new'].encode())
    b=c['preamble'].encode()+t
    assert open(os.path.join(S,'..','src',m.replace('.','/')+'.lean'),'rb').read()==b,('laid-out module differs',m)
    return b
TXT={};FACTS={};REFS={};ROWS={};USED={}
for m in MOD:
    TXT[m]=src(m); fs=jl(f'{S}/{m}/sketch_info.jsonl')
    FACTS[m]=[f for f in fs if f['kind']=='decl']; REFS[m]=[f for f in fs if f['kind']=='ref']
    ROWS[m]={r['userName']:r for r in jl(f'{S}/{m}/decl_graph.jsonl')}; USED[m]={u['name']:u for u in jl(f'{S}/{m}/used_mods.jsonl')}
def nsren(t):
    for o,n in NS.items():
        if t==o or t.startswith(o+'.'): return n+t[len(o):]
    return t
def fact(m,n):
    r=ROWS[m][n]; g=[f for f in FACTS[m] if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]; assert len(g)==1,(m,n); return g[0]
def parent(R,x):
    if x.startswith('_private.') and '.0.' in x: x=x.split('.0.',1)[1]   # unit 38: a private constant is its plain row
    while x in R and R[x]['startLine']==0 and '.' in x: x=x.rsplit('.',1)[0]
    return x if x in R and R[x]['startLine']>0 else None
D2B={}
for b,v in C['external_bundles'].items():
    for m,n in v['decls']: D2B[n]=b
NODES={v['src']:v for v in C['nodes']}
IB=C.get('imported_bundles',{})   # unit 35: {source name: bundle} of definitions frozen by an EARLIER unit (sealed bundles), used here through an
# imported module of that unit (no copy in this unit's sources): a statement that names one imports that bundle
D2B.update(IB)
def text(m,f,end):   # declaration text [declStart, end) with qualified references renamed; returns (text, referenced consts)
    b=TXT[m]; s=f['declStart']['offset']; seg=b[s:end]; ed={}; cs=set()
    for r in REFS[m]:
        a,z=r['start']['offset'],r['end']['offset']
        if not (s<=a and z<=end): continue
        c=parent(ROWS[m],r['const'])
        if c: cs.add(c)
        elif r['const'] in IB: cs.add(r['const'])   # unit 35
        t=b[a:z].decode('utf-8'); nt=t if t in NS else nsren(t)   # unit 11: a reference spelled exactly as a renamed namespace is a constant: kept
        if nt!=t: ed[(a-s,z-s)]=nt.encode()
    for (a,z),rp in sorted(ed.items(),reverse=True): seg=seg[:a]+rp+seg[z:]
    s=seg.decode('utf-8')
    for o,n in NS.items(): s=s.replace('_root_.'+o+'.','_root_.'+n+'.')   # unit 37: `def _root_.RH.Plans.X.f` keeps up with its namespace
    return s,cs
SCOPED=bool(C.get('scoped_context'))   # unit 17 (config `scoped_context`): sources with nested namespaces and many closed sections
def scoped_context(m,upto):   # unit 17: the namespaces and sections still open at `upto` (nesting-aware), and the open / variable
    # (with its indented continuation lines) / universe lines of those open scopes only, in order; `... in` prefixes skipped
    full=TXT[m][:upto].decode('utf-8'); cs=comments(full); pos=0; root=[]; st=[]; cont=False
    for ln in full.split('\n'):
        inc=any(a<=pos<z for a,z in cs); pos+=len(ln)+1
        if inc: cont=False; continue
        tgt=st[-1][2] if st else root
        if cont=='open' and ln[:1] in (' ','\t') and ln.strip(): tgt[-1]+=' '+' '.join(nsren(x) for x in ln.split()); continue   # unit 35: an `open` continued on indented lines
        if cont and ln[:1] in (' ','\t') and ln.strip(): tgt[-1]+='\n'+ln; continue
        cont=False
        mm=re.match(r'^namespace (\S+)\s*$',ln); ms=re.match(r'^(noncomputable )?section\b',ln)
        if mm: st.append(('ns',mm.group(1),[]))
        elif ms: st.append(('sec',None,['noncomputable section'] if ms.group(1) else []))
        elif re.match(r'^end\b',ln):
            me=re.match(r'^end\s+(\S+)',ln); k=len(me.group(1).split('.')) if me else 1   # `end A.B` closes the components A, B
            while k>0 and st:   # unit 38: a `namespace A.B.C` is one entry with three components (counting entries closed the outer namespace too)
                e=st.pop(); k-=len(e[1].split('.')) if e[0]=='ns' else 1
        elif ln.rstrip().endswith(' in'): continue
        elif ln.startswith('open '): tgt.append('open '+' '.join(nsren(x) for x in ln[5:].split())); cont='open'
        elif ln.startswith('variable '): tgt.append(ln.rstrip()); cont=True
        elif ln.startswith('universe '): tgt.append(ln.rstrip())
        elif ln.startswith(('include ','omit ')) and not ln.rstrip().endswith(' in'): tgt.append(ln.rstrip())   # unit 29: a scope-level `include n` keeps a variable in the statements below it
    ns=nsren('.'.join(x[1] for x in st if x[0]=='ns')) if any(x[0]=='ns' for x in st) else ''
    lines=[]
    for x in root+[y for e in st for y in e[2]]:
        if x=='noncomputable section' and x in lines: continue
        lines.append(x)
    return ns,lines
def context(m,upto,frm=0):   # the module's namespace line before `upto`; the top-level open/variable lines in [frm, upto)
    if SCOPED: return scoped_context(m,upto)
    full=TXT[m][:upto].decode('utf-8'); cs=comments(full)   # unit 11: a line that starts inside a comment or docstring is not a command
    def code(lo):
        pos=lo; out=[]
        for ln in full[lo:].split('\n'):
            if not any(a<=pos<z for a,z in cs): out.append(ln)
            pos+=len(ln)+1
        return out
    ns=None
    for ln in code(0):
        mm=re.match(r'^namespace (\S+)\s*$',ln)
        if mm: ns=nsren(mm.group(1))
    f0=len(TXT[m][:frm].decode('utf-8')); lines=[]
    for ln in code(f0):
        if re.match(r'^namespace (\S+)\s*$',ln): continue
        if ln.startswith('open ') and not ln.rstrip().endswith(' in'): lines.append('open '+' '.join(nsren(x) for x in ln[5:].split()))
        elif ln.startswith('variable '): lines.append(ln)
        elif re.match(r'^noncomputable section\s*$',ln): lines.append('noncomputable section') if 'noncomputable section' not in lines else None
    return ns,lines
def mathlib(m,names,values):
    out=set()
    for n in names:
        u=USED[m].get(n)
        if not u: continue
        for mo in set(u['typeMods'])|(set(u['valueMods']) if values else set()):
            if mo.startswith('Mathlib.') and not mo.startswith('Mathlib.Tactic') and os.path.exists(os.path.join(PIN,mo.replace('.','/')+'.lean')): out.add(mo)
            elif mo.startswith(('Definitions.','Theorems.')):   # unit 12: the rh-lean modules of the kept constants (as gen.py's plan kind)
                p=os.path.join(REPO,mo.replace('.','/')+'.lean'); assert os.path.exists(p),('rh-lean module missing',mo)
                if values and mo.startswith('Theorems.'): assert not re.search(r'by\s+sorry\s*$',open(p,encoding='utf-8').read(),re.M),('J2: a bundle imports an open statement',mo)
                out.add(mo)
            elif mo.startswith('Vendor.FLT.Theorems.') and values:   # unit 33: a bundle whose proofs use a sealed vendored FLT theorem imports its statement (sealed: it has its closing line, as rule J2)
                p=os.path.join(REPO,mo.replace('.','/')+'.lean'); assert os.path.exists(p) and 'p2m_exact_reverting' in open(p,encoding='utf-8').read(),('J2: a bundle imports an open vendored FLT statement',mo); out.add(mo)
            elif values and mo.startswith('Vendor.') and not mo.startswith('Vendor.FLT.'):   # unit 38: e.g. zerosBall's value uses Hadamard's xiZeros_finite_norm_le
                assert os.path.exists(os.path.join(REPO,mo.replace('.','/')+'.lean')),('vendored module missing',mo); out.add(mo)
            elif mo.startswith('Vendor.FLT.Definitions.'):   # unit 18: a statement over Anthropic FLT's vendored definitions (library code under Vendor/FLT) imports them as they are
                assert os.path.exists(os.path.join(REPO,mo.replace('.','/')+'.lean')),('vendored FLT module missing',mo); out.add(mo)
    return sorted(out)
SCAN=re.compile(r'\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|maxHeartbeats|maxRecDepth|\bsorry\b')
def comments(t):   # comment spans of t: `--` to end of line, `/- -/` nested (doc comments too); string literals skipped
    out=[]; i=0; n=len(t)
    while i<n:
        if t[i]=='"':
            i+=1
            while i<n and t[i]!='"': i+=2 if t[i]=='\\' else 1
            i+=1
        elif t.startswith('--',i): j=t.find('\n',i); j=n if j==-1 else j; out.append((i,j)); i=j
        elif t.startswith('/-',i):
            d=0; j=i
            while j<n:
                if t.startswith('/-',j): d+=1; j+=2
                elif t.startswith('-/',j):
                    d-=1; j+=2
                    if d==0: break
                else: j+=1
            out.append((i,j)); i=j
        else: i+=1
    return out
def scrub(t):   # unit 11: a comment or docstring that spells a word the forbidden scan reads is dropped (its line too, if it stood alone)
    k=0
    for a,z in reversed(comments(t)):
        if not SCAN.search(t[a:z]): continue
        k+=1; ls=t.rfind('\n',0,a)+1
        while a>ls and t[a-1] in ' \t': a-=1
        if a==ls and (z==len(t) or t[z]=='\n'): z=min(z+1,len(t))
        t=t[:a]+t[z:]
    return t,k
def hdr(kind,m,names,dropped=0):   # unit 11: a module without `origin` is a plan code block (cites plan@plan_commit section); `root` per module
    c=MOD[m]
    return (f"-- GENERATED {kind} from "+(f"{c['origin']}@{c['origin_commit']}" if 'origin' in c else f"{c['plan']}@{c['plan_commit']} {c['section']}")+f" :: {', '.join(names)}\n"
            f"-- (intake copy {c.get('root',C['source_root'])}/{c['file']}; laid out at the pin as module {m} = config preamble +"
            +(f" lines {c['lines'][0]}-{c['lines'][1]} of" if 'lines' in c else '')+(f" lines {', '.join(f'{a}-{z}' for a,z in c['spans'])} of" if 'spans' in c else '')+" the copy"+(" with its recorded source patches" if c.get('source_patches') else '')+").\n"
            f"-- Generator: scripts/pipeline/stubs_plan.py --units {U} (Stage 2 spans; "+('namespaces '+', '.join(f'`{o}` -> `{n}`' for o,n in NS.items()) if NS else 'no namespace renames')+").\n"
            +(f"-- {dropped} comment(s)/docstring(s) of the source dropped: they spell a word the forbidden scan reads.\n" if dropped else '')+
            "-- Do not edit; frozen at Gate A.\n")
def write(rel,s):
    p=os.path.join(REPO,rel)
    if os.path.exists(p): print('  exists, kept:',rel); return
    os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(s); print('  +',rel)
PROJ=tuple(set(NS.values()))
NS_IMPORT={'Polynomial':'Mathlib.Algebra.Polynomial.Basic','Matrix':'Mathlib.LinearAlgebra.Matrix.Defs','ArithmeticFunction':'Mathlib.NumberTheory.ArithmeticFunction.Defs',
    'Complex':'Mathlib.Data.Complex.Basic','Real':'Mathlib.Data.Real.Basic','Filter':'Mathlib.Order.Filter.Basic','Topology':'Mathlib.Topology.Defs.Filter',
    'MeasureTheory':'Mathlib.MeasureTheory.Measure.MeasureSpaceDef','Finset':'Mathlib.Data.Finset.Defs'}
if SCOPED: NS_IMPORT.update({'LinearAlgebra.Projectivization':'Mathlib.LinearAlgebra.Projectivization.Basic','MatrixGroups':'Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup',
    'IsDedekindDomain':'Mathlib.RingTheory.DedekindDomain.AdicValuation','NumberField':'Mathlib.NumberTheory.NumberField.Basic','TensorProduct':'Mathlib.LinearAlgebra.TensorProduct.Basic',
    'Quaternion':'Mathlib.Algebra.Quaternion','Pointwise':'Mathlib.Algebra.Group.Pointwise.Set.Basic','WeierstrassCurve.Affine':'Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point','Subgroup':'Mathlib.Algebra.Group.Subgroup.Defs'})   # unit 17
def ns_imports(body):   # a Mathlib namespace an `open` line names must exist: import its front door
    out=set()
    for ln in body.split('\n'):
        if ln.startswith('open '):
            for k in ln[5:].split():
                if k in NS_IMPORT: assert os.path.exists(os.path.join(PIN,NS_IMPORT[k].replace('.','/')+'.lean')),k; out.add(NS_IMPORT[k])
                elif SCOPED and k in VENDOR_NS_IMPORT: assert os.path.exists(os.path.join(REPO,VENDOR_NS_IMPORT[k].replace('.','/')+'.lean')),k; out.add(VENDOR_NS_IMPORT[k])
    if SCOPED:   # unit 23: a notation is syntax, not a constant, so the used-modules pass never records its module: `!![` (Matrix.of
        # rows) needs its front door. No earlier scoped-context file spells it, so earlier units regenerate unchanged.
        code=body
        for a,z in reversed(comments(body)): code=code[:a]+code[z:]
        for tok,mo in NOTATION_IMPORT.items():
            if tok in code: assert os.path.exists(os.path.join(PIN,mo.replace('.','/')+'.lean')),mo; out.add(mo)
    return out
NOTATION_IMPORT={'!![':'Mathlib.LinearAlgebra.Matrix.Notation'}
NS_IMPORT['goldenRatio']='Mathlib.NumberTheory.Real.GoldenRatio'   # unit 40: `open scoped goldenRatio` (φ, ψ) needs the module declaring the scoped notation
NS_IMPORT['ArithmeticFunction.vonMangoldt']='Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt'   # unit 49: `open scoped ArithmeticFunction.vonMangoldt` (Λ), the same
if SCOPED: NS_IMPORT.update({'SchwartzMap':'Mathlib.Analysis.Distribution.SchwartzSpace.Basic','FourierTransform':'Mathlib.Analysis.Fourier.Notation'})   # unit 23 wave 2
VENDOR_NS_IMPORT={'ModularCurve':'Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials'}   # unit 23 wave 2: a namespace only Anthropic FLT's vendored definitions declare (library code under Vendor/FLT)
PNS={'.'.join(q[:i]) for m in ROWS for u in ROWS[m] for q in [nsren(u).split('.')] for i in range(1,len(q))}   # unit 11: every project namespace (prefixes of the Stage 1 names)
def cands(ns,k):   # what `open k` inside `namespace ns` can name: ns.k, its parents' .k, and k itself
    q=ns.split('.'); return [('.'.join(q[:i])+'.'+k) for i in range(len(q),0,-1)]+[k]
def projns(ns,k): return k.startswith(PROJ) or any(c in PNS or c in RNS for c in cands(ns,k))
if SCOPED:   # unit 17: a namespace the project shares with Mathlib (Matrix, QuaternionAlgebra, WeierstrassCurve, ...) always exists: only RH.* names count as project namespaces
    PROJ_ROOTS=('DesertTargetAudit',)   # unit 62: Seth Schultz's namespace is a project namespace too (no Mathlib namespace has this root)
    def projns(ns,k): return any((c in PNS or c in RNS) and (c=='RH' or c.startswith('RH.') or c.split('.')[0] in PROJ_ROOTS) for c in cands(ns,k))   # unit 11: relative names of project namespaces too; unit 12: and the repository's RH namespaces
def wrap(ns,ctx,body,avail=None):   # avail: project namespaces the imports provide (open tokens naming any other are dropped)
    nc='noncomputable section' in ctx; ctx=[x for x in ctx if x!='noncomputable section']
    if avail is not None:
        out=[]
        for x in ctx:
            if x.startswith('open '):
                toks=[k for k in x[5:].split() if not (projns(ns,k) and not any(c in avail for c in cands(ns,k)))]
                if toks: out.append('open '+' '.join(toks))
            else: out.append(x)
        ctx=out
    inner=(('\n'.join(ctx)+'\n\n') if ctx else '')+(('noncomputable section\n\n'+body.rstrip()+'\n\nend\n') if nc else body.rstrip()+'\n')
    return f'namespace {ns}\n\n'+inner+f'\nend {ns}\n'
def wrap_scoped(ns,ctx,body,avail):   # unit 17: one declaration in its own `section ... end` (its scoped context only), inside its namespace if any
    nc='noncomputable section' in ctx; ctx=[x for x in ctx if x!='noncomputable section']; out=[]
    for x in ctx:
        if x.startswith('open '):
            ex=re.match(r'^open (\S+) (\(.*\))$',x)   # unit 35: `open X (a b)` opens names of X: kept or dropped whole
            if ex:
                k=ex.group(1)
                if not (projns(ns,k) and not any(c in avail for c in cands(ns,k))): out.append(x)
                continue
            toks=[k for k in x[5:].split() if not (projns(ns,k) and not any(c in avail for c in cands(ns,k)))]
            if toks and toks!=['scoped']: out.append('open '+' '.join(toks))
        else: out.append(x)
    def _keep_open_in(m):   # unit 40: an `open X in` prefix on a declaration names a namespace the imports may not declare (the source
        # opened it without using it, so the used-modules pass records no import): drop the project namespaces not available
        toks=[k for k in m.group(1).split() if not (projns(ns,k) and not any(c in avail for c in cands(ns,k)))]
        return ('open '+' '.join(toks)+' in\n') if toks else ''
    body=re.sub(r'^open ((?:[^\n(]|\([^)]*\))*?) in\n',_keep_open_in,body,flags=re.M)
    inner=('noncomputable section\n' if nc else 'section\n')+(('\n'.join(out)+'\n') if out else '')+'\n'+body.rstrip()+'\n\nend\n'
    return (f'namespace {ns}\n\n'+inner+f'\nend {ns}\n') if ns else inner
def repo_ns(mods):   # unit 12: the namespaces the imported rh-lean modules declare (nesting-aware; with their prefixes)
    out=set()
    for mo in mods:
        if not mo.startswith(('Definitions.','Theorems.','Vendor.')): continue   # unit 42: an imported vendored module's namespaces too (`open RH.Thesis.Polya.HZero in`)
        st=[]
        for ln in open(os.path.join(REPO,mo.replace('.','/')+'.lean'),encoding='utf-8').read().split('\n'):
            mm=re.match(r'^namespace (\S+)\s*$',ln)
            if mm: st.append(mm.group(1)); q='.'.join(x for x in st if x).split('.'); out|={'.'.join(q[:i]) for i in range(1,len(q)+1)}
            elif re.match(r'^(noncomputable )?section\b',ln): st.append(None)
            elif re.match(r'^end\b',ln) and st: st.pop()
    return out
# unit 12: the RH namespaces the repository's Definitions/ and Theorems/ declare: an `open` of one is kept only if the file's
# imports declare it (as for a project namespace); Mathlib namespaces are never in this set
RNS={x for x in repo_ns([d+'.'+f[:-5] for d in ('Definitions','Theorems') for f in sorted(os.listdir(os.path.join(REPO,d))) if f.endswith('.lean')]) if x=='RH' or x.startswith('RH.')}
# --- bundles
BNS={}; BREPO={}
for b in set(IB.values()): BNS[b]=repo_ns(['Definitions.'+b]); BREPO[b]={'Definitions.'+b}   # unit 35: an imported sealed bundle's namespaces
MORD={c['module']:i for i,c in enumerate(C['modules'])}
TACTICS=['Mathlib.Tactic.Linarith','Mathlib.Tactic.NormNum','Mathlib.Tactic.Ring','Mathlib.Tactic.Positivity','Mathlib.Tactic.LinearCombination','Mathlib.Tactic.FieldSimp',
    'Mathlib.Tactic.FunProp','Mathlib.Tactic.GCongr','Mathlib.Tactic.Push','Mathlib.Tactic.Set','Mathlib.Tactic.SimpRw','Mathlib.Tactic.Convert','Mathlib.Tactic.ByContra']
for b,v in (C['external_bundles'].items() if SCOPED else []):   # unit 17: each declaration with its own scoped context, in module then source order
    fs=sorted({(m,fact(m,n)['declStart']['offset']):(m,fact(m,n)) for m,n in v['decls']}.items(),key=lambda kv:(MORD[kv[0][0]],kv[0][1])); imps=set(); deps=set(); blocks=[]
    for (m,_),(m,f) in fs:
        t,cs=text(m,f,f['declEnd']['offset']); t=re.sub(r'^((?:@\[[^\]]*\]\s*)?(?:/--(?:.|\n)*?-/\s*)?(?:@\[[^\]]*\]\s*)?)private ',r'\1',t,count=1)   # unit 38
        # unit 29: the `attribute [instance] S.f ...` line(s) right after a structure S (fields declared `[f : C]`) belong with it:
        # without them a statement over S cannot synthesize the field instances. Only lines whose targets all start with `S.`.
        nm0=[n for mm,n in v['decls'] if mm==m and fact(mm,n) is f and ROWS[m][n]['kind']=='inductive']
        if nm0:
            am=re.match(r'(?:[ \t]*\n)*((?:attribute \[instance\][^\n]*\n)+)',TXT[m][f['declEnd']['offset']:f['declEnd']['offset']+800].decode('utf-8','ignore'))
            if am:
                sh=nm0[0].rsplit('.',1)[-1]
                al=[ln for ln in am.group(1).rstrip('\n').split('\n') if all(x.startswith(sh+'.') for x in ln[len('attribute [instance]'):].split())]
                if al: t=t.rstrip()+'\n\n'+'\n'.join(al)
        deps|={D2B[c] for c in cs if c in D2B and D2B[c]!=b}
        for c in {c for c in cs if c in NODES}:   # rule J2 (unit 17 wave 2): a bundle may cite a node theorem only once it is sealed; it imports the sealed statement
            th=f"Theorems/Thm_{NODES[c].get('id',NODES[c]['rh'].replace('.','_'))}"; p=os.path.join(REPO,th+'.lean')
            assert NODES[c].get('wave',1)<v.get('wave',1) and os.path.exists(p) and 'p2m_exact_reverting' in open(p,encoding='utf-8').read(),('J2: bundle cites an unsealed node',b,c)
            imps.add(th.replace('/','.')); BREPO.setdefault(b,set()).add(th.replace('/','.'))
        ns,ctx=context(m,f['declStart']['offset']); blocks.append((ns,ctx,t))
        nm=[n for mm,n in v['decls'] if mm==m and fact(mm,n) is f]
        sd={parent(ROWS[m],d) for n in nm for d in ROWS[m][n]['typeDeps']+ROWS[m][n]['valueDeps']}   # unit 17: instances are cited by no source text: Stage 1 deps too
        deps|={D2B[c] for c in sd if c in D2B and D2B[c]!=b}
        ml=set(mathlib(m,[r for r in ROWS[m] if any(r==n or r.startswith(n+'.') for n in nm)],True)); imps|=ml
        BREPO.setdefault(b,set()).update(x for x in ml if x.startswith(('Definitions.','Theorems.','Vendor.')))
    BNS[b]={ns for ns,_,_ in blocks if ns}
    av=set(BNS[b]).union(*[BNS[d] for d in deps]); av|={'.'.join(a.split('.')[:i]) for a in av for i in range(1,len(a.split('.'))+1)}
    av|=repo_ns(BREPO[b].union(*[BREPO.get(d,set()) for d in deps]))
    body='\n'.join(wrap_scoped(ns,ctx,t,av) for ns,ctx,t in blocks); imps|=ns_imports(body); body,nd=scrub(body)
    imps|={x for x in TACTICS if os.path.exists(os.path.join(PIN,x.replace('.','/')+'.lean'))}   # unit 17: a bundle with tactic proofs (unit fields, instance fields) gets gen.py's tactic front doors
    write(f'Definitions/{b}.lean',hdr('definitions',v['decls'][0][0],[n for _,n in v['decls']],nd)+''.join(f'import Definitions.{d}\n' for d in sorted(deps))+''.join(f'import {x}\n' for x in sorted(imps))+'\n'+body)
for b,v in ([] if SCOPED else C['external_bundles'].items()):
    bymod={}
    for m,n in v['decls']: bymod.setdefault(m,[]).append(n)
    bodies=[]; imps=set(); deps=set()
    for m,ns_ in bymod.items():
        fs=sorted({id(fact(m,n)):fact(m,n) for n in ns_}.values(),key=lambda f:f['declStart']['offset']); parts=[]; prev=None
        for f in fs:
            t,cs=text(m,f,f['declEnd']['offset'])
            if prev is not None:
                extra=[x for x in context(m,f['declStart']['offset'],prev)[1] if x!='noncomputable section']
                if extra: t='\n'.join(extra)+'\n\n'+t
            parts.append(t); prev=f['declEnd']['offset']
            deps|={D2B[c] for c in cs if c in D2B and D2B[c]!=b}
            assert not ({c for c in cs if c in NODES}),('bundle cites a node',b)
        ns,ctx=context(m,fs[0]['declStart']['offset'])
        ml=set(mathlib(m,[r for r in ROWS[m] if any(r==n or r.startswith(n+'.') for n in ns_)],True)); imps|=ml
        BREPO.setdefault(b,set()).update(x for x in ml if x.startswith(('Definitions.','Theorems.','Vendor.')))
        av={ns}|BNS.get(b,set()); av=av.union(*[BNS[d] for d in deps]); av|={'.'.join(a.split('.')[:i]) for a in av for i in range(1,len(a.split('.'))+1)}   # unit 11: a bundle's open tokens filtered like a stub's (the body's namespaces so far + imported bundles')
        av|=repo_ns(BREPO[b].union(*[BREPO.get(d,set()) for d in deps]))   # unit 12: + the namespaces of the imported rh-lean modules
        bodies.append(wrap(ns,ctx,'\n\n'.join(parts),av)); BNS.setdefault(b,set()).add(ns)
    body,nd='\n'.join(bodies),0; imps|=ns_imports(body); body,nd=scrub(body)
    write(f'Definitions/{b}.lean',hdr('definitions',v['decls'][0][0],[n for _,n in v['decls']],nd)+''.join(f'import Definitions.{d}\n' for d in sorted(deps))+''.join(f'import {x}\n' for x in sorted(imps))+'\n'+body)
# --- stubs
LAB=json.load(open(opt('--labels'))) if opt('--labels') else {}
for v in C['nodes']:
    m=v['module']; n=v['src']; f=fact(m,n); nid=v.get('id',v['rh'].replace('.','_'))
    t,cs=text(m,f,f['valStart']['offset'])
    assert not ({c for c in cs if c in NODES and c!=n}),('stub cites a node theorem',n)
    lab=LAB.get(v['rh'],'thm:'+re.sub(r'[^a-z0-9]+','-',v['rh'].lower().replace('rh.thesis.','thesis-')).strip('-'))
    # unit 37: `include h in` / `omit h in` / `open X in` / `set_option o v in` written ABOVE the docstring is outside the
    # declaration's Stage 2 span: carry those lines (they change the statement: an included variable is a hypothesis)
    _pre=TXT[m][:f['declStart']['offset']].decode('utf-8').split('\n')[:-1]; _lead=[]
    while _pre and re.match(r'^(include|omit|open|set_option) [^\n]* in\s*$',_pre[-1]): _lead.insert(0,_pre.pop())
    if _lead: t='\n'.join(_lead)+'\n'+t
    DOC=C.get('docstrings',{}).get(n)   # unit 36 (Tom: "making sure the docstrings aren't poisoned"): a reviewed docstring replaces the source's
    if f['docstring'] and DOC is not None:
        k=f['docstring']['end']['offset']-f['declStart']['offset']; bt=TXT[m][f['declStart']['offset']:f['valStart']['offset']]
        ds=f['docstring']['start']['offset']-f['declStart']['offset']   # text between the declaration start and its docstring (`include h in`): kept
        t=''.join(l+'\n' for l in _lead)+bt[:ds].decode('utf-8')+f'/-- {DOC} -/\n@[blueprint "{lab}"]\n'+text(m,f,f['valStart']['offset'])[0][len(bt[:k].decode('utf-8')):].lstrip('\n')
    elif f['docstring']:
        k=f['docstring']['end']['offset']-f['declStart']['offset']; bt=TXT[m][f['declStart']['offset']:f['valStart']['offset']]
        t=''.join(l+'\n' for l in _lead)+bt[:k].decode('utf-8')+f'\n@[blueprint "{lab}"]'+text(m,f,f['valStart']['offset'])[0][len(bt[:k].decode('utf-8')):]
    elif DOC is not None:   # after any leading `open ... in` / `set_option ... in` lines: a docstring must sit on the declaration
        pre=re.match(r'((?:(?:open|set_option|include|omit) [^\n]* in\n)*)',t).group(1); t=pre+f'/-- {DOC} -/\n@[blueprint "{lab}"]\n'+t[len(pre):]
    elif SCOPED and DOC is None:   # unit 17: after any leading `open ... in` / `set_option ... in` lines; merged into an existing attribute list
        pre=re.match(r'((?:(?:open|set_option|include|omit) [^\n]* in\n)*)',t).group(1); t=pre+f'@[blueprint "{lab}"]\n'+t[len(pre):]
    elif DOC is None: t=f'@[blueprint "{lab}"]\n'+t
    if SCOPED: t=re.sub(r'@\[blueprint ("[^"]*")\]\s*@\[',r'@[blueprint \1, ',t,count=1)
    assert not t.lstrip().startswith('@[') or t.count('@[')==1,('attribute merge not implemented',n)
    if SCOPED:   # unit 23 wave 2: a leading `open X in` names a namespace, not a constant, so Stage 2 records no reference for it: rename its tokens too
        t=re.sub(r'^open ([^\n]*) in$',lambda mm:'open '+' '.join(nsren(x) for x in mm.group(1).split())+' in',t,flags=re.M)
    t,nd=scrub(t); t=t.rstrip()+' := by sorry'
    bs=sorted({D2B[c] for c in cs if c in D2B}|({D2B[c] for c in (parent(ROWS[m],d) for d in ROWS[m][n]['typeDeps']) if c in D2B} if SCOPED else set()))   # unit 17: + Stage 1 type deps (instances)
    ns,ctx=context(m,f['declStart']['offset'])
    av=set().union(set(),*[BNS[x] for x in bs]); av|={'.'.join(a.split('.')[:i]) for a in av for i in range(1,len(a.split('.'))+1)}
    ml=set(mathlib(m,[n],False)); av|=repo_ns(ml.union(*[BREPO.get(x,set()) for x in bs]))   # unit 12: + the namespaces of the imported rh-lean modules
    body=wrap_scoped(ns,ctx,t,av) if SCOPED else wrap(ns,ctx,t,av)
    write(f'Theorems/Thm_{nid}.lean',hdr('statement',m,[n],nd)+'import Architect\n'+''.join(f'import Definitions.{x}\n' for x in bs)+''.join(f'import {x}\n' for x in sorted(ml|ns_imports(body)))+'\n'+body)
