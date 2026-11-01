"""The generator, generalised from gen_unit2.py (kept unchanged for the record): Def bundles (per concept), Thm stubs and
Solutions by skeleton subtraction from the Stage 1/2 facts, driven by per-unit JSON configurations.

Usage: gen.py <scratch> <source_root> <repo_root> <commit> --units unit2,unit3 [--wave N] [--only-new] [--solutions]
       gen.py <scratch> intake/raw/prove2me/<cluster> <repo_root> p2m --units unit6 [--only-new] [--solutions]   (a unit whose
            config says "source_kind": "p2m": per-declaration Prove2me copies; each header cites the node's submission id)
       gen.py <scratch> intake/raw/openai_bridge/lean <repo_root> <commit> --units unit7 [--only-new] [--solutions]   (a unit whose
            config says "source_kind": "oai": OpenAI's tree layout OAI/<Path>/<M>.lean; see the oai block below)
       gen.py <scratch>/run intake/raw/plans_<date> <repo_root> plan --units unit9 --solutions   (a unit whose config says
            "source_kind": "plan": verbatim plan code blocks compiled with a config preamble; see the plan block below)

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
# ---------- P2M-shaped sources (a unit config with "source_kind": "p2m"; unit 6). The BrandtBridge path below is untouched.
# The source root holds one intake copy per declaration (a provenance header, then the platform's text byte for byte after
# the config's `header_marker`): <definition>.lean, <theorem>.statement.lean (preamble + formal_statement), <theorem>.lean
# (the first ACCEPTED solution). Stage 1/2 (<scratch>/decl_graph.jsonl, used_mods.jsonl, sketch_info.<Module>.jsonl) were run
# on these copies laid out as the platform's modules (Definitions.Def_<definition>, Theorems.Thm_<slug>, Solutions.S_<slug>,
# slug = the P2M name with dots -> underscores), so every Stage 2 offset is an offset into the intake file. The "commit" cited
# in a header is the node's P2M submission id (the definition's id for a bundle); the <commit> argument is not used.
# Rules (each one mechanical, each one reported per file): the statement stub is the platform statement with `@[blueprint]`
# inserted before its declaration; the solution is the platform solution with every declaration not reached from `solution`
# dropped (Stage 1 value/type deps + Stage 2 refs, closure inside the file), helpers kept where they are (they already sit in
# the per-file namespace P2MW.S_<id>); `root_renames` (whole-token namespace roots, also in namespace/end/open lines and in
# the p2m_* plumbing strings), `decl_renames` (identifier-exact), module slugs S_/Thm_<slug> -> S_/Thm_<id>; the config's
# `dropped_set_options`, `#print axioms` lines and the trailing `export P2MW.S_... (solution)` are removed; imports: Mathlib
# modules named by the source are kept, `import Mathlib` becomes the Mathlib modules of the kept constants (+ tactic front
# doors + `extra_imports`, a recorded repair), `module_renames` apply, a Theorems/ import is kept only if the kept text uses it.
if CFG[LAST].get('source_kind')=='p2m':
    assert len(UNITS)==1,'a p2m unit is generated on its own (--units <unit>)'
    PC=CFG[LAST]; MARKB=(PC['header_marker']+'\n').encode()
    SROOT=SRC if os.path.isabs(SRC) else os.path.join(REPO,SRC)
    p2m_rows=[json.loads(l) for l in open(S+'/decl_graph.jsonl') if l.strip()]
    p2m_used={}
    for l in open(S+'/used_mods.jsonl'):
        if l.strip(): u=json.loads(l); p2m_used[u['name']]=u
    def p2m_facts(mod):
        fs=[];rs=[]
        for l in open(f'{S}/sketch_info.{mod}.jsonl'):
            if l.strip(): f=json.loads(l); (fs if f['kind']=='decl' else rs).append(f)
        return fs,rs
    def p2m_read(fn):
        b=open(os.path.join(SROOT,fn),'rb').read(); i=b.index(MARKB)+len(MARKB); return b,i
    P_NODES=[v for v in PC['nodes'] if WAVE is None or v.get('wave',1)<=WAVE]
    SLUG2ID={v['src'].replace('.','_'):v['rh'].replace('.','_') for v in PC['nodes']}
    STUB2NODE={v['src']:v for v in PC['nodes']}
    DROP_RE=re.compile(r'^[ \t]*set_option[ \t]+('+'|'.join(re.escape(o) for o in PC.get('dropped_set_options',[]))+r')[ \t]+\S+[ \t]*$')
    def p2m_ren(t):
        for o,n in PC.get('decl_renames',{}).items(): t=re.sub(r"(?<![\w.'])"+re.escape(o)+r"(?![\w'])",n,t)
        for o,n in sorted(SLUG2ID.items(),key=lambda kv:-len(kv[0])): t=re.sub(r"(?<![\w])(S|Thm)_"+re.escape(o)+r"(?![\w])",lambda m:m.group(1)+'_'+n,t)
        for o,n in PC.get('root_renames',{}).items(): t=re.sub(r"(?<![\w'])"+re.escape(o)+r"(?![\w'])",n,t)
        return t
    def p2m_lines(t,rep):
        out=[]
        for ln in t.split('\n'):
            if DROP_RE.match(ln): rep.append('dropped `'+ln.strip()+'`'); continue
            if ln.startswith('#print'): rep.append('dropped `'+ln.strip()+'`'); continue
            if re.match(r'^export P2MW\.S_\S+ \(solution\)\s*$',ln): rep.append('dropped the trailing `export ... (solution)`'); continue
            out.append(ln)
        return re.sub(r'\n{3,}','\n\n','\n'.join(out))
    def p2m_split_imports(t):
        ls=t.split('\n'); k=0
        while k<len(ls) and (ls[k].startswith('import ') or ls[k].strip()==''): k+=1
        return [x.split()[1] for x in ls[:k] if x.startswith('import ')],'\n'.join(ls[k:])
    def p2m_mexists(m): return os.path.exists(os.path.join(PIN_MATHLIB,m.replace('.','/')+'.lean'))
    P_TACTICS=['Mathlib.Tactic.Linarith','Mathlib.Tactic.NormNum','Mathlib.Tactic.Ring','Mathlib.Tactic.Positivity','Mathlib.Tactic.LinearCombination','Mathlib.Tactic.FieldSimp']
    def p2m_mathlib(consts):
        mods=set()
        for c in consts:
            u=p2m_used.get(c)
            if u: mods|=set(u['typeMods'])|set(u['valueMods'])
        keep=sorted(m for m in mods if m.startswith('Mathlib.') and not m.startswith('Mathlib.Tactic') and p2m_mexists(m))
        if any(m.startswith('Mathlib.Analysis') for m in keep):
            keep=[m for m in keep if not m.startswith(('Mathlib.Algebra.Group.','Mathlib.Algebra.Ring.','Mathlib.Order.Defs','Mathlib.Order.Basic','Mathlib.Data.Nat.','Mathlib.Data.Int.','Mathlib.Logic.'))]
        return keep+P_TACTICS
    def p2m_hdr(name,cid,lines):
        return (f"-- GENERATED from {PC.get('source_label','prove2me')}/{name}@{cid}\n"+''.join('-- '+l+'\n' for l in lines)+
                f"-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/{LAST}.json (gen.py --units {LAST}"+
                (f" --wave {WAVE}" if WAVE is not None else '')+"). Do not edit; regenerate.\n")
    RENAME_NOTE=('renaming: namespace root '+', '.join(f'`{o}` -> `{n}`' for o,n in PC.get('root_renames',{}).items())+' (sub-namespaces kept); '+
                 f"{len(PC.get('decl_renames',{}))} declaration rename(s) (config `decl_renames`); module slugs follow the node ids.")
    def p2m_dropnote(rep):   # never spells an option name: the forbidden scan reads comments too
        n=sum(1 for x in rep if x.startswith('dropped `set_option')); k=sum(1 for x in rep if x.startswith('dropped `#print'))
        e=any(x.startswith('dropped the trailing') for x in rep)
        return (f"Dropped: {n} `set_option` line(s) of the source (config `dropped_set_options`)"+(f", {k} `#print axioms` line(s)" if k else '')+
                (", the trailing `export ... (solution)`" if e else '')+'.')
    p_written=[]; p_kept_differs=[]; p_report={}
    def p2m_write(rel,s):
        p=os.path.join(REPO,rel)
        if os.path.exists(p) and ('--only-new' in sys.argv or ('--solutions' in sys.argv and rel.startswith(('Theorems/','Definitions/')))):
            if open(p,encoding='utf-8').read()!=s: p_kept_differs.append(rel)
            return
        os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(s); p_written.append(rel)
    def p2m_imports(src_imps,rep,keep_thm=None,extra=()):
        defs=[];thms=[];ml=set(extra);util=[]
        for m in src_imps:
            if m=='Mathlib': rep.append('`import Mathlib` replaced by targeted imports'); continue
            mm=PC.get('module_renames',{}).get(m,m)
            if mm=='P2M.Util': util.append(mm); continue
            if mm.startswith('Definitions.'): defs.append(mm); continue
            if m.startswith('Theorems.Thm_'):
                slug=m[len('Theorems.Thm_'):]; nid=SLUG2ID.get(slug)
                assert nid,('import of a theorem outside the unit',m)
                if keep_thm is not None and nid not in keep_thm: rep.append(f'source import {m} dropped (unused by the kept text)'); continue
                thms.append('Theorems.Thm_'+nid); continue
            assert mm.startswith('Mathlib.') and p2m_mexists(mm),('unknown import',m)
            ml.add(mm)
        return defs,util,thms,sorted(ml)
    # --- the bundle(s): the platform definition text, renamed, options dropped
    for b,v in PC['bundles'].items():
        if WAVE is not None and v.get('wave',1)>WAVE: continue
        raw,i=p2m_read(v['p2m_definition']+'.lean'); rep=[]
        imps,rest=p2m_split_imports(raw[i:].decode('utf-8'))
        defs,util,thms,ml=p2m_imports(imps,rep)
        body=p2m_ren(p2m_lines(rest,rep)).strip('\n')+'\n'
        hdr=p2m_hdr(v['p2m_definition'],v['p2m_definition_id'],[
            f"(P2M definition {v['p2m_definition_id']}; intake copy {PC['source_root']}/{v['p2m_definition']}.lean) Def bundle {b}: "+', '.join(n.split('.')[-1] for n in v['names'])+'.',
            'The platform text verbatim except the '+RENAME_NOTE, p2m_dropnote(rep)])
        p2m_write(f'Definitions/{b}.lean',hdr+'\n'.join('import '+x for x in defs+util+thms+ml)+'\n\n'+body)
        p_report[b]=rep
    # --- the statement stubs: the platform statement, `@[blueprint]` before the declaration
    for v in P_NODES:
        fn=v['src']+'.statement.lean'; raw,i=p2m_read(fn); mod='Theorems.Thm_'+v['src'].replace('.','_')
        fs,_=p2m_facts(mod); f=[f for f in fs if f['nameText']==v['src']]
        assert len(f)==1,(mod,len(f)); f=f[0]; assert f['docstring'] is None and f['declStart']['offset']>=i
        txt=raw[:f['declStart']['offset']]+('@[blueprint "'+v['label']+'"]\n').encode()+raw[f['declStart']['offset']:]
        rep=[]; imps,rest=p2m_split_imports(txt[i:].decode('utf-8'))
        defs,util,thms,ml=p2m_imports(imps,rep)
        assert not thms,('a statement citing a theorem',v['src'])
        body=p2m_ren(p2m_lines(rest,rep)).strip('\n')+'\n'
        assert body.rstrip().endswith(':= by sorry'),v['src']
        hdr=p2m_hdr(v['src'],v['submission'],[
            f"(P2M theorem {v['p2m_theorem_id']}, its statement as the platform stores it: preamble + formal_statement; intake copy {PC['source_root']}/{fn})",
            f"statement stub of {v['src']} as {v['rh']} (`by sorry`, as on the platform); `@[blueprint \"{v['label']}\"]` inserted.",
            'The platform text verbatim except the '+RENAME_NOTE, p2m_dropnote(rep)])
        p2m_write(f"Theorems/Thm_{v['rh'].replace('.','_')}.lean",hdr+'\n'.join('import '+x for x in ['Architect']+defs+util+thms+ml)+'\n\n'+body)
    print(len(p_written),'files written'); print('\n'.join('  + '+w for w in p_written))
    print('existing files kept although regeneration differs:',len(p_kept_differs)); print('\n'.join('  ~ '+w for w in p_kept_differs))
    # --- the solutions (Gate B half): skeleton subtraction inside the platform solution file
    if '--solutions' in sys.argv:
        stubconst={r['userName']:r['module'] for r in p2m_rows if r['module'].startswith('Theorems.')}
        sol_rep=[]
        for v in P_NODES:
            nid=v['rh'].replace('.','_'); slug=v['src'].replace('.','_'); mod='Solutions.S_'+slug
            raw,i=p2m_read(v['src']+'.lean'); fs,rs=p2m_facts(mod)
            mrows=[r for r in p2m_rows if r['module']==mod and r['startLine']>0]
            names={r['userName']:r for r in p2m_rows if r['module']==mod}
            solname=f'P2MW.S_{slug}.solution'; assert solname in names,solname
            def fact_at(line): 
                g=[f for f in fs if f['declStart']['line']<=line<=f['declEnd']['line']]; return g[0] if g else None
            seen=set(); work=[solname]; ndeps=set()
            while work:
                x=work.pop()
                if x in seen: continue
                seen.add(x); r=names.get(x)
                if r is None: continue
                nxt=set(r['valueDeps'])|set(r['typeDeps'])
                f=fact_at(r['startLine']) if r['startLine']>0 else None
                if f:
                    nxt|={rf['const'] for rf in rs if f['declStart']['offset']<=rf['start']['offset'] and rf['end']['offset']<=f['declEnd']['offset']}
                for d in nxt:
                    if d in names: work.append(d)
                    elif d in stubconst:
                        src_name=d; assert src_name in STUB2NODE,('cites a theorem outside the unit',d); ndeps.add(STUB2NODE[src_name]['rh'].replace('.','_'))
            assert nid not in ndeps,('a solution importing its own statement',nid)
            drop=[]
            for f in fs:
                inside=[r for r in mrows if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
                if inside and not any(r['userName'] in seen for r in inside): drop.append((f,[r['userName'] for r in inside]))
            b=raw
            for f,_ in sorted(drop,key=lambda d:-d[0]['declStart']['offset']):
                s0,e0=f['declStart']['offset'],f['declEnd']['offset']
                while e0<len(b) and b[e0:e0+1]==b'\n': e0+=1
                b=b[:s0]+b[e0:]
            rep=[f"unreached declaration dropped: {n[len('P2MW.S_'+slug+'.'):] if n.startswith('P2MW.S_'+slug+'.') else n}" for f,ns in drop for n in ns]
            imps,rest=p2m_split_imports(b[i:].decode('utf-8'))
            rest=p2m_lines(rest,rep)
            kept=[x for x in seen if x in names and names[x]['startLine']>0]
            extra=list(PC.get('extra_imports',{}).get(v['src'],[]))
            computed=p2m_mathlib(kept) if 'Mathlib' in imps else []
            defs,util,thms,ml=p2m_imports(imps,rep,keep_thm=ndeps,extra=computed+extra)
            if not re.search(r'(?m)^\s*p2m_',rest): util=[]
            elif not util: util=['P2M.Util']
            body=p2m_ren(rest).strip('\n')+'\n'
            for k in PC.get('proof_patches',{}).get(v['src'],[]):
                assert body.count(k['old'])==1,('proof patch does not apply exactly once',v['src'],k['name']); body=body.replace(k['old'],k['new']); rep.append('proof patch '+k['name'])
            dropped=[x for x in rep if x.startswith('unreached')]
            hdr=p2m_hdr(v['src'],v['submission'],[
                f"(P2M theorem {v['p2m_theorem_id']}; solution = submission {v['submission']}, user {v['user']}, the first ACCEPTED; intake copy {PC['source_root']}/{v['src']}.lean) :: P2MW.S_{slug}.solution",
                f"by skeleton subtraction (Stage 1/2 spans): the platform solution file with its {len(dropped)} unreached declaration(s) dropped; the node is `P2MW.S_{nid}.solution`;",
                f"node dependencies imported as their Theorems/ stubs: {sorted(ndeps)}.",
                'The platform text verbatim except the '+RENAME_NOTE,
                p2m_dropnote(rep)+(' `import Mathlib` -> the Mathlib modules of the kept constants + tactic front doors.' if computed else '')+
                (f' Unused source imports dropped: {sum(1 for x in rep if x.startswith("source import"))}.' if any(x.startswith('source import') for x in rep) else '')+
                (f" Recorded repairs: {[x for x in rep if x.startswith('proof patch')]+(['extra_imports '+str(extra)] if extra else [])}." if extra or any(x.startswith('proof patch') for x in rep) else '')])
            rel=f'Solutions/S_{nid}.lean'; p=os.path.join(REPO,rel)
            os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(hdr+'\n'.join('import '+x for x in defs+util+thms+ml)+'\n\n'+body)
            sol_rep.append({'id':nid,'node_deps':sorted(ndeps),'kept_decls':len(kept),'report':rep,'extra_imports':extra})
        json.dump(sol_rep,open(S+'/gen_solutions.json','w'),indent=1,ensure_ascii=False)
        print(len(sol_rep),'solutions written')
        for x in sol_rep: print(' ',x['id'],'| deps',len(x['node_deps']),'| kept decls',x['kept_decls'],'|',len([r for r in x['report'] if r.startswith('unreached')]),'dropped decls')
    json.dump({'unit':LAST,'wave':WAVE,'nodes':P_NODES,'bundles':PC['bundles']},open(S+'/gen_plan.json','w'),indent=1,ensure_ascii=False)
    sys.exit(0)
# ---------- OpenAI-shaped sources (a unit config with "source_kind": "oai"; unit 7). The brandt and p2m paths are untouched.
# The source root holds OpenAI's tree layout `OAI/<Path>/<M>.lean` (rh-lean's intake mirror of openai-math/lean). Stage 1/2
# (<scratch>/decl_graph.jsonl, used_mods.jsonl, sketch_info.OAI.<Path>.<M>.jsonl) were run in OpenAI's built tree with prefix
# `OAI`, Stage 2 on the intake copies, so every offset is an offset into the intake file. Rules (each mechanical):
# names `OAI.Bridge.X` / `OAI.X` -> `RH.X` (wrapper `namespace OAI` -> `namespace RH`, a leading `Bridge.` dropped from
# namespace/end/open lines and from Stage 2 reference ranges); `field_renames` ({const: new last component}, through the
# reference ranges, e.g. the unit-2 ASCII field `ι` -> `iota`); `external_bundles` (constants that already live in a frozen
# rh-lean bundle: imported, never regenerated); per file, the module skeleton with every declaration not kept dropped, module
# docstring, `/-! -/` section comments and `#print` lines dropped, empty namespace/section blocks removed, open tokens naming
# a project namespace absent from the file's imports dropped (Mathlib namespaces kept, their front-door module imported);
# every kept theorem is a node (no inline helpers); imports = exactly the bundles and node stubs the kept text uses (Stage 1
# deps + Stage 2 refs) + the Mathlib modules of its constants (used-modules pass, filtered to the pin) (+ tactic front doors for
# bundles and solutions); `extra_imports` ({bundle: {modules, why}}, a recorded repair for what the used-modules pass cannot
# see, e.g. a notation's module); `proof_patches` and `mathlib_renames` (solutions only, reported per solution).
if CFG[LAST].get('source_kind')=='oai':
    assert len(UNITS)==1,'an oai unit is generated on its own (--units <unit>)'
    OC=CFG[LAST]; OCOMMIT=UNIT_COMMIT[LAST]
    OROOT=SRC if os.path.isabs(SRC) else os.path.join(REPO,SRC)
    o_rows=[json.loads(l) for l in open(S+'/decl_graph.jsonl') if l.strip()]
    o_by={r['userName']:r for r in o_rows}
    o_used={}
    for l in open(S+'/used_mods.jsonl'):
        if l.strip(): u=json.loads(l); o_used[u['name']]=u
    def o_map(n):
        p=n.split('.'); assert p[0]=='OAI',n; p=p[1:]
        if p and p[0]=='Bridge': p=p[1:]
        return 'RH.'+'.'.join(p)
    def o_maptext(t):
        root=''
        if t.startswith('_root_.'): root='_root_.'; t=t[len('_root_.'):]
        if t.startswith('OAI.'): return root+o_map(t)
        if t.startswith('Bridge.'): return root+t[len('Bridge.'):]
        return None
    def o_strip(ns):
        for p in ('OAI.Bridge.','OAI.','Bridge.'):
            if ns.startswith(p): return ns[len(p):]
        return ns
    O_ALL_NS=set()
    for r in o_rows:
        p=o_strip(r['userName']).split('.')
        for i in range(1,len(p)): O_ALL_NS.add('.'.join(p[:i]))
    o_text={}; o_facts={}; o_refs={}
    def o_load(m):
        if m in o_text: return
        o_text[m]=open(os.path.join(OROOT,m.replace('.','/')+'.lean'),'rb').read()
        fs=[];rs=[]
        for l in open(f'{S}/sketch_info.{m}.jsonl'):
            if l.strip(): f=json.loads(l); (fs if f['kind']=='decl' else rs).append(f)
        o_facts[m]=fs; o_refs[m]=rs
    def o_fact(n):
        r=o_by[n]; m=r['module']; o_load(m)
        g=[f for f in o_facts[m] if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
        assert len(g)==1,(n,len(g)); return g[0]
    def o_rows_in(m,f): return [r for r in o_rows if r['module']==m and r['startLine']>0 and f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
    def o_refs_in(n):
        f=o_fact(n); m=o_by[n]['module']
        return {rf['const'] for rf in o_refs[m] if f['declStart']['offset']<=rf['start']['offset'] and rf['end']['offset']<=f['declEnd']['offset']}-{n}
    # bundles and nodes
    O_C2B={}
    for b,v in OC['bundles'].items():
        for n in v['names']:
            for r in o_rows_in(v['module'],o_fact(n)): O_C2B[r['userName']]=b
    for b,v in OC.get('external_bundles',{}).items():
        assert os.path.exists(os.path.join(REPO,'Definitions',b+'.lean')),('external bundle missing',b)
        for r in o_rows:
            if any(r['userName']==p or r['userName'].startswith(p+'.') for p in v['prefixes']): O_C2B[r['userName']]=b
    O_NODES=[v for v in OC['nodes'] if WAVE is None or v.get('wave',1)<=WAVE]
    O_NODE={v['src']:v for v in OC['nodes']}
    for v in OC['nodes']: assert o_map(v['src'])==v['rh'],(v['src'],o_map(v['src']),v['rh'])
    O_FIELD=OC.get('field_renames',{})
    O_ML=OC.get('mathlib_renames',{})
    O_TACTICS=['Mathlib.Tactic.Linarith','Mathlib.Tactic.NormNum','Mathlib.Tactic.Ring','Mathlib.Tactic.Positivity','Mathlib.Tactic.LinearCombination','Mathlib.Tactic.FieldSimp']
    O_NS_IMPORT={'Filter':'Mathlib.Order.Filter.Basic','Topology':'Mathlib.Topology.Defs.Filter','Complex':'Mathlib.Data.Complex.Basic',
                 'Real':'Mathlib.Data.Real.Basic','Matrix':'Mathlib.Data.Matrix.Basic','Set':'Mathlib.Data.Set.Defs','BigOperators':'Mathlib.Algebra.BigOperators.Basic'}
    def o_mexists(m): return os.path.exists(os.path.join(PIN_MATHLIB,m.replace('.','/')+'.lean'))
    o_unmapped=set()
    def o_mathlib(consts,with_values,with_tactics):
        mods=set()
        for c in consts:
            u=o_used.get(c)
            if u: mods|=set(u['typeMods'])|(set(u['valueMods']) if with_values else set())
        keep=set()
        for m in mods:
            if not m.startswith('Mathlib.') or m.startswith('Mathlib.Tactic'): continue
            if o_mexists(m): keep.add(m)
            elif o_mexists(m.replace('Mathlib.Basic.','Mathlib.Data.')): keep.add(m.replace('Mathlib.Basic.','Mathlib.Data.'))   # source-pin layout, as the brandt path
            else: o_unmapped.add(m)
        keep=sorted(keep)
        if any(m.startswith('Mathlib.Analysis') for m in keep):
            keep=[m for m in keep if not m.startswith(('Mathlib.Algebra.Group.','Mathlib.Algebra.Ring.','Mathlib.Order.Defs','Mathlib.Order.Basic','Mathlib.Data.Nat.','Mathlib.Data.Int.','Mathlib.Logic.'))]
        return keep+(O_TACTICS if with_tactics else [])
    def o_ns_in_text(t):
        out=set(); stack=[]
        for ln in t.split('\n'):
            mm=re.match(r'^namespace (\S+)\s*$',ln); me=re.match(r'^end(?:\s+(\S+))?\s*$',ln); ms=re.match(r'^(noncomputable )?section\b',ln)
            if mm:
                nm=mm.group(1)
                if nm in ('RH','OAI'): stack.append(None); continue
                stack.append(o_strip(nm)); p='.'.join(x for x in stack if x).split('.')
                for i in range(1,len(p)+1): out.add('.'.join(p[:i]))
            elif ms: stack.append(None)
            elif me and stack: stack.pop()
        return out
    def o_body_start(b):
        t=b.decode('utf-8'); imps=[x for x in t.split('\n') if x.startswith('import ')]
        i=max(t.find(x)+len(x) for x in imps); j=t.find('/-!',i)
        if j!=-1 and t[i:j].strip()=='': i=t.find('-/',j)+2
        return len(t[:i].encode('utf-8'))
    def o_decl_text(m,f,mode,label=None,newname=None):
        b=o_text[m]; s=f['declStart']['offset']; e=f['declEnd']['offset']
        end=f['valStart']['offset'] if mode=='stub' else e
        seg=b[s:end]; edits={}
        for r in o_refs[m]:
            a,z=r['start']['offset'],r['end']['offset']
            if not (s<=a and z<=end): continue
            t=b[a:z].decode('utf-8')
            if r['const'] in O_FIELD:
                old=r['const'].split('.')[-1]; assert t.endswith(old),(r['const'],t)
                edits[(a-s,z-s)]=(t[:-len(old)]+O_FIELD[r['const']]).encode(); continue
            mt=o_maptext(t)
            if mt: edits[(a-s,z-s)]=mt.encode()
        if newname:
            bind=[r for r in o_refs[m] if r['const']==newname[0] and s<=r['start']['offset']<f['valStart']['offset']]
            assert len(bind)==1,(newname,len(bind))
            edits[(bind[0]['start']['offset']-s,bind[0]['end']['offset']-s)]=newname[1].encode()
        edits=[(a,z,rep) for (a,z),rep in edits.items()]
        if mode=='stub':
            if f['docstring']: cut=f['docstring']['end']['offset']-s; ins='\n@[blueprint "'+label+'"]'
            else: cut=0; ins='@[blueprint "'+label+'"]\n'
            assert not seg[cut:].lstrip().startswith(b'@['),('attribute merge not implemented',m,label)
            edits.append((cut,cut,ins.encode()))
        for a,z,rep in sorted(edits,key=lambda x:(x[0],x[1]),reverse=True): seg=seg[:a]+rep+seg[z:]
        out=seg.decode('utf-8')
        if mode=='stub': out=out.rstrip()+' := by sorry\n'
        return out
    def o_skeleton(m,keep,mode,avail,label=None,newname=None):
        o_load(m); b=o_text[m]; pos=o_body_start(b); out=b''
        for f in sorted(o_facts[m],key=lambda f:f['declStart']['offset']):
            s,e=f['declStart']['offset'],f['declEnd']['offset']
            if s<pos: continue
            out+=b[pos:s]
            if any(f is k for k in keep): out+=o_decl_text(m,f,mode,label,newname).encode()
            pos=e
        out+=b[pos:]
        t=re.sub(r'/-!.*?-/','',out.decode('utf-8'),flags=re.S)
        raw=[]
        for ln in t.split('\n'):   # an `open` line continued on indented lines is joined first
            if raw and raw[-1].startswith('open ') and re.match(r"^[ \t]+[\w.'\s]+$",ln): raw[-1]=raw[-1].rstrip()+' '+ln.strip(); continue
            raw.append(ln)
        lines=[]
        for ln in raw:
            if ln.startswith('#'): continue
            ln=re.sub(r'^namespace OAI$','namespace RH',ln); ln=re.sub(r'^end OAI$','end RH',ln)
            ln=re.sub(r'^(namespace|end) (?:OAI\.)?(?:Bridge\.)?',r'\1 ',ln) if re.match(r'^(namespace|end) (OAI\.|Bridge\.)',ln) else ln
            if ln.startswith('open '):
                toks=ln[len('open '):].split(); suffix=''
                if toks and toks[-1]=='in': suffix=' in'; toks=toks[:-1]
                sc=bool(toks) and toks[0]=='scoped'
                if sc: toks=toks[1:]
                toks=[o_strip(x) for x in toks]
                toks=[x for x in toks if x in O_NS_IMPORT or not (x in O_ALL_NS and x not in avail)]
                if not toks: continue
                ln='open '+('scoped ' if sc else '')+' '.join(toks)+suffix
            lines.append(ln)
        t='\n'.join(lines)
        changed=True
        while changed:
            changed=False; ls=t.split('\n'); i=0
            while i<len(ls):
                mm=re.match(r'^(namespace|section|noncomputable section)\b',ls[i])
                if mm:
                    depth=0; j=None
                    for k in range(i,len(ls)):
                        if re.match(r'^(namespace|section|noncomputable section)\b',ls[k]): depth+=1
                        elif re.match(r'^end\b',ls[k]):
                            depth-=1
                            if depth==0: j=k; break
                    if j is not None and all(re.match(r'^(\s*$|open\b|variable\b|omit\b|include\b)',x) for x in ls[i+1:j]):
                        del ls[i:j+1]; changed=True; t='\n'.join(ls); break
                i+=1
        t=re.sub(r'\n{3,}','\n\n',t)
        return t.strip('\n')+'\n'
    def o_ns_imports(body):
        out=set()
        for ln in body.split('\n'):
            if ln.startswith('open '):
                for tok in ln[len('open '):].replace('scoped ','').split():
                    if tok in O_NS_IMPORT and o_mexists(O_NS_IMPORT[tok]): out.add(O_NS_IMPORT[tok])
        return out
    def o_file_ns(rel): return o_ns_in_text(open(os.path.join(REPO,rel),encoding='utf-8').read())
    def o_hdr(m,lines,extra=''):
        return (f"-- GENERATED from openai-math/lean/{m.replace('.','/')}.lean @ {OCOMMIT}{extra}\n"
                f"-- (intake copy {OC['source_root']}/{m.replace('.','/')}.lean, byte-identical to the source at that commit)\n"
                +''.join('-- '+l+'\n' for l in lines)+
                f"-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/{LAST}.json (gen.py --units {LAST}"+
                (f" --wave {WAVE}" if WAVE is not None else '')+").\n"
                "-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped)"+
                (', fields '+', '.join(f"`{k.split('.')[-1]}` -> `{v}`" for k,v in O_FIELD.items()) if O_FIELD else '')+
                "; Mathlib imports = the modules of the kept constants (filtered to 0df444a).\n"
                "-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.\n")
    o_written=[]; o_kept_differs=[]
    def o_write(rel,s):
        p=os.path.join(REPO,rel)
        if os.path.exists(p) and ('--only-new' in sys.argv or ('--solutions' in sys.argv and rel.startswith(('Theorems/','Definitions/')))):
            if open(p,encoding='utf-8').read()!=s: o_kept_differs.append(rel)
            return
        os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(s); o_written.append(rel)
    def o_classify(n,deps,own_bundle=None):
        bs=set(); ts=set()
        for d in deps:
            if d==n: continue
            if d in O_C2B:
                if O_C2B[d]!=own_bundle: bs.add(O_C2B[d])
            elif d in O_NODE: ts.add(O_NODE[d]['rh'].replace('.','_'))
            elif d in o_by and o_by[d]['startLine']>0: raise SystemExit(f'{n}: uses {d}, which is neither in a bundle nor a node')
        return bs,ts
    BORDER=list(OC['bundles'])+list(OC.get('external_bundles',{}))
    def o_bsort(bs): return sorted(bs,key=BORDER.index)
    # --- bundles
    for b,v in OC['bundles'].items():
        m=v['module']; fs=[]
        for n in v['names']:
            f=o_fact(n)
            if not any(f is x for x in fs): fs.append(f)
        consts=[r['userName'] for f in fs for r in o_rows_in(m,f)]
        deps=set()
        for c in consts: deps|=set(o_by[c]['typeDeps'])|set(o_by[c]['valueDeps'])|o_refs_in(c)
        bs,ts=o_classify(b,deps,own_bundle=b)
        if ts: raise SystemExit(f'J2 REFUSED: bundle {b} cites theorem(s) {sorted(ts)}')
        avail=set().union(set(),*[o_file_ns(f'Definitions/{x}.lean') for x in bs])
        body=o_skeleton(m,fs,'def',avail|o_ns_in_text(o_text[m].decode('utf-8')))
        ex=OC.get('extra_imports',{}).get(b,{}).get('modules',[])
        for x in ex: assert o_mexists(x),('extra import missing at the pin',x)
        imps=[f'Definitions.{x}' for x in o_bsort(bs)]+sorted(set(o_mathlib(consts,True,True))|o_ns_imports(body)|set(ex))
        o_write(f'Definitions/{b}.lean',o_hdr(m,[f"Def bundle {b}: "+', '.join(n.split('.')[-1] for n in v['names'])+'.'+(f" Recorded extra import(s) (config `extra_imports`): {ex}." if ex else '')])+'\n'.join('import '+x for x in imps)+'\n\n'+body)
    # --- statement stubs
    for v in O_NODES:
        n=v['src']; m=o_by[n]['module']; f=o_fact(n)
        # the statement's own references only (refs before the value)
        deps=set(o_by[n]['typeDeps'])|{rf['const'] for rf in o_refs[m] if f['declStart']['offset']<=rf['start']['offset'] and rf['end']['offset']<=f['valStart']['offset']}
        bs,ts=o_classify(n,deps)
        if ts: raise SystemExit(f'{n}: statement cites node theorem(s) {sorted(ts)} (Thm -> Thm not implemented for oai)')
        avail=set().union(set(),*[o_file_ns(f'Definitions/{x}.lean') for x in bs])|o_ns_in_text(o_text[m].decode('utf-8'))
        body=o_skeleton(m,[f],'stub',avail,label=v['label'])
        imps=['Architect']+[f'Definitions.{x}' for x in o_bsort(bs)]+sorted(set(o_mathlib([n],False,False))|o_ns_imports(body))
        o_write(f"Theorems/Thm_{v['rh'].replace('.','_')}.lean",o_hdr(m,[f"statement stub of {n} as {v['rh']} (proof cut at `:=`, `by sorry`); `@[blueprint \"{v['label']}\"]` inserted."])+'\n'.join('import '+x for x in imps)+'\n\n'+body)
    print(len(o_written),'files written'); print('\n'.join('  + '+w for w in o_written))
    print('existing files kept although regeneration differs:',len(o_kept_differs)); print('\n'.join('  ~ '+w for w in o_kept_differs))
    # --- solutions (Gate B half): the node's declaration with its proof, renamed `_root_.P2MW.S_<id>.solution`
    if '--solutions' in sys.argv:
        ML_O=re.compile(r"(?<![\w.'])("+'|'.join(re.escape(k) for k in sorted(O_ML,key=len,reverse=True))+r")(?![\w'])") if O_ML else None
        sol_rep=[]
        for v in O_NODES:
            n=v['src']; m=o_by[n]['module']; f=o_fact(n); nid=v['rh'].replace('.','_'); rep=[]
            deps=set(o_by[n]['typeDeps'])|set(o_by[n]['valueDeps'])|o_refs_in(n)
            bs,ts=o_classify(n,deps)
            assert nid not in ts,('a solution importing its own statement',nid)
            avail=set().union(set(),*[o_file_ns(f'Definitions/{x}.lean') for x in bs],*[o_file_ns(f'Theorems/Thm_{x}.lean') for x in ts])|o_ns_in_text(o_text[m].decode('utf-8'))
            body=o_skeleton(m,[f],'sol',avail,newname=(n,'_root_.P2MW.S_'+nid+'.solution'))
            if ML_O is not None:
                hits=ML_O.findall(body)
                if hits:
                    body=ML_O.sub(lambda mm:O_ML[mm.group(1)]['to'],body); rep+=[f'rename {h} -> {O_ML[h]["to"]}' for h in sorted(set(hits))]
            for k in OC.get('proof_patches',{}).get(n,[]):
                assert body.count(k['old'])==1,('proof patch does not apply exactly once',n,k['name']); body=body.replace(k['old'],k['new']); rep.append('proof patch '+k['name'])
            imps=[f'Definitions.{x}' for x in o_bsort(bs)]+[f'Theorems.Thm_{x}' for x in sorted(ts)]+sorted(set(o_mathlib([n],True,True))|o_ns_imports(body))
            hdr=o_hdr(m,[f"by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_{nid}.solution`;",
                         f"node dependencies imported as their Theorems/ stubs: {sorted(ts)}."+(f' Recorded repairs: {rep}.' if rep else '')],extra=f' :: {n}')
            rel=f'Solutions/S_{nid}.lean'; p=os.path.join(REPO,rel)
            os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(hdr+'\n'.join('import '+x for x in imps)+'\n\n'+body)
            sol_rep.append({'id':nid,'node_deps':sorted(ts),'bundles':o_bsort(bs),'report':rep})
        json.dump(sol_rep,open(S+'/gen_solutions.json','w'),indent=1,ensure_ascii=False)
        print(len(sol_rep),'solutions written')
        for x in sol_rep: print(' ',x['id'],'| deps',x['node_deps'],'|',x['report'])
    print('unmapped Mathlib modules (dropped):',sorted(o_unmapped))
    json.dump({'unit':LAST,'wave':WAVE,'nodes':O_NODES,'bundles':OC['bundles']},open(S+'/gen_plan.json','w'),indent=1,ensure_ascii=False)
    sys.exit(0)
# ---------- Plan-shaped sources (a unit config with "source_kind": "plan"; unit 9). The brandt, p2m and oai paths are untouched.
# For statements with no external source declaration whose proof is compiled in a dag/plans/ file (Tom's "okay", 2026-10-30):
# the source root holds each plan code block copied verbatim (intake/raw/plans_<date>/<plan>/<Name>.lean, no header). A block
# that is a fragment of the plan's scratch file (no imports, or no `namespace` opening) is compiled with the config's
# per-module `preamble` (imports, `open` lines, `namespace` opening) prepended; the compiled module <Module> = preamble + the
# copy, byte for byte, laid out in the scratchpad and built at the pin with rh-lean's packages and built modules on the path.
# Stage 1 (decl graph, prefix `Plans`), the used-modules pass and Stage 2 run once per module in that module's own environment
# (two blocks may declare the same scratch name): <scratch>/<Module>/{decl_graph,used_mods,sketch_info}.jsonl; every Stage 2
# offset is an offset into preamble + copy, which this block rebuilds from the config and the intake copy and checks against
# the laid-out file. Solutions only (the statements are frozen and were written at Gate A). Rules (each mechanical, reported):
# the node's declaration verbatim with its proof, the declared name (its Stage 2 binder range) -> `_root_.P2MW.S_<id>.solution`;
# closure over Stage 1 type/value deps + Stage 2 refs inside the declaration (spanless rows -> their parent): a reached node is
# imported as its Theorems/ stub and every reference to it rewritten to the statement's name (references are ranges, never text
# search); a reached `external_bundles` declaration (same text as a frozen rh-lean bundle, checked modulo docstrings and
# whitespace) is dropped and the bundle imported; every other reached declaration is an inline helper, kept `private` in its
# source namespace, in module order then source order; each contributing module is emitted as its skeleton (imports and
# unkept declarations removed, `#print` lines dropped, empty namespace/section blocks removed) inside its own
# `section ... end` (so one module's top-level `open` does not reach the next); `namespace_renames` on namespace/end/open lines
# and on qualified reference texts; imports = the rh-lean modules (Definitions/Theorems) of the kept constants + bundles + node
# stubs + the Mathlib modules of the kept constants (used-modules pass, filtered to the pin) + tactic front doors; never the
# node's own statement, never `import Mathlib`; `extra_imports`, `mathlib_renames`, `proof_patches` as in the oai block.
# Unit 10 (a source tree, not a plan): a module may carry `origin`/`origin_commit` (the header cites them instead of the plan),
# `lines` [a, b] (the copy is that 1-based inclusive span of the intake file) and `source_patches` ([{name, why, old, new}], each
# applied exactly once to the copy before the preamble is prepended: a recorded drift repair, so Stage 1/2 run on the repaired text).
if CFG[LAST].get('source_kind')=='plan':
    assert len(UNITS)==1,'a plan unit is generated on its own (--units <unit>)'
    PC=CFG[LAST]; PROOT=SRC if os.path.isabs(SRC) else os.path.join(REPO,SRC)
    PMODS=PC['modules']; PMOD={m['module']:m for m in PMODS}; PORDER=[m['module'] for m in PMODS]
    P_NS=PC.get('namespace_renames',{})
    def pl_jsonl(p): return [json.loads(l) for l in open(p,encoding='utf-8') if l.strip()]
    pl_text={}; pl_facts={}; pl_refs={}; pl_rows={}; pl_used={}
    def pl_root(c): return c.get('root',PC['source_root'])   # unit 11: a module's own intake root (repo-relative), default the unit's
    def pl_source(m):   # unit 10: optional `lines` [a, b] (a 1-based inclusive span of the copy) and `source_patches`
        c=PMOD[m]; t=open(os.path.join(os.path.join(REPO,c['root']) if 'root' in c else PROOT,c['file']),'rb').read()   # ([{name, why, old, new}], each must occur exactly once)
        if 'lines' in c: a,z=c['lines']; t=b''.join(t.splitlines(keepends=True)[a-1:z])
        if 'spans' in c: L=t.splitlines(keepends=True); t=b''.join(b''.join(L[a-1:z]) for a,z in c['spans'])   # unit 17: several 1-based inclusive spans of the copy, in order (a pasted duplicate left out)
        for k in c.get('source_patches',[]):
            assert t.count(k['old'].encode())==1,('source patch does not apply exactly once',m,k['name']); t=t.replace(k['old'].encode(),k['new'].encode())
        return c['preamble'].encode()+t
    for m in PORDER:
        b=pl_source(m)
        lay=os.path.join(S,'..','src',m.replace('.','/')+'.lean')
        if os.path.exists(lay): assert open(lay,'rb').read()==b,('laid-out module differs from preamble + intake copy',m)
        pl_text[m]=b; fs=pl_jsonl(f'{S}/{m}/sketch_info.jsonl')
        pl_facts[m]=[f for f in fs if f['kind']=='decl']; pl_refs[m]=[f for f in fs if f['kind']=='ref']
        pl_rows[m]={r['userName']:r for r in pl_jsonl(f'{S}/{m}/decl_graph.jsonl')}
        pl_used[m]={u['name']:u for u in pl_jsonl(f'{S}/{m}/used_mods.jsonl')}
    P_NODEKEY={(v['module'],v['src']):v for v in PC['nodes']}
    P_EXT={}
    for b,v in PC.get('external_bundles',{}).items():
        bt=open(os.path.join(REPO,'Definitions',b+'.lean'),encoding='utf-8').read()
        norm=lambda t:' '.join(re.sub(r'/--.*?-/','',t,flags=re.S).split())
        for m,n in v['decls']: P_EXT[(m,n)]=b
        P_EXT_TEXT=norm(bt)
        for m,n in v['decls']:
            f=None; R0=pl_rows[m][n]
            g=[f for f in pl_facts[m] if f['declStart']['line']<=R0['startLine']<=f['declEnd']['line']]; assert len(g)==1,(m,n)
            f=g[0]; s=f['docstring']['end']['offset'] if f['docstring'] else f['declStart']['offset']
            assert norm(pl_text[m][s:f['declEnd']['offset']].decode('utf-8')) in P_EXT_TEXT,('external bundle text differs',b,n)
    def pl_mexists(m): return os.path.exists(os.path.join(PIN_MATHLIB,m.replace('.','/')+'.lean'))
    def pl_repo_exists(m): return os.path.exists(os.path.join(REPO,m.replace('.','/')+'.lean'))
    P_TACTICS=[t for t in ['Mathlib.Tactic.Linarith','Mathlib.Tactic.NormNum','Mathlib.Tactic.Ring','Mathlib.Tactic.Positivity',
        'Mathlib.Tactic.LinearCombination','Mathlib.Tactic.FieldSimp','Mathlib.Tactic.FunProp','Mathlib.Tactic.GCongr',
        'Mathlib.Tactic.Push','Mathlib.Tactic.Set','Mathlib.Tactic.SimpRw','Mathlib.Tactic.Convert','Mathlib.Tactic.ByContra'] if pl_mexists(t)]
    P_NS_IMPORT={'HurwitzZeta':'Mathlib.NumberTheory.LSeries.HurwitzZeta','MeasureTheory':'Mathlib.MeasureTheory.Measure.MeasureSpaceDef',
        'Set':'Mathlib.Data.Set.Defs','Real':'Mathlib.Data.Real.Basic','Complex':'Mathlib.Data.Complex.Basic','Filter':'Mathlib.Order.Filter.Basic',
        'Topology':'Mathlib.Topology.Defs.Filter','InnerProductSpace':'Mathlib.Analysis.InnerProductSpace.Defs','ComplexConjugate':'Mathlib.Algebra.Star.Basic',
        'ArithmeticFunction':'Mathlib.NumberTheory.ArithmeticFunction.Defs'}
    def pl_fact(m,n):
        r=pl_rows[m][n]; mm=r['module']
        g=[f for f in pl_facts[mm] if f['declStart']['line']<=r['startLine']<=f['declEnd']['line']]
        assert len(g)==1,(m,n,len(g)); return mm,g[0]
    def pl_parent(R,x):
        while x in R and R[x]['startLine']==0 and '.' in x: x=x.rsplit('.',1)[0]
        return x if x in R and R[x]['startLine']>0 else None
    def pl_nsren(t):
        for o,nw in P_NS.items():
            if t==o or t.startswith(o+'.'): return nw+t[len(o):]
        return t
    P_SCAN=re.compile(r'\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|maxHeartbeats|maxRecDepth|\bsorry\b')
    def pl_comments(t):   # comment spans of t: `--` to end of line, `/- -/` nested (doc comments too); string literals skipped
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
    def pl_scrub(t):   # unit 11: a comment or docstring that spells a word the forbidden scan reads is dropped (its line too, if alone)
        k=0
        for a,z in reversed(pl_comments(t)):
            if not P_SCAN.search(t[a:z]): continue
            k+=1; ls=t.rfind('\n',0,a)+1
            while a>ls and t[a-1] in ' \t': a-=1
            if a==ls and (z==len(t) or t[z]=='\n'): z=min(z+1,len(t))
            t=t[:a]+t[z:]
        return t,k
    ML_P=PC.get('mathlib_renames',{})
    ML_PRE=re.compile(r"(?<![\w.'])("+'|'.join(re.escape(k) for k in sorted(ML_P,key=len,reverse=True))+r")(?![\w'])") if ML_P else None
    P_ATTR_OK={'simp','coe','norm_cast','push_cast','fun_prop','continuity','measurability','reducible','irreducible','inline'}   # unit 11: attributes a private helper keeps as is
    def pl_decl(m,f,R,mode,newname,rep):
        # mode 'sol': the node (binder renamed); 'helper': `private` inserted before the keyword
        b=pl_text[m]; s,e=f['declStart']['offset'],f['declEnd']['offset']; seg=b[s:e]; edits={}
        for r in pl_refs[m]:
            a,z=r['start']['offset'],r['end']['offset']
            if not (s<=a and z<=e): continue
            c=pl_parent(R,unpriv(r['const']))
            if c is None: continue
            t=b[a:z].decode('utf-8')
            if newname and c==newname[0] and a<f['valStart']['offset']: continue
            if (R[c]['module'],c) in P_NODEKEY and (newname is None or c!=newname[0]):
                assert ('.'+c).endswith('.'+t) or t==c,('reference text is not the name',c,t)
                edits[(a-s,z-s)]=P_NODEKEY[(R[c]['module'],c)]['rh'].encode(); continue
            if t in P_NS: continue   # unit 11: a reference spelled exactly as a renamed namespace is a constant of that name, not a qualifier: kept
            nt=pl_nsren(t)
            if nt!=t: edits[(a-s,z-s)]=nt.encode()
        if newname:
            bind=[r for r in pl_refs[m] if r['const']==newname[0] and s<=r['start']['offset']<f['valStart']['offset']]
            assert len(bind)==1,(newname,len(bind)); edits[(bind[0]['start']['offset']-s,bind[0]['end']['offset']-s)]=newname[1].encode()
        if mode=='helper' and f['privateTok'] is None:
            p=(f['docstring']['end']['offset'] if f['docstring'] else s)-s
            while True:
                q=p
                while q<len(seg) and seg[q:q+1] in b' \n\t': q+=1
                mo=re.match(rb'open [^\n]* in\n',seg[q:])
                if mo and not f['docstring']: p=q+mo.end(); continue
                p=q; break
            if seg[p:].startswith(b'@['):   # unit 11: the helper's attribute list is carried and `private` goes after it
                d=0; q=p
                while q<len(seg):
                    ch=seg[q:q+1]; q+=1
                    if ch==b'[': d+=1
                    elif ch==b']':
                        d-=1
                        if d==0: break
                assert d==0,('unterminated attribute list on a helper',m,f['nameText'])
                attrs=[x.split()[0] if x.split() else '' for x in seg[p+2:q-1].decode('utf-8').split(',')]
                bad=[x for x in attrs if x not in P_ATTR_OK]
                assert not bad,('attribute on a helper that cannot be carried',m,f['nameText'],bad)
                p=q
                while p<len(seg) and seg[p:p+1] in b' \n\t': p+=1
                assert not seg[p:].startswith(b'@['),('a second attribute list on a helper: not implemented',m,f['nameText'])
            edits[(p,p)]=b'private '
        for (a,z),r in sorted(edits.items(),key=lambda x:x[0],reverse=True): seg=seg[:a]+r+seg[z:]
        return seg
    def pl_skeleton(m,keep):   # keep: {id(fact): bytes}
        b=pl_text[m]; t=b.decode('utf-8'); ls=t.split('\n'); k=0
        pos=0; out=b''
        for f in sorted(pl_facts[m],key=lambda f:f['declStart']['offset']):
            s,e=f['declStart']['offset'],f['declEnd']['offset']
            out+=b[pos:s]
            if id(f) in keep: out+=keep[id(f)]
            pos=e
        out+=b[pos:]
        ot=out.decode('utf-8')
        if 'origin' in PMOD[m]: ot=re.sub(r'/-!.*?-/','',ot,flags=re.S)   # a source tree's module docstring / section comments dropped
        lines=[]
        for ln in ot.split('\n'):
            if ln.startswith('import ') or ln.startswith('#'): continue
            mm=re.match(r'^(namespace|end) (\S+)\s*$',ln)
            if mm: ln=mm.group(1)+' '+pl_nsren(mm.group(2))
            if ln.startswith('open '): ln='open '+' '.join(pl_nsren(x) for x in ln[len('open '):].split())
            lines.append(ln)
        t='\n'.join(lines); changed=True
        while changed:
            changed=False; ls=t.split('\n'); i=0
            while i<len(ls):
                if re.match(r'^(namespace|section|noncomputable section)\b',ls[i]):
                    depth=0; j=None
                    for k in range(i,len(ls)):
                        if re.match(r'^(namespace|section|noncomputable section)\b',ls[k]): depth+=1
                        elif re.match(r'^end\b',ls[k]):
                            depth-=1
                            if depth==0: j=k; break
                    if j is not None and all(re.match(r'^(\s*$|open\b|variable\b)',x) for x in ls[i+1:j]):
                        del ls[i:j+1]; changed=True; t='\n'.join(ls); break
                i+=1
        lines=t.split('\n')
        while lines and re.match(r'^(\s*$|open\b)',lines[-1]): lines.pop()   # trailing top-level opens reach nothing
        return re.sub(r'\n{3,}','\n\n','\n'.join(lines)).strip('\n')+'\n'
    if '--solutions' not in sys.argv: raise SystemExit('the plan kind generates solutions only (statements are frozen): pass --solutions')
    TREE=any('origin' in m for m in PMODS)   # unit 10: a source tree (refinements below; plan units keep their exact output)
    P_PROJ=tuple(set(P_NS.values()))
    def pl_ns_of(t):   # unit 12: the namespaces a Lean text declares, nesting-aware (each `namespace` line's own name too), with prefixes
        out=set(); st=[]
        for ln in t.split('\n'):
            mm=re.match(r'^namespace (\S+)\s*$',ln)
            if mm:
                st.append(mm.group(1))
                for full in (mm.group(1),'.'.join(x for x in st if x)):
                    q=full.split('.'); out|={'.'.join(q[:i]) for i in range(1,len(q)+1)}
            elif re.match(r'^(noncomputable )?section\b',ln): st.append(None)
            elif re.match(r'^end\b',ln) and st: st.pop()
        return out
    def pl_repo_ns(mods):   # unit 12: the namespaces declared by rh-lean modules and their rh-lean import closure
        out=set(); seen=set(); work=list(mods)
        while work:
            mo=work.pop()
            if mo in seen or not mo.startswith(('Definitions.','Theorems.','Solutions.','P2M.')) or not pl_repo_exists(mo): continue
            seen.add(mo); t=open(os.path.join(REPO,mo.replace('.','/')+'.lean'),encoding='utf-8').read()
            out|=pl_ns_of(t); work+=re.findall(r'^import (\S+)\s*$',t,flags=re.M)
        return out
    P_RNS={x for x in pl_repo_ns([d+'.'+f[:-5] for d in ('Definitions','Theorems') for f in sorted(os.listdir(os.path.join(REPO,d))) if f.endswith('.lean')]) if x=='RH' or x.startswith('RH.')}   # unit 12: the repository's RH namespaces
    def unpriv(d):   # Stage 1 spells a private constant `_private.<Module>.0.<name>`, Stage 2 `_private.0.<name>`: both -> <name>
        mo=re.match(r'^_private\.(?:[^.]+\.)*?0\.(.+)$',d) if TREE else None
        return mo.group(1) if mo else d
    if TREE: P_NS_IMPORT.update({'Polynomial':'Mathlib.Algebra.Polynomial.Basic','Matrix':'Mathlib.LinearAlgebra.Matrix.Defs'})
    sol_rep=[]; P_NODES=[v for v in PC['nodes'] if WAVE is None or v.get('wave',1)<=WAVE]
    for v in P_NODES:
        M=v['module']; n=v['src']; nid=v['rh'].replace('.','_'); R=pl_rows[M]; rep=[]
        assert R[n]['module']==M,(n,R[n]['module'],M)
        seen=set(); work=[n]; ndeps=set(); bdeps=set(); helpers=[]
        while work:
            x=pl_parent(R,work.pop())
            if x is None or x in seen: continue
            seen.add(x); key=(R[x]['module'],x)
            if x!=n and key in P_NODEKEY: ndeps.add(P_NODEKEY[key]['rh'].replace('.','_')); continue
            if key in P_EXT: bdeps.add(P_EXT[key]); continue
            if TREE:   # a structure's fields/constructor (own source spans) belong to the bundle that freezes the structure
                fx=pl_fact(M,x)[1]
                eb=[b for (bm,bn),b in P_EXT.items() if bm==key[0] and x.startswith(bn+'.') and pl_fact(M,bn)[1] is fx]
                if eb: bdeps.add(eb[0]); continue
            if x!=n: helpers.append(x)
            mm,f=pl_fact(M,x)
            nxt={unpriv(d) for d in set(R[x]['typeDeps'])|set(R[x]['valueDeps'])|{r['const'] for r in pl_refs[mm] if f['declStart']['offset']<=r['start']['offset'] and r['end']['offset']<=f['declEnd']['offset']}}
            work+=[d for d in nxt if d in R]
        assert nid not in ndeps,('a solution importing its own statement',nid)
        helpers.sort(key=lambda x:(PORDER.index(R[x]['module']),R[x]['startLine']))   # source order (deterministic)
        kept=[n]+helpers; bymod=collections.defaultdict(dict)
        for x in kept:
            mm,f=pl_fact(M,x)
            bymod[mm][id(f)]=pl_decl(mm,f,R,'sol' if x==n else 'helper',(n,'_root_.P2MW.S_'+nid+'.solution') if x==n else None,rep)
        body=''.join('section\n\n'+pl_skeleton(mm,bymod[mm])+'\nend\n\n' for mm in PORDER if mm in bymod).rstrip('\n')+'\n'
        body,ncom=pl_scrub(body); body=re.sub(r'\n{3,}','\n\n',body) if ncom else body
        if ML_PRE is not None:
            hits=ML_PRE.findall(body)
            if hits: body=ML_PRE.sub(lambda mo:ML_P[mo.group(1)]['to'],body); rep+=[f'rename {h} -> {ML_P[h]["to"]}' for h in sorted(set(hits))]
        for k in PC.get('proof_patches',{}).get(v['rh'],[]):
            assert body.count(k['old'])==1,('proof patch does not apply exactly once',v['rh'],k['name']); body=body.replace(k['old'],k['new']); rep.append('proof patch '+k['name'])
        mods=set(); repo=set()
        for x in kept:
            u=pl_used[M].get(x)
            if not u: continue
            for mo in set(u['typeMods'])|set(u['valueMods']):
                if mo.startswith(('Theorems.','Definitions.')): repo.add(mo)
                elif mo.startswith('Mathlib.') and not mo.startswith('Mathlib.Tactic'):
                    if pl_mexists(mo): mods.add(mo)
                    else: rep.append('unmapped Mathlib module dropped: '+mo)
        repo|={'Definitions.'+x for x in bdeps}|{'Theorems.Thm_'+x for x in ndeps}
        assert 'Theorems.Thm_'+nid not in repo,('a solution importing its own statement',nid)
        for x in repo: assert pl_repo_exists(x),('rh-lean module missing',x)
        if TREE:   # an `open` token naming a project namespace that neither this file nor its rh-lean imports declare is dropped
            av=set()
            for t in [body]+[open(os.path.join(REPO,x.replace('.','/')+'.lean'),encoding='utf-8').read() for x in repo]:
                for mm in re.finditer(r'^namespace (\S+)\s*$',t,flags=re.M):
                    q=mm.group(1).split('.'); av|={'.'.join(q[:i]) for i in range(1,len(q)+1)}
            bl=[]
            for ln in body.split('\n'):
                if ln.startswith('open '):
                    toks=[k for k in ln[5:].split() if not (k.startswith(P_PROJ) and k not in av)]
                    if not toks: continue
                    ln='open '+' '.join(toks)
                bl.append(ln)
            body='\n'.join(bl)
        # unit 12 (every plan unit; the rule stubs_plan.py applies to stubs and bundles): an `open` token naming a project or
        # repository RH namespace that neither this file nor its rh-lean import closure declares is dropped
        # unit 13: position-aware: a namespace the file itself declares counts only for the `open` lines after its `namespace`
        # line (a top-level `open RH.Thesis` before `namespace RH.Thesis.Fib` names a namespace that does not exist yet);
        # the import closure's namespaces count everywhere
        av=pl_repo_ns(repo); seen=set(); st=[]; bl=[]
        for ln in body.split('\n'):
            mm=re.match(r'^namespace (\S+)\s*$',ln)
            if mm:
                st.append(mm.group(1))
                for full in (mm.group(1),'.'.join(x for x in st if x)):
                    q=full.split('.'); seen|={'.'.join(q[:i]) for i in range(1,len(q)+1)}
            elif re.match(r'^(noncomputable )?section\b',ln): st.append(None)
            elif re.match(r'^end\b',ln) and st: st.pop()
            if ln.startswith('open '):
                toks=[k for k in ln[5:].split() if not ((k.startswith(P_PROJ) or k in P_RNS) and k not in av and k not in seen)]
                if not toks: continue
                ln='open '+' '.join(toks)
            bl.append(ln)
        body='\n'.join(bl)
        ml=sorted(mods)
        if any(mo.startswith('Mathlib.Analysis') for mo in ml):
            ml=[mo for mo in ml if not mo.startswith(('Mathlib.Algebra.Group.','Mathlib.Algebra.Ring.','Mathlib.Order.Defs','Mathlib.Order.Basic','Mathlib.Data.Nat.','Mathlib.Data.Int.','Mathlib.Logic.'))]
        for ln in body.split('\n'):   # a namespace an `open` line names must exist: import its front door
            if ln.startswith('open '):
                for tok in ln[len('open '):].split():
                    if tok in P_NS_IMPORT: assert pl_mexists(P_NS_IMPORT[tok]),tok; ml.append(P_NS_IMPORT[tok])
        ex=PC.get('extra_imports',{}).get(v['rh'],{}).get('modules',[])
        for x in ex: assert pl_mexists(x),('extra import missing at the pin',x)
        if ex: rep.append('extra_imports '+str(ex))
        imps=sorted(x for x in repo if x.startswith('Definitions.'))+sorted(x for x in repo if x.startswith('Theorems.'))+sorted(set(ml)|set(P_TACTICS)|set(ex))
        cm=PMOD[M]; hm=[PMOD[mm]['file'] for mm in PORDER if mm in bymod]
        cut=(f" lines {cm['lines'][0]}-{cm['lines'][1]} of" if 'lines' in cm else '')+(f" lines {', '.join(f'{a}-{z}' for a,z in cm['spans'])} of" if 'spans' in cm else '')+(f" with source patch(es) {[k['name'] for k in cm['source_patches']]}" if cm.get('source_patches') else '')
        hdr=(((f"-- GENERATED from {cm['origin']}@{cm['origin_commit']} :: {n}\n"
              f"-- (intake copy {pl_root(cm)}/{cm['file']}, byte-identical to the origin at that commit; compiled at the pin as module {M} =\n"
              f"-- the config preamble +{cut} the copy){' with helpers from '+', '.join(h for h in hm if h!=cm['file']) if len(hm)>1 else ''}.\n") if 'origin' in cm else
             (f"-- GENERATED from {cm['plan']}@{cm['plan_commit']} {cm['section']} :: {n}\n"
             f"-- (intake copy {pl_root(cm)}/{cm['file']}: the plan's code block verbatim; compiled at the pin as module {M} = the\n"
             f"-- config preamble +{cut} the copy){' with helpers from '+', '.join(h for h in hm if h!=cm['file']) if len(hm)>1 else ''}.\n"))+
             f"-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_{nid}.solution`;\n"
             f"-- {len(helpers)} inline helper(s) kept `private` in their source namespaces: {[h.split('.')[-1] for h in helpers]};\n"
             f"-- node dependencies imported as their Theorems/ stubs: {sorted(ndeps)}; bundles: {sorted(bdeps)}."+(f' Recorded repairs: {rep}.' if rep else '')+"\n"
             f"-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/{LAST}.json (gen.py --units {LAST}).\n"
             "-- Renaming: "+(', '.join(f'namespace `{o}` -> `{nw}`' for o,nw in P_NS.items())+'; ' if P_NS else '')+"references to node declarations -> their statement names;\n"
             "-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.\n"
             "-- Each source module in its own section; `#print axioms` lines dropped"+("; module docstrings and `/-! -/` section comments dropped" if 'origin' in cm else '')+
             (f"; {ncom} comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads)" if ncom else '')+". Do not edit; regenerate.\n")
        rel=f'Solutions/S_{nid}.lean'; p=os.path.join(REPO,rel)
        os.makedirs(os.path.dirname(p),exist_ok=True); open(p,'w',encoding='utf-8').write(hdr+'\n'.join('import '+x for x in imps)+'\n\n'+body)
        sol_rep.append({'id':nid,'src':n,'module':M,'node_deps':sorted(ndeps),'bundles':sorted(bdeps),'helpers':helpers,'report':rep})
    lev={}
    def level(i):
        if i not in lev: x=[s for s in sol_rep if s['id']==i]; lev[i]=0 if not x else 1+max([level(d) for d in x[0]['node_deps']],default=-1)
        return lev[i]
    for x in sol_rep: x['level']=level(x['id'])
    json.dump(sol_rep,open(S+'/gen_solutions.json','w'),indent=1,ensure_ascii=False)
    print(len(sol_rep),'solutions written')
    for x in sol_rep: print(' ',x['id'],'| level',x['level'],'| deps',x['node_deps'],'| bundles',x['bundles'],'| helpers',len(x['helpers']),'|',x['report'])
    print('open statements (not generated):',sorted(PC.get('open_statements',{})))
    print('not sealed (config `not_sealed`, not generated; inlined as a helper where a proof uses it):',sorted(PC.get('not_sealed',{})))
    sys.exit(0)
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
