#!/usr/bin/env python3
"""scripts/pipeline/file_unit.py — file a set of intake files into the DAG by the vendored path, end to end (Tom 2026-11-06:
"why aren't you putting the routes in the dag"). The steps are unit 33's (work_unit33/), generalised:

  /usr/bin/python3 scripts/pipeline/file_unit.py <spec.json> stage     config, layout, compile, Stage 1/2, closure -> bundles
  /usr/bin/python3 scripts/pipeline/file_unit.py <spec.json> freeze    stubs_plan.py + vendor.py, roots, lock (needs `stage`)
  /usr/bin/python3 scripts/pipeline/file_unit.py <spec.json> record    registry, ledger, blueprint chapter, backlog (after the build)

<spec.json> (scripts/pipeline/units/<unit>.spec.json):
  unit, why (Tom's words), source_root, files: [{module, file, why}], namespace_renames {old: new},
  triage: [dag/triage/<batch>.tsv ...], drop: verdict prefixes whose theorems get no node (default IN_DAG, IN_MATHLIB, COPY:
  they stay in the vendored module as helpers, never a second frozen copy of a sealed statement).
Nodes = every theorem/lemma of each file minus the dropped ones minus those a frozen definition's value uses (they go into the
bundle with it). One bundle per source module (vendor.py cuts a bundle from the one module its header names). The registry
statement of a node is its Lean statement verbatim (the triage's role column, when present, is added in words).
Plan commit of each file = its last commit. Work directory: work_<unit>/w (not built, not committed except the spec)."""
import json, os, re, subprocess, sys, collections
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SPEC = json.load(open(sys.argv[1], encoding='utf-8')); STEP = sys.argv[2]
U = SPEC['unit']; W = os.path.join(REPO, f'work_{U}', 'w'); SR = SPEC['source_root']
CFGP = os.path.join(REPO, 'scripts/pipeline/units', U + '.json')
def sh(*a, **k):
    r = subprocess.run(list(a), cwd=REPO, capture_output=True, text=True, **k)
    if r.returncode != 0: sys.exit(f'FAILED: {" ".join(a)}\n{r.stdout[-3000:]}\n{r.stderr[-3000:]}')
    return r.stdout
def commit(f): return sh('git', 'log', '-1', '--format=%h', '--', os.path.join(SR, f)).strip()
class _T(dict):   # theorem name -> triage row; a name in two files (a pasted copy) is told apart by file: T.get(name, file=...)
    def get(self, k, d=None, file=None):
        rows = dict.get(self, k)
        if not rows: return d
        if file:
            for r in rows:
                if file.endswith(r[0]) or r[0].endswith(file): return r
        return rows[0]
def triage():
    T = _T()
    for p in SPEC.get('triage', []):
        for l in open(os.path.join(REPO, p), encoding='utf-8'):
            c = l.rstrip('\n').split('\t')
            if len(c) >= 3 and c[0] != 'file': T.setdefault(c[1], []).append(c)
    return T
DROP = tuple(SPEC.get('drop', ['IN_DAG', 'IN_MATHLIB', 'COPY']))
# units 38, 41: the spec's text goes into generated headers; a word the forbidden scan reads must not be in it
assert not re.search(r'\bsorry\b|\baxiom\b|native_decide|\bunsafe\b|#eval', json.dumps(SPEC, ensure_ascii=False)), 'spec text spells a forbidden word: reword it'
def review():   # spec `review`: the docstring review (Tom: "making sure the docstrings aren't poisoned"), keyed by SOURCE name
    out = {}
    for p in SPEC.get('review', []):
        for l in open(os.path.join(REPO, p), encoding='utf-8'):
            c = l.rstrip('\n').split('\t')
            if len(c) >= 6 and c[0] != 'unit': out[c[1]] = {'verdict': c[2].split()[0] if c[2] else '', 'corrected': c[4], 'words': c[5]}
    ren = {v: k for k, v in SPEC.get('namespace_renames', {}).items()}
    def src(n):   # the review names frozen statements; map back to source names
        for new, old in ren.items():
            if n == new or n.startswith(new + '.'): return old + n[len(new):]
        return n
    return {src(n): r for n, r in out.items()} | out
def docstrings():   # Tom: docstrings rot the next session's context; "if anything it should be pointing the why on the proof path".
    # Every node with a review row gets: what its Lean statement says (the review's corrected text, or its plain sentence when the
    # source docstring was accurate), then why it is on the proof path (the triage's route and role). No status, history, dates.
    # unit 42: the triage's route/role columns are working notes ("NEW-door", "proved; d≥3 open", "sealed", file names): the
    # proof-path sentence comes only from the reviewed table (spec `proofpath`: raw_route, raw_role, clean); a raw pair with no
    # row stops the freeze; an empty clean means no proof-path sentence. Without a table there is no proof-path sentence.
    PP = {}
    for p in SPEC.get('proofpath', []):
        for l in open(os.path.join(REPO, p), encoding='utf-8'):
            c = l.rstrip('\n').split('\t')
            if len(c) >= 3 and c[0] != 'raw_route': PP[(c[0], c[1])] = c[2].strip()
    T = triage(); out = {}; missing = set()
    for n, r in review().items():
        base = r['corrected'] if r['verdict'] in ('STALE', 'FALSE', 'MISSING') and r['corrected'] else r['words']
        if not base: continue
        tr = T.get(n, []); why = ''
        if SPEC.get('proofpath') and len(tr) > 5 and tr[4] and tr[4].lower() not in ('none', '-'):
            if (tr[4], tr[5]) not in PP: missing.add((tr[4], tr[5]))
            elif PP[(tr[4], tr[5])]: why = ' Proof path: ' + PP[(tr[4], tr[5])].rstrip('.') + '.'
        out[n] = (base.rstrip() + ('' if base.rstrip().endswith('.') else '.') + why).replace('-/', '- /')
    assert not missing, ('proof-path pairs with no reviewed row', sorted(missing)[:5], len(missing))
    return out
JARGON = re.compile(r'NEW-door|NEW DOOR|not in ROUTES|\bLIVE\b|\bproved\b|\bproven\b|\bsealed\b|closed in [A-Z]|\bsorry\b|IN_DAG|\bCOPY\b|'
                    r'\.lean\b|\bunit \d+|20\d\d-\d\d-\d\d|auto field|no door consumes|\bOpenAI\b|\bOAI\b|\bTom\b|rh-lean')
def lint_docstrings(cfg):   # unit 42: every generated statement docstring of this unit is free of triage jargon and status
    bad = []
    for n in cfg['nodes']:
        t = open(f"{REPO}/Theorems/Thm_{n.get('id', n['rh'].replace('.', '_'))}.lean", encoding='utf-8').read()
        for d in re.findall(r'/--(.*?)-/', t, re.S):
            m = JARGON.search(d)
            if m: bad.append((n['rh'], m.group(0), d.strip()[:160]))
    for b in bad[:25]: print('   jargon', *b, sep=' | ')
    assert not bad, f'{len(bad)} docstrings carry triage jargon or status'
def imported_bundles():   # spec `import_bundles`: sealed Def bundles of earlier units whose definitions this unit's statements use
    out = {}
    for b in SPEC.get('import_bundles', []):
        h = open(os.path.join(REPO, 'Definitions', b + '.lean'), encoding='utf-8').readline()
        for n in h.split(' :: ', 1)[1].split(','): out[n.strip()] = b
    return out
EXTRA = ':'.join(os.path.join(REPO, d) for d in SPEC.get('extra_build', []))   # spec `extra_build`: earlier units' work builds (their Plans.* oleans)
def run_rows():
    R = {}
    for f in SPEC['files']:
        p = f"{W}/run/{f['module']}/decl_graph.jsonl"
        if not os.path.exists(p): return None
        for l in open(p):
            if l.strip(): r = json.loads(l); R[r['userName']] = r
    return R
def config(bundle):
    global RUN
    RUN = run_rows()
    T = triage(); absorbed = {n for _, n in bundle}; mods = []; nodes = []; dropped = []; unseen = []; helper = []
    TMODS = {}
    for f in SPEC['files']:
        p = f"{W}/run/{f['module']}/used_mods.jsonl"
        if os.path.exists(p):
            for l in open(p, encoding='utf-8'):
                if l.strip(): u = json.loads(l); TMODS[u['name']] = u['typeMods']
    for f in SPEC['files']:
        src = open(os.path.join(REPO, SR, f['file']), encoding='utf-8').read(); c = commit(f['file'])
        mods.append({'module': f['module'], 'file': f['file'], 'plan': f"{SR}/{f['file']}", 'plan_commit': c,
                     'section': (f"(lines {', '.join(f'{a}-{z}' for a, z in f['spans'])}; commit {c}, {f['why']})" if f.get('spans') else f"(whole file; commit {c}, {f['why']})"),
                     'preamble': f.get('preamble', ''), **({'spans': f['spans']} if f.get('spans') else {}),
                     **({'source_patches': f['source_patches']} if f.get('source_patches') else {})})   # unit 42: as stubs_plan.py / vendor.py apply them
        if f.get('spans'):   # a span-cut file: only its kept lines count (a pasted copy is left out and imported instead)
            L = src.split('\n'); src = '\n'.join('\n'.join(L[a - 1:z]) for a, z in f['spans'])
        # theorem names with their enclosing namespace (nesting-aware, `end` closes)
        st = [];
        for ln in src.split('\n'):
            m = re.match(r'^namespace (\S+)\s*$', ln); sc = re.match(r'^(?:noncomputable )?section\b', ln); e = re.match(r'^end\b', ln)
            if m: st.append(m.group(1)); continue
            if sc: st.append(None); continue   # a section opens a scope with no name: `end` must close it, not a namespace
            if e and st: st.pop(); continue
            t = re.match(r'^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma) (\S+)', ln)
            if t:
                full = '.'.join([x for x in st if x] + [t.group(1)])
                v = T.get(full, [None, None, ''], file=f['file'])[2]
                if full in absorbed: continue
                if v.startswith(DROP): dropped.append((full, v)); continue
                if RUN and full not in RUN: unseen.append(full); continue   # a `theorem` line inside a comment: Lean's declaration graph decides
                vm = [x for x in TMODS.get(full, []) if x.startswith('Vendor.') and not x.startswith('Vendor.FLT.Definitions.')]
                if vm: helper.append((full, vm)); continue   # unit 42: its statement names a definition frozen nowhere (only in a vendored module): a helper, not a node
                ren = full
                for o, n in SPEC.get('namespace_renames', {}).items():
                    if ren == o or ren.startswith(o + '.'): ren = n + ren[len(o):]
                nodes.append({'module': f['module'], 'src': full, 'rh': ren})
    if RUN is not None:   # unit 42: the bridge_port.* modules gave Lean's graph no rows (it records `Plans.*` only); 54 theorems vanished
        for f in SPEC['files']:
            assert sum(1 for l in open(f"{W}/run/{f['module']}/decl_graph.jsonl") if l.strip()), ('no declaration-graph rows: module must be Plans.*', f['module'])
        for h, vm in helper: print('   helper (statement uses a definition only in', vm, '):', h)
        if unseen: print(f'{len(unseen)} theorem lines Lean does not declare (commented out?):', *unseen[:20], sep='\n   ')
    seen_ids = {}   # unit 38: a file id unique up to case (macOS's disk folds case: LC.G_nonneg and LC.g_nonneg were one file)
    for nd in nodes:
        i = nd['rh'].replace('.', '_'); k = i.lower(); j = 2
        while k in seen_ids: i = nd['rh'].replace('.', '_') + f'_{j}'; k = i.lower(); j += 1
        seen_ids[k] = 1; nd['id'] = i
    # unit 44: spec `open` (source names): statements with no proof in the source. The node is marked `open`: its frozen
    # statement keeps `by sorry` and gets no solution (vendor.py skips it and cuts its declaration from the vendored module);
    # `record` registers it as a Conjecture with no ledger row, as widen_core. Nothing else in the module may use it.
    OPEN = set(SPEC.get('open', []))
    for nd in nodes:
        if nd['src'] in OPEN: nd['open'] = True
    if RUN is not None: assert OPEN <= {nd['src'] for nd in nodes}, ('open statement is not a node', OPEN - {nd['src'] for nd in nodes})
    bundles = {}
    for m, n in bundle: bundles.setdefault('Def_' + m.split('.')[-1] if not SPEC.get('bundle_prefix') else SPEC['bundle_prefix'] + m.split('.')[-1], []).append([m, n])
    cfg = {'unit': U, 'source_kind': 'plan', 'source_root': SR, 'why': SPEC['why'],
           'source_env': "Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (the pin) with rh-lean's built modules on the path; each laid-out module compiles as it is",
           'scoped_context': True, 'modules': mods, 'namespace_renames': SPEC.get('namespace_renames', {}),
           'external_bundles': {b: {'decls': d, 'why': f"the definitions (and the lemmas their values use) that the {U} node statements of {d[0][0].split('.')[-1]}.lean need; frozen with this unit"} for b, d in bundles.items()},
           'open_statements': {}, 'extra_imports': {}, 'mathlib_renames': {}, 'proof_patches': {}, 'nodes': nodes,
           'imported_bundles': imported_bundles(),
           'docstrings': docstrings(),
           'imported_nodes': {n['rh']: 'Theorems.Thm_' + n['rh'].replace('.', '_') for u in SPEC.get('import_units', [])
                              for n in json.load(open(os.path.join(REPO, 'scripts/pipeline/units', u + '.json')))['nodes']}}
    json.dump(cfg, open(CFGP, 'w'), indent=1, ensure_ascii=False)
    return cfg, dropped
def layout(cfg):
    for c in cfg['modules']:
        t = open(os.path.join(REPO, SR, c['file']), 'rb').read()
        if 'spans' in c: L = t.splitlines(keepends=True); t = b''.join(b''.join(L[a - 1:z]) for a, z in c['spans'])
        for k in c.get('source_patches', []):   # unit 42: e.g. an import renamed with its module
            assert t.count(k['old'].encode()) == 1, k['name']; t = t.replace(k['old'].encode(), k['new'].encode())
        p = os.path.join(W, 'src', c['module'].replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'wb').write(c['preamble'].encode() + t)
LEAN = lambda: sh('lake', 'env', 'which', 'lean').strip()
BASE = lambda: sh('lake', 'env', 'printenv', 'LEAN_PATH').strip()
def compile_all(cfg):
    for d in SPEC.get('extra_build', []):   # Lean resolves a module prefix in the first search-path root that has it: copy, do not chain
        os.makedirs(f'{W}/build', exist_ok=True); subprocess.run(['cp', '-Rn', os.path.join(REPO, d) + '/.', f'{W}/build/'], check=True)
    lean, base = LEAN(), BASE(); env = dict(os.environ, LEAN_PATH=f'{W}/build:' + (EXTRA + ':' if EXTRA else '') + base); os.makedirs(f'{W}/log', exist_ok=True)
    for c in cfg['modules']:
        p = c['module'].replace('.', '/'); os.makedirs(os.path.dirname(f'{W}/build/{p}'), exist_ok=True)
        r = subprocess.run([lean, '-DautoImplicit=false', '-R', f'{W}/src', '-o', f'{W}/build/{p}.olean', '-i', f'{W}/build/{p}.ilean', f'{W}/src/{p}.lean'],
                           cwd=REPO, capture_output=True, text=True, env=env)
        open(f'{W}/log/{c["module"]}.txt', 'w').write(r.stdout + r.stderr)
        errs = (r.stdout + r.stderr).count('error:'); print(f"{c['module']}: exit {r.returncode}, errors {errs}")
        if r.returncode: sys.exit(f'compile failed: {W}/log/{c["module"]}.txt')
def stage_all(cfg):
    lean, base = LEAN(), BASE(); env = dict(os.environ, LEAN_PATH=f'{W}/build:' + (EXTRA + ':' if EXTRA else '') + base)
    tm = open(os.path.join(REPO, 'work_unit33/w/used_mods.tmpl.lean'), encoding='utf-8').read()
    for c in cfg['modules']:
        m = c['module']; d = f'{W}/run/{m}'; os.makedirs(d, exist_ok=True); p = m.replace('.', '/')
        s1 = open(os.path.join(REPO, 'scripts/extract_decl_graph.lean'), encoding='utf-8').read()
        s1 = re.sub(r'^import SumSquares$', f'import {m}', s1, flags=re.M).replace('let projPrefix := `SumSquares', 'let projPrefix := `Plans')
        assert 'projPrefix := `Plans' in s1; open(f'{d}/stage1.lean', 'w').write(s1)
        open(f'{d}/used_mods.lean', 'w').write(tm.replace('import MODULE', f'import {m}'))
        for a, out in [('stage1.lean', 'stage1.log'), ('used_mods.lean', 'used_mods.log')]:
            r = subprocess.run([lean, f'--root={d}', a], cwd=d, capture_output=True, text=True, env=env); open(f'{d}/{out}', 'w').write(r.stdout + r.stderr)
            if r.returncode: sys.exit(f'stage failed: {d}/{out}')
        r = subprocess.run([lean, f'--root={W}/src', '--run', os.path.join(REPO, 'scripts/extract_sketch_info.lean'), f'{p}.lean'], cwd=f'{W}/src', capture_output=True, text=True, env=env)
        open(f'{d}/sketch_info.jsonl', 'w').write(r.stdout)
        if r.returncode: sys.exit(f'stage 2 failed for {m}: {r.stderr[-1500:]}')
        print(f"{m}: rows {sum(1 for _ in open(f'{d}/decl_graph.jsonl'))}")
def closure(cfg):
    R = {}
    for c in cfg['modules']:
        for l in open(f"{W}/run/{c['module']}/decl_graph.jsonl"):
            if l.strip(): r = json.loads(l); R[r['userName']] = r
    own = {c['module'] for c in cfg['modules']}
    def par(x):   # unit 38: a private dependency (`_private.<Module>.0.<name>`) is the row `<name>`; a bundled one goes in unpriv'd
        if x.startswith('_private.') and '.0.' in x: x = x.split('.0.', 1)[1]
        # a declaration of an earlier unit's module (imported Plans.*) is sealed already: the closure stops there
        while x in R and R[x]['startLine'] <= 0 and '.' in x: x = x.rsplit('.', 1)[0]
        return x if x in R and R[x]['startLine'] > 0 and R[x]['module'] in own else None
    def aux(ds, vis=None):   # unit 38: an auxiliary constant (`f._proof_1`, startLine 0) folds into its parent: its own deps count too
        vis = set() if vis is None else vis; out = []
        for x in ds:
            if x.startswith('_private.') and '.0.' in x: x = x.split('.0.', 1)[1]
            if x in R and R[x]['startLine'] <= 0 and x not in vis:
                vis.add(x); out += [par(y) for y in R[x]['typeDeps'] + R[x]['valueDeps']] + aux(R[x]['typeDeps'] + R[x]['valueDeps'], vis)
        return out
    KIDS = {}
    for x in R:
        if R[x]['startLine'] <= 0 and '.' in x: KIDS.setdefault(x.rsplit('.', 1)[0], []).append(x)
    seen = set()
    for n in cfg['nodes']:
        todo = [par(d) for d in R[n['src']]['typeDeps']]
        while todo:
            d = todo.pop()
            if not d or d in seen: continue
            seen.add(d); todo += [par(x) for x in R[d]['typeDeps']] + [par(x) for x in R[d]['valueDeps']] + aux(R[d]['typeDeps'] + R[d]['valueDeps'])
            kids = [x for x in KIDS.get(d, [])]   # unit 41: a structure's constructor and field projections carry its field types (HyperbolicData.term_spec names hypSummand)
            todo += [par(y) for x in kids for y in R[x]['typeDeps'] + R[x]['valueDeps']] + aux([y for x in kids for y in R[x]['typeDeps'] + R[x]['valueDeps']])
    return [[R[d]['module'], d] for d in sorted(seen, key=lambda d: ([c['module'] for c in cfg['modules']].index(R[d]['module']), R[d]['startLine']))]
if STEP in ('stage', 'rebundle'):   # unit 38: `rebundle` recomputes the closure from the existing Stage 1/2 runs (no recompile)
    if STEP == 'stage': cfg, dropped = config([]); layout(cfg); compile_all(cfg); stage_all(cfg)
    cfg, dropped = config([])   # now with Lean's declaration graph: only real declarations are nodes
    b = closure(cfg); json.dump(b, open(f'{W}/bundle.json', 'w'), indent=0, ensure_ascii=False)
    cfg, dropped = config(b); b2 = closure(cfg); assert b2 == b or set(map(tuple, b2)) <= set(map(tuple, b)), 'closure moved'
    print(f'{len(cfg["nodes"])} nodes, {len(b)} bundled declarations, {len(dropped)} dropped (already sealed / Mathlib / a copy):')
    for n, v in dropped: print('   drop', n, '|', v[:80])
elif STEP == 'freeze':
    b = json.load(open(f'{W}/bundle.json')); cfg, _ = config(b); layout(cfg)
    print(sh('/usr/bin/python3', 'scripts/pipeline/stubs_plan.py', f'{W}/run', '.', '--units', U).count('+'), 'files written by stubs_plan')
    print(sh('/usr/bin/python3', 'scripts/pipeline/vendor.py', U, W).strip().split('\n')[-1])
    lint_docstrings(cfg)
    sh('sh', 'scripts/mk_roots.sh'); print(sh('sh', 'scripts/lock-update.sh').strip())
elif STEP == 'record':
    cfg = json.load(open(CFGP)); T = triage(); MOD = {m['module']: m for m in cfg['modules']}; tom = SPEC['tom']
    def q(s): return s.replace('\\', '\\\\').replace('"', '\\"')
    nodes = []; trans = []; labs = {}
    # 2026-11-10 (Tom: "wire them in"): a unit re-run with more nodes registers only the new ones; a node already in the
    # registry keeps its entry and ledger row (the chapter is rewritten with every node)
    REG = open(f'{REPO}/dag/nodes.yaml', encoding='utf-8').read()
    for n in cfg['nodes']:
        m = MOD[n['module']]; nid = n.get('id', n['rh'].replace('.', '_')); th = open(f'{REPO}/Theorems/Thm_{nid}.lean', encoding='utf-8').read()
        lab = re.search(r'@\[blueprint "([^"]+)"', th).group(1); labs[n['rh']] = lab
        if f'\n  - id: {nid}\n' in REG or REG.startswith(f'  - id: {nid}\n'): continue
        sig = re.search(r'^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma) \S+(.*?):= by ' + ('sorry' if n.get('open') else 'p2m_exact_reverting'), th, re.S | re.M).group(1)
        sig = ' '.join(sig.split()).replace('`', "'")
        role = T.get(n['src'], [''] * 6, file=MOD[n['module']]['file']); rv = review().get(n['src'], {})
        words = ((' ' + rv['words']) if rv.get('words') else '') + (f" Route: {role[4]}; {role[5]}." if len(role) > 5 and role[4] else '')
        nodes.append(f"  - id: {nid}\n    name: {n['rh']}\n    tier: {'Conjecture' if n.get('open') else 'Theorem'}\n    statement: >-\n      Lean statement: `{sig}`.{q(words) if False else words}\n"
                     f"    source: \"{q(m['plan'])} {q(m['section'])} :: {q(n['src'])} @ {m['plan_commit']} (intake copy {q(m['plan'])}; {U})\"\n    receipts: []\n    blueprint: {lab}\n")
        if n.get('open'): continue   # unit 44: an open statement has no solution, so no ledger row (widen_core)
        trans.append(f"  - source: \"{q(m['plan'])}@{m['plan_commit']} {q(m['section'])} (intake copy {q(m['plan'])}) :: {q(n['src'])}\"\n    node: {nid}\n    stage: verified\n"
                     f"    note: \"{U} node ({q(tom)}); frozen and sealed on main by scripts/pipeline/file_unit.py (stubs_plan.py, vendor.py {U}): `theorem solution : type_of% @{q(n['rh'])}_vendored`, compiled once in module {'Vendor.' + '.'.join(n['module'].split('.')[1:])}; lake build ok\"\n")
    LEDGER = open(f'{REPO}/dag/transfer.yaml', encoding='utf-8').read()
    for b, v in cfg['external_bundles'].items():
        for mm, name in v['decls']:
            m = MOD[mm]
            if f':: {q(name)}"\n    node: def:{b}\n' in LEDGER: continue   # 2026-11-10: a re-run keeps the bundle's existing rows
            trans.append(f"  - source: \"{q(m['plan'])}@{m['plan_commit']} {q(m['section'])} (intake copy {q(m['plan'])}) :: {q(name)}\"\n    node: def:{b}\n    stage: verified\n"
                         f"    note: \"{U} Def bundle ({q(tom)}); cut verbatim by scripts/pipeline/stubs_plan.py --units {U}; removed from {'Vendor.' + '.'.join(mm.split('.')[1:])} by vendor.py, which imports the bundle\"\n")
    open(f'{REPO}/dag/nodes.yaml', 'a', encoding='utf-8').write(''.join(nodes)); open(f'{REPO}/dag/transfer.yaml', 'a', encoding='utf-8').write(''.join(trans))
    ch = SPEC['chapter']; out = [r'\chapter{' + SPEC['title'] + '}', SPEC['intro'], '']
    for c in cfg['modules']:
        out += [r'\section*{\texttt{' + c['file'].replace('_', r'\_') + '}}', '']
        out += [r'\inputleannode{' + labs[n['rh']] + '}' for n in cfg['nodes'] if n['module'] == c['module']] + ['']
    open(f'{REPO}/blueprint/src/chapters/{ch}.tex', 'w').write('\n'.join(out))
    ct = open(f'{REPO}/blueprint/src/content.tex').read()
    if ch not in ct:
        last = re.findall(r'\\input\{chapters/[^}]+\}', ct)[-1]; ct = ct.replace(last, last + '\n\\input{chapters/' + ch + '}', 1); open(f'{REPO}/blueprint/src/content.tex', 'w').write(ct)
    bl = open(f'{REPO}/dag/backlog.tsv', encoding='utf-8').read().split('\n'); files = {f"{SR}/{f['file']}" for f in SPEC['files']}
    bl = ['\t'.join([f'SEALED({U})'] + l.split('\t')[1:]) if len(l.split('\t')) == 4 and l.split('\t')[3] in files else l for l in bl]
    open(f'{REPO}/dag/backlog.tsv', 'w', encoding='utf-8').write('\n'.join(bl))
    print(f'{len(nodes)} registry entries, {len(trans)} ledger rows, chapter {ch}')
