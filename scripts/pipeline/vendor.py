#!/usr/bin/env python3
# scripts/pipeline/vendor.py — vendored solutions for a plan unit (Tom 2026-11-01: "yeah please here", on compiling each
# source module once and letting a Solution point at its compiled theorem instead of re-cutting it per node).
#
#   /usr/bin/python3 scripts/pipeline/vendor.py <unit> <stage-dir>
#
# <stage-dir> is the unit's Stage 1/2 run (the directory holding run/<Module>/{sketch_info,decl_graph}.jsonl, written at
# Gate A). For each laid-out module Plans.<X>.<M> of the unit config (in config order) it writes Vendor/<X>/<M>.lean:
#   * the module text exactly as laid out at Gate A (config preamble + the intake copy's spans + recorded source patches),
#     asserted byte-equal to <stage-dir>/src/<module path>.lean;
#   * minus the declarations frozen in the unit's Definitions/ bundles (their Stage 2 spans, docstring included), so the
#     vendored theorems are stated over the frozen definitions themselves;
#   * the config's namespace renames applied to whole tokens (as the generator does);
#   * every node theorem of the unit renamed `<name>_vendored` (whole identifier tokens, here and in later modules), so no
#     vendored name collides with its frozen statement;
#   * imports: the copy's Mathlib/Lean imports, `Plans.<X>.<N>` -> `Vendor.<X>.<N>`, and every Definitions/ bundle that holds
#     a removed declaration of this module.
# For each node of the unit it writes Solutions/S_<id>.lean: `theorem solution : type_of% @V := @V` with V = <name>_vendored
# theorem, in `namespace P2MW.S_<id>`, and gives the frozen statement its closing line and its two imports.
# Every proof is still checked by the kernel, once, in the vendored module.
#
# Later waves (unit 17 wave 2; `--wave N` writes the solutions of wave N only, default 1): a bundle of wave k > 1 may import a
# sealed statement (rule J2), whose solution imports the vendored module, so the vendored module must not import that bundle
# nor define its names. Its declarations are removed from Vendor/<X>/<M>.lean like every bundle's, and every declaration of
# the module that depends on them (transitively, Stage 1 type/value deps) moves, with its scoped context (the namespaces and
# sections open at it and their open / variable / universe lines), to Vendor/<X>/<M>_wave<k>.lean, which imports
# Vendor/<X>/<M> and the bundles of waves <= k. A wave-1 node never moves (asserted).
#
# Recorded span-drops (module config `vendor_drop`: {spans: [[a, z], ...] 1-based inclusive lines of the laid-out module,
# imports: [...], why}): a module that pasted files vendored elsewhere (unit 17's GaloisDickson carried four Anthropic FLT
# files, now under Vendor/FLT) drops those lines and imports the vendored copies instead. Bundle cuts inside a dropped span
# are subsumed; a node declaration inside one is refused.
import json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
UNIT, STAGE = sys.argv[1], sys.argv[2]
WAVE = int(sys.argv[sys.argv.index('--wave') + 1]) if '--wave' in sys.argv else 1
CFG = json.load(open(os.path.join(REPO, 'scripts/pipeline/units', UNIT + '.json'), encoding='utf-8'))
assert CFG['source_kind'] == 'plan'
NSREN = CFG.get('namespace_renames', {})
MODS = CFG['modules']

def jsonl(p): return [json.loads(l) for l in open(p, encoding='utf-8') if l.strip()]
BWAVE = {b: v.get('wave', 1) for b, v in CFG.get('external_bundles', {}).items()}

def comment_spans(t):   # `--` to end of line, nested `/- -/` (doc comments too); string literals skipped
    out = []; i = 0; n = len(t)
    while i < n:
        if t[i] == '"':
            i += 1
            while i < n and t[i] != '"': i += 2 if t[i] == '\\' else 1
            i += 1
        elif t.startswith('--', i): j = t.find('\n', i); j = n if j == -1 else j; out.append((i, j)); i = j
        elif t.startswith('/-', i):
            d = 0; j = i
            while j < n:
                if t.startswith('/-', j): d += 1; j += 2
                elif t.startswith('-/', j):
                    d -= 1; j += 2
                    if d == 0: break
                else: j += 1
            out.append((i, j)); i = j
        else: i += 1
    return out

def scoped_context(full):   # the rule of stubs_plan.py's scoped_context: (namespace, [section openers with their open/variable/universe lines])
    cs = comment_spans(full); pos = 0; root = []; st = []; cont = False
    for ln in full.split('\n'):
        inc = any(a <= pos < z for a, z in cs); pos += len(ln) + 1
        if inc: cont = False; continue
        tgt = st[-1][2] if st else root
        if cont and ln[:1] in (' ', '\t') and ln.strip(): tgt[-1] += '\n' + ln; continue
        cont = False
        mm = re.match(r'^namespace (\S+)\s*$', ln); ms = re.match(r'^(noncomputable )?section\b', ln)
        if mm: st.append(('ns', mm.group(1), []))
        elif ms: st.append(('sec', None, ['noncomputable section'] if ms.group(1) else []))
        elif re.match(r'^end\b', ln):
            me = re.match(r'^end\s+(\S+)', ln); k = len(me.group(1).split('.')) if me else 1
            for _ in range(k):
                if st: st.pop()
        elif ln.rstrip().endswith(' in'): continue
        elif ln.startswith(('open ', 'universe ')): tgt.append(ln.rstrip())
        elif ln.startswith('variable '): tgt.append(ln.rstrip()); cont = True
    ns = '.'.join(x[1] for x in st if x[0] == 'ns')
    nc = any('noncomputable section' in e[2] for e in st)
    lines = [x for x in root + [y for e in st for y in e[2]] if x != 'noncomputable section']
    return ns, nc, list(dict.fromkeys(lines))

def laid_out(c):
    root = os.path.join(REPO, c['root']) if 'root' in c else os.path.join(REPO, CFG['source_root'])
    t = open(os.path.join(root, c['file']), 'rb').read()
    if 'lines' in c: a, z = c['lines']; t = b''.join(t.splitlines(keepends=True)[a - 1:z])
    if 'spans' in c: L = t.splitlines(keepends=True); t = b''.join(b''.join(L[a - 1:z]) for a, z in c['spans'])
    for k in c.get('source_patches', []):
        assert t.count(k['old'].encode()) == 1, (c['module'], k['name']); t = t.replace(k['old'].encode(), k['new'].encode())
    return c['preamble'].encode() + t

# bundles: Definitions/ files of this unit, by the module they were cut from and the source names they hold
bundles = {}   # module -> {bundle: set(names)}
for fn in sorted(os.listdir(os.path.join(REPO, 'Definitions'))):
    if not fn.endswith('.lean'): continue
    head = open(os.path.join(REPO, 'Definitions', fn), encoding='utf-8').read().split('\n', 3)
    m = re.search(r'laid out at the pin as module (Plans\.[\w.]+)', head[1] if len(head) > 1 else '')
    if not (m and head[0].startswith('-- GENERATED definitions from') and ' :: ' in head[0]): continue
    if m.group(1) not in {c['module'] for c in MODS}: continue
    names = [n.strip() for n in head[0].split(' :: ', 1)[1].split(',')]
    bundles.setdefault(m.group(1), {}).setdefault(fn[:-5], set()).update(names)
# unit 23 wave 2 (config `reuse: true` on an external bundle): a bundle frozen by an EARLIER unit, whose declarations a source
# module of this unit carries verbatim under the same name after the namespace renames (ricci_brandt/BrandtData.lean's B167 is
# unit 10's frozen RH.Thesis.BrandtData.B167): those declarations are cut like this unit's own bundles' and the frozen bundle is
# imported. `decls` gives the source names in the module that carries them. The bundle file itself is never rewritten.
for b, v in CFG.get('external_bundles', {}).items():
    if not v.get('reuse'): continue
    assert os.path.exists(os.path.join(REPO, 'Definitions', b + '.lean')), ('reused bundle missing', b)
    for m_, n_ in v['decls']: bundles.setdefault(m_, {}).setdefault(b, set()).add(n_)

def nsren_text(t):
    for o, n in NSREN.items():
        t = t.replace('_root_.' + o + '.', '_root_.' + n + '.')   # unit 37: `def _root_.RH.Plans.X.f` is renamed with its namespace
        t = re.sub(r'(?<![\w.])' + re.escape(o) + r'(?=[.\s]|$)', n, t)
    return t

shorts = sorted({n['rh'].rsplit('.', 1)[-1] for n in CFG['nodes']}, key=len, reverse=True)
TOK = re.compile(r"(?<![\w'])(" + '|'.join(map(re.escape, shorts)) + r")(?![\w'])")
SCAN = re.compile(r'\baxiom\b|native_decide|decide \+native|\bunsafe\b|@\[extern|@\[implemented_by|\bpartial def\b|#eval|debug\.skipKernelTC|\bsorry\b')
def scrub_comments(t):
    # a word the forbidden scan reads, inside a comment or docstring only, is respelled (`axiom` -> `ax-iom`); code is untouched
    out = []; i = 0; n = len(t); depth = 0; start = None
    while i < n:
        if depth == 0 and t.startswith('"', i):
            j = i + 1
            while j < n and t[j] != '"': j += 2 if t[j] == '\\' else 1
            out.append(t[i:j + 1]); i = j + 1; continue
        if depth == 0 and t.startswith('--', i):
            j = t.find('\n', i); j = n if j < 0 else j
            out.append(SCAN.sub(lambda m: m.group(0)[:2] + '-' + m.group(0)[2:], t[i:j])); i = j; continue
        if t.startswith('/-', i):
            if depth == 0: start = i
            depth += 1; i += 2; continue
        if depth and t.startswith('-/', i):
            depth -= 1; i += 2
            if depth == 0: out.append(SCAN.sub(lambda m: m.group(0)[:2] + '-' + m.group(0)[2:], t[start:i]))
            continue
        if depth == 0: out.append(t[i])
        i += 1
    return ''.join(out)

MIDX = {c['module']: i for i, c in enumerate(MODS)}
def vendor_names(t, M=None):   # unit 37: only names of nodes in module M or earlier (the ones M can see) are renamed in M
    if M is None: return TOK.sub(lambda m: m.group(1) + '_vendored', t)
    sh = sorted({n['rh'].rsplit('.', 1)[-1] for n in CFG['nodes'] if MIDX.get(n.get('module'), 0) <= MIDX[M]}, key=len, reverse=True)
    if not sh: return t
    tok = re.compile(r"(?<![\w'])(" + '|'.join(map(re.escape, sh)) + r")(?![\w'])")
    return tok.sub(lambda m: m.group(1) + '_vendored', t)

written = []; MOVED_TO = {}   # (module, source name) -> vendored module of a later wave
for c in MODS:
    M = c['module']; X, short = M.split('.')[1], M.split('.')[-1]
    sub = M.split('.')[1:-1]   # unit 23 wave 2: a module Plans.<X>.<D>.<M> (its imports name it so) goes to Vendor/<X>/<D>/<M>.lean; for Plans.<X>.<M> this is Vendor/<X>/<M>.lean as before
    vmod = 'Vendor.' + '.'.join(sub + [short])
    t = laid_out(c)
    ref = os.path.join(STAGE, 'src', M.replace('.', '/') + '.lean')
    assert open(ref, 'rb').read() == t, ('laid-out text differs from Gate A', M)
    facts = [f for f in jsonl(os.path.join(STAGE, 'run', M, 'sketch_info.jsonl')) if f['kind'] == 'decl']
    rows = {r['userName']: r for r in jsonl(os.path.join(STAGE, 'run', M, 'decl_graph.jsonl'))}
    cut = set(); used_bundles = set(); later = {}   # later: name -> wave of a later-wave bundle declaration of this module
    for b, names in bundles.get(M, {}).items():
        if BWAVE.get(b, 1) > 1: later.update({n: BWAVE[b] for n in names})
        for n in names:
            r = rows.get(n)
            if r is None or r['startLine'] <= 0: continue
            g = [f for f in facts if f['declStart']['line'] <= r['startLine'] <= f['declEnd']['line']]
            if len(g) != 1: continue
            f = g[0]; s = min((f['docstring'] or {}).get('start', f['declStart'])['offset'], f['declStart']['offset'])   # unit 29: a leading `open X in` / `set_option .. in` belongs to the cut declaration
            cut.add((s, f['declEnd']['offset']))
            if BWAVE.get(b, 1) == 1: used_bundles.add(b)
    # unit 44: an open node (config `open`: no proof in the source) is cut from the vendored module, docstring included; its
    # frozen statement keeps `by sorry` and gets no solution. A reference to it elsewhere in the module is refused below.
    OPENS = {x['src'] for x in CFG['nodes'] if x.get('module') == M and x.get('open')}
    open_cut = []
    for n in OPENS:
        r = rows[n]; g = [f for f in facts if f['declStart']['line'] <= r['startLine'] <= f['declEnd']['line']]
        assert len(g) == 1, ('open node declaration not found', M, n); f = g[0]
        s = min((f['docstring'] or {}).get('start', f['declStart'])['offset'], f['declStart']['offset'])
        cut.add((s, f['declEnd']['offset'])); open_cut.append((s, f['declEnd']['offset']))
    # bundles of modules this one imports (their removed names are referenced here too)
    for d in re.findall(rb'^import (Plans\.[\w.]+)', t, flags=re.M):
        used_bundles.update(x for x in bundles.get(d.decode(), {}).keys() if BWAVE.get(x, 1) == 1)
    # later waves: the declarations depending on a later-wave bundle declaration move to <M>_wave<k>
    def par(x):
        while x in rows and rows[x]['startLine'] <= 0 and '.' in x: x = x.rsplit('.', 1)[0]
        return x if x in rows and rows[x]['startLine'] > 0 else None
    moved = {}; ch = True
    while ch:
        ch = False
        for n, r in rows.items():
            if r['startLine'] <= 0 or n in later or n in moved: continue
            w = [later.get(d) or moved.get(d) for d in map(par, r['typeDeps'] + r['valueDeps']) if d in later or d in moved]
            if w: moved[n] = max(w); ch = True
    nodes_w1 = {x['src'] for x in CFG['nodes'] if x.get('module') == M and x.get('wave', 1) == 1}
    assert not (set(moved) & nodes_w1), ('a wave-1 node depends on a later-wave bundle', M, set(moved) & nodes_w1)
    mv = {}   # wave -> [(start, end, name)]
    for n, w in moved.items():
        g = [f for f in facts if f['declStart']['line'] <= rows[n]['startLine'] <= f['declEnd']['line']]
        assert len(g) == 1, (M, n); f = g[0]; s = (f['docstring'] or {}).get('start', f['declStart'])['offset']
        mv.setdefault(w, set()).add((s, f['declEnd']['offset'], f['declStart']['offset'])); cut.add((s, f['declEnd']['offset']))
        MOVED_TO[(M, n)] = f'{vmod}_wave{w}'
    vd = c.get('vendor_drop')
    if vd:
        L = t.splitlines(keepends=True); off = [0]
        for x in L: off.append(off[-1] + len(x))
        drops = [(off[a - 1], off[z]) for a, z in vd['spans']]
        for s, e in list(cut):
            ins = [d for d in drops if d[0] <= s and e <= d[1]]
            assert ins or all(e <= d[0] or d[1] <= s for d in drops), ('a cut straddles a dropped span', M, s, e)
            if ins: cut.discard((s, e))
        for n in [x['src'] for x in CFG['nodes'] if x.get('module') == M]:
            r = rows.get(n); assert r is None or not any(off[a - 1] <= sum(len(x) for x in L[:r['startLine'] - 1]) < off[z] for a, z in vd['spans']), ('node in a dropped span', n)
        cut |= set(drops)
    orig = t
    # unit 42: a node is renamed `_vendored` exactly where Lean resolved a reference to it (Stage 2's `ref` facts, which include
    # each declaration's own name), not by matching its short name as a word: `SpecialQ.symm` made every `h.symm`, `Eq.symm`
    # and the `symm` tactic `symm_vendored`. The insertions are applied with the cuts, in one descending pass over the bytes.
    NSRC = {x['src'] for x in CFG['nodes']}
    ins = []
    for f in jsonl(os.path.join(STAGE, 'run', M, 'sketch_info.jsonl')):
        if f['kind'] != 'ref' or f['const'] not in NSRC: continue
        a, z = f['start']['offset'], f['end']['offset']
        assert t[a:z].decode('utf-8').endswith(f['const'].rsplit('.', 1)[-1]), ('reference text does not end with the name', M, f['const'], t[a:z])
        if f['const'] in OPENS: assert any(cs <= a and z <= ce for cs, ce in open_cut), ('the module uses an open statement', M, f['const']); continue
        if not any(cs <= a and z <= ce for cs, ce in cut): ins.append(z)
    for n in (x['src'] for x in CFG['nodes'] if x.get('module') == M):   # each node's own declaration name (not always a `ref` fact)
        r = rows.get(n); g = [f for f in facts if r and f['declStart']['line'] <= r['startLine'] <= f['declEnd']['line']]
        assert len(g) == 1, ('node declaration not found', M, n); f = g[0]
        hd = t[f['declStart']['offset']:f['valStart']['offset']].decode('utf-8')
        mm = re.search(r"(?:^|\s)(?:theorem|lemma)\s+(\S*?" + re.escape(f['nameText']) + r")(?![\w'])", hd)
        assert mm, ('node declaration name not found', M, n)
        z = f['declStart']['offset'] + len(hd[:mm.end(1)].encode('utf-8'))
        if not any(cs <= z <= ce for cs, ce in cut): ins.append(z)
    ops = [(s_, e_, b'\n') for s_, e_ in cut] + [(z, z, b'_vendored') for z in set(ins)]
    for s_, e_, r_ in sorted(ops, key=lambda o: (o[0], o[1]), reverse=True):
        t = t[:s_] + r_ + t[e_:]
    txt = t.decode('utf-8')
    lines = txt.split('\n'); imps = []; i = 0; lead = []
    while i < len(lines):   # unit 34: a leading `/- ... -/` block (a copyright header) before the imports is kept, in the body
        if lines[i].startswith('import '): imps.append(lines[i]); i += 1
        elif not lines[i].strip(): i += 1
        elif lines[i].lstrip().startswith('/-') and not lines[i].lstrip().startswith('/-!'):
            j = i
            while '-/' not in lines[j]: j += 1
            lead += lines[i:j + 1]; i = j + 1
        elif lines[i].lstrip().startswith('--'):   # unit 50: line comments before the imports (a generator's header) are kept, in the body
            lead.append(lines[i]); i += 1
        else: break
    body = scrub_comments(nsren_text('\n'.join(lead + lines[i:])))   # unit 42: names already renamed at Lean's references
    imps = [re.sub(r'^import Plans\.', 'import Vendor.', x).split(' --')[0].rstrip() for x in imps]
    imps += [f'import Definitions.{b}' for b in sorted(used_bundles)]
    # unit 35: theorems of an EARLIER unit (config `imported_nodes`, {name: Theorems module}) are used here under their frozen
    # names (that unit's vendored copies are `_vendored`): import each sealed statement whose last name component the body spells
    IN = CFG.get('imported_nodes', {})
    imps += sorted({f'import {mo}' for n, mo in IN.items() if re.search(r"(?<![\w'])" + re.escape(n.rsplit('.', 1)[-1]) + r"(?![\w'])", body)})
    imps += [f'import {m}' for m in (vd or {}).get('imports', [])]
    hdr = (f'-- VENDORED from {c["plan"]}@{c["plan_commit"]} {c["section"]}: the module laid out at Gate A as {M}, minus the\n'
           f'-- declarations frozen in {sorted(bundles.get(M, {}).keys())}, namespaces {NSREN} applied, node theorems renamed `_vendored`.\n'
           + (f'-- Laid-out lines {", ".join(f"{a}-{z}" for a, z in vd["spans"])} dropped and imported instead from {vd["imports"]}: {vd["why"]}\n' if vd else '') +
           f'-- Generator: scripts/pipeline/vendor.py {UNIT}. Do not edit; regenerate.\n')
    out = hdr + '\n'.join(dict.fromkeys(imps)) + '\n\n' + body.rstrip() + '\n'
    p = os.path.join(REPO, 'Vendor', *sub, short + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w', encoding='utf-8').write(out); written.append((M, vmod, len(cut)))
    for w, segs in sorted(mv.items()):
        blocks = []
        for s, e, ds in sorted(segs):
            ns, nc, ctx = scoped_context(orig[:ds].decode('utf-8'))
            body = orig[s:e].decode('utf-8').rstrip()
            inner = ('noncomputable section\n' if nc else 'section\n') + ''.join(x + '\n' for x in ctx) + '\n' + body + '\n\nend\n'
            blocks.append((f'namespace {ns}\n\n' + inner + f'\nend {ns}\n') if ns else inner)
        wb = sorted(b for b in bundles.get(M, {}) if 1 < BWAVE.get(b, 1) <= w)
        wbody = scrub_comments(vendor_names(nsren_text('\n'.join(blocks))))
        whdr = (f'-- VENDORED from {c["plan"]}@{c["plan_commit"]} {c["section"]}: the declarations of module {M} that depend on the\n'
                f'-- wave-{w} bundles {wb} (moved out of {vmod}, which may not import them: rule J2), each with its scoped context;\n'
                f'-- namespaces {NSREN} applied, node theorems renamed `_vendored`. Generator: scripts/pipeline/vendor.py {UNIT}. Do not edit; regenerate.\n')
        wout = whdr + f'import {vmod}\n' + ''.join(f'import Definitions.{b}\n' for b in wb) + '\n' + wbody.rstrip() + '\n'
        wp = os.path.join(REPO, 'Vendor', *sub, f'{short}_wave{w}.lean'); open(wp, 'w', encoding='utf-8').write(wout)
        written.append((M + f'@wave{w}', f'{vmod}_wave{w}', len(segs)))

vm = {M: v for M, v, _ in written}
sols = []
for n in CFG['nodes']:
    if n.get('wave', 1) != WAVE or n.get('open'): continue
    rh = n['rh']; nid = n.get('id', rh.replace('.', '_')); V = rh + '_vendored'
    assert nsren_text(n['src']) == rh, ('renamed source name differs from the statement name', n)
    c = next(x for x in MODS if x['module'] == n['module'])
    vmn = MOVED_TO.get((n['module'], n['src']), vm[n['module']])
    s = (f'-- GENERATED from {c["plan"]}@{c["plan_commit"]} :: {rh}\n'
         f'-- (vendored: the proof is the theorem {V}, compiled once in module {vmn}).\n'
         f'-- Generator: scripts/pipeline/vendor.py {UNIT}' + (f' --wave {WAVE}' if WAVE != 1 else '') + '. Do not edit; regenerate.\n'
         f'import {vmn}\n\nnamespace P2MW.S_{nid}\n\n'
         f'theorem solution : type_of% @{V} := @{V}\n\nend P2MW.S_{nid}\n')
    open(os.path.join(REPO, 'Solutions', f'S_{nid}.lean'), 'w', encoding='utf-8').write(s)
    th = os.path.join(REPO, 'Theorems', f'Thm_{nid}.lean'); tt = open(th, encoding='utf-8').read()
    if 'p2m_exact_reverting' not in tt:
        assert tt.count(':= by sorry') == 1, th
        tt = tt.replace(':= by sorry', f':= by p2m_exact_reverting @P2MW.S_{nid}.solution')
        tt = tt.replace('import Architect\n', f'import Architect\nimport P2M.Util\nimport Solutions.S_{nid}\n', 1)
        open(th, 'w', encoding='utf-8').write(tt)
    sols.append(nid)
for M, v, k in written: print(f'{v}: {k} ' + ('declaration(s) moved here' if '@wave' in M else 'frozen declaration(s) removed'))
print(f'{len(sols)} solutions written')
