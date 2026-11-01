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
import json, os, re, sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
UNIT, STAGE = sys.argv[1], sys.argv[2]
CFG = json.load(open(os.path.join(REPO, 'scripts/pipeline/units', UNIT + '.json'), encoding='utf-8'))
assert CFG['source_kind'] == 'plan'
NSREN = CFG.get('namespace_renames', {})
MODS = CFG['modules']

def jsonl(p): return [json.loads(l) for l in open(p, encoding='utf-8') if l.strip()]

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

def nsren_text(t):
    for o, n in NSREN.items():
        t = re.sub(r'(?<![\w.])' + re.escape(o) + r'(?=[.\s]|$)', n, t)
    return t

shorts = sorted({n['rh'].rsplit('.', 1)[1] for n in CFG['nodes']}, key=len, reverse=True)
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

def vendor_names(t): return TOK.sub(lambda m: m.group(1) + '_vendored', t)

written = []
for c in MODS:
    M = c['module']; X, short = M.split('.')[1], M.split('.')[-1]
    vmod = f'Vendor.{X}.{short}'
    t = laid_out(c)
    ref = os.path.join(STAGE, 'src', M.replace('.', '/') + '.lean')
    assert open(ref, 'rb').read() == t, ('laid-out text differs from Gate A', M)
    facts = [f for f in jsonl(os.path.join(STAGE, 'run', M, 'sketch_info.jsonl')) if f['kind'] == 'decl']
    rows = {r['userName']: r for r in jsonl(os.path.join(STAGE, 'run', M, 'decl_graph.jsonl'))}
    cut = set(); used_bundles = set()
    for b, names in bundles.get(M, {}).items():
        for n in names:
            r = rows.get(n)
            if r is None or r['startLine'] <= 0: continue
            g = [f for f in facts if f['declStart']['line'] <= r['startLine'] <= f['declEnd']['line']]
            if len(g) != 1: continue
            f = g[0]; s = (f['docstring'] or {}).get('start', f['declStart'])['offset']
            cut.add((s, f['declEnd']['offset'])); used_bundles.add(b)
    # bundles of modules this one imports (their removed names are referenced here too)
    for d in re.findall(rb'^import (Plans\.[\w.]+)', t, flags=re.M):
        used_bundles.update(bundles.get(d.decode(), {}).keys())
    for s, e in sorted(cut, reverse=True):
        t = t[:s] + b'\n' + t[e:]
    txt = t.decode('utf-8')
    lines = txt.split('\n'); imps = []; i = 0
    while i < len(lines) and (lines[i].startswith('import ') or not lines[i].strip()):
        if lines[i].startswith('import '): imps.append(lines[i])
        i += 1
    body = scrub_comments(vendor_names(nsren_text('\n'.join(lines[i:]))))
    imps = [re.sub(r'^import Plans\.', 'import Vendor.', x).split(' --')[0].rstrip() for x in imps]
    imps += [f'import Definitions.{b}' for b in sorted(used_bundles)]
    hdr = (f'-- VENDORED from {c["plan"]}@{c["plan_commit"]} {c["section"]}: the module laid out at Gate A as {M}, minus the\n'
           f'-- declarations frozen in {sorted(bundles.get(M, {}).keys())}, namespaces {NSREN} applied, node theorems renamed `_vendored`.\n'
           f'-- Generator: scripts/pipeline/vendor.py {UNIT}. Do not edit; regenerate.\n')
    out = hdr + '\n'.join(dict.fromkeys(imps)) + '\n\n' + body.rstrip() + '\n'
    p = os.path.join(REPO, 'Vendor', X, short + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w', encoding='utf-8').write(out); written.append((M, vmod, len(cut)))

vm = {M: v for M, v, _ in written}
sols = []
for n in CFG['nodes']:
    if n.get('wave', 1) != 1 or n.get('open'): continue
    rh = n['rh']; nid = rh.replace('.', '_'); V = rh + '_vendored'
    assert nsren_text(n['src']) == rh, ('renamed source name differs from the statement name', n)
    c = next(x for x in MODS if x['module'] == n['module'])
    s = (f'-- GENERATED from {c["plan"]}@{c["plan_commit"]} :: {rh}\n'
         f'-- (vendored: the proof is the theorem {V}, compiled once in module {vm[n["module"]]}).\n'
         f'-- Generator: scripts/pipeline/vendor.py {UNIT}. Do not edit; regenerate.\n'
         f'import {vm[n["module"]]}\n\nnamespace P2MW.S_{nid}\n\n'
         f'theorem solution : type_of% @{V} := @{V}\n\nend P2MW.S_{nid}\n')
    open(os.path.join(REPO, 'Solutions', f'S_{nid}.lean'), 'w', encoding='utf-8').write(s)
    th = os.path.join(REPO, 'Theorems', f'Thm_{nid}.lean'); tt = open(th, encoding='utf-8').read()
    if 'p2m_exact_reverting' not in tt:
        assert tt.count(':= by sorry') == 1, th
        tt = tt.replace(':= by sorry', f':= by p2m_exact_reverting @P2MW.S_{nid}.solution')
        tt = tt.replace('import Architect\n', f'import Architect\nimport P2M.Util\nimport Solutions.S_{nid}\n', 1)
        open(th, 'w', encoding='utf-8').write(tt)
    sols.append(nid)
for M, v, k in written: print(f'{v}: {k} frozen declaration(s) removed')
print(f'{len(sols)} solutions written')
