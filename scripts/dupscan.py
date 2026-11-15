#!/usr/bin/env python3
"""scripts/dupscan.py — the duplicate scan of the intake backlog against the DAG and Mathlib (Tom 2026-11-06: "can you scan
duplication"). Run from the repo root after `lake build`:
  /usr/bin/python3 scripts/dupscan.py sealed     fingerprint every theorem of Theorems/, Definitions/, Vendor/, Solutions/ and
                                                 the loaded Mathlib (work_scan/sealed.tsv)
  /usr/bin/python3 scripts/dupscan.py intake     compile every UNFILED file of dag/backlog.tsv at the pin (dependency order,
                                                 work_scan/build) and fingerprint its theorems (work_scan/fp/<module>.tsv)
  /usr/bin/python3 scripts/dupscan.py report     dag/dupscan.tsv (one row per intake theorem) and dag/DUPSCAN.md (per file)
Fingerprints come from scripts/dupscan.lean (the elaborated statement, binder names and levels dropped, project names reduced
to their last component). Equal fingerprints are the same statement up to renaming; that is a fact about the Lean terms.
Statements that are the same mathematics in another form are not caught here."""
import json, os, re, subprocess, sys, collections, concurrent.futures as cf
ROOT = os.getcwd(); W = os.path.join(ROOT, 'work_scan')
def lake_env(var):
    return subprocess.run(['lake', 'env', 'printenv', var], capture_output=True, text=True).stdout.strip()
def tmpl(imports, prefixes, out):
    t = open('scripts/dupscan.lean', encoding='utf-8').read()
    return t.replace('import MODULE', '\n'.join('import ' + i for i in imports)).replace('PREFIXES', json.dumps(prefixes)).replace('OUTFILE', out)
def modname(path):
    rel = path.split('intake/raw/', 1)[1][:-5]
    m = re.match(r'plans_2026-11-01/ruelle/(\w+)$', rel)
    if m: return 'Plans.Nov01.Ruelle.' + m.group(1)
    m = re.match(r'plans_2026-11-01/bridge_port/(\w+)$', rel)
    if m: return 'bridge_port.' + m.group(1)
    return 'Scan.' + '.'.join(re.sub(r'\W', '_', p) if not p[0].isdigit() else 'd' + re.sub(r'\W', '_', p) for p in rel.split('/'))
cmd = sys.argv[1]
if cmd == 'sealed':
    os.makedirs(W, exist_ok=True)
    open(f'{W}/sealed.lean', 'w').write(tmpl(['Solutions', 'Theorems', 'Definitions', 'Vendor'],
        ['Theorems.', 'Definitions.', 'Vendor.', 'Mathlib.', 'Solutions.'], 'work_scan/sealed.tsv'))
    r = subprocess.run(['lake', 'env', 'lean', f'{W}/sealed.lean'], capture_output=True, text=True); print(r.stdout[-400:], r.stderr[-400:])
elif cmd == 'intake':
    rows = [l.split('\t') for l in open('dag/backlog.tsv', encoding='utf-8') if l.startswith('UNFILED')]
    files = [r[3].strip() for r in rows]
    nofile = [f for f in files if not os.path.isfile(f)]; files = [f for f in files if os.path.isfile(f)]   # a backlog row may name a folder of generated chunks or a path since moved
    mods = {f: modname(f) for f in files}; byname = {v: k for k, v in mods.items()}
    deps = {}; skip = {}
    for f in files:
        imps = re.findall(r'^import (\S+)', open(f, encoding='utf-8').read(), re.M)
        loc = [i for i in imps if not re.match(r'(Mathlib|Definitions|Theorems|Vendor|P2M|Architect|Lean|Batteries|Init|Solutions|Certificates)\b', i)]
        miss = [i for i in loc if i not in byname]
        if miss: skip[f] = 'imports outside the repo build: ' + ', '.join(miss[:3])
        deps[f] = [byname[i] for i in loc if i in byname]
    for d in ('src', 'build', 'fp', 'log'): os.makedirs(f'{W}/{d}', exist_ok=True)
    for f in files:
        p = f'{W}/src/' + mods[f].replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'w', encoding='utf-8').write(open(f, encoding='utf-8').read())
    LEAN = subprocess.run(['lake', 'env', 'which', 'lean'], capture_output=True, text=True).stdout.strip(); BASE = lake_env('LEAN_PATH')
    env = dict(os.environ, LEAN_PATH=f'{W}/build:{BASE}')
    status = {}
    def compile_one(f):
        m = mods[f]; p = m.replace('.', '/'); os.makedirs(os.path.dirname(f'{W}/build/{p}'), exist_ok=True)
        r = subprocess.run([LEAN, '-DautoImplicit=false', '-R', f'{W}/src', '-o', f'{W}/build/{p}.olean', '-i', f'{W}/build/{p}.ilean', f'{W}/src/{p}.lean'],
                           capture_output=True, text=True, env=env)
        open(f'{W}/log/{m}.txt', 'w').write(r.stdout + r.stderr)
        if r.returncode != 0: return f, 'compile error'
        sf = f'{W}/fp/{m}.lean'; open(sf, 'w').write(tmpl([m], [m], f'work_scan/fp/{m}.tsv'))
        r2 = subprocess.run([LEAN, sf], capture_output=True, text=True, env=env)
        return f, 'ok' if r2.returncode == 0 else 'scan error: ' + (r2.stdout + r2.stderr)[-200:]
    todo = [f for f in files if f not in skip]; done = set()
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS', '6'))) as ex:
        while todo:
            ready = [f for f in todo if all(d in done or d in skip for d in deps[f])]
            if not ready: break
            for f, st in ex.map(compile_one, ready):
                status[f] = st; done.add(f); print(st[:60], f, flush=True)
            todo = [f for f in todo if f not in ready]
    for f in todo: status[f] = 'not compiled: depends on a failed file'
    for f, why in skip.items(): status[f] = 'not compiled: ' + why
    out = {f: [mods[f], status.get(f, '?')] for f in files}
    out.update({f: ['-', 'not compiled: not a file (a folder or a missing path)'] for f in nofile})
    json.dump(out, open(f'{W}/status.json', 'w'), indent=1)
elif cmd == 'report':
    S = collections.defaultdict(list)
    for l in open(f'{W}/sealed.tsv', encoding='utf-8'):
        if l.strip(): h, n, name, mod = l.rstrip('\n').split('\t'); S[h].append((name, mod))
    st = json.load(open(f'{W}/status.json'))
    I = collections.defaultdict(list); rows = []
    for f, (m, s) in st.items():
        p = f'{W}/fp/{m}.tsv'
        if s != 'ok' or not os.path.exists(p): continue
        for l in open(p, encoding='utf-8'):
            if l.strip(): h, n, name, mod = l.rstrip('\n').split('\t'); I[h].append((name, f)); rows.append((f, name, h))
    def last(n): return n.split('.')[-1].replace('_vendored', '')
    out = ['file\ttheorem\tverdict\tmatches']; per = collections.defaultdict(collections.Counter)
    AUX = re.compile(r'\.(eq_\d+|eq_def|proof_\d+|_simp_\d+)$')   # equation lemmas Lean generates: not the author's theorems
    rows = [r for r in rows if not AUX.search(r[1])]
    for f, name, h in rows:
        ms = S.get(h, [])
        dag = [x for x in ms if not x[1].startswith('Mathlib.')]; ml = [x for x in ms if x[1].startswith('Mathlib.')]
        other = [x for x in I[h] if x[1] != f]
        v = ('IN_DAG' if dag else 'IN_MATHLIB' if ml else 'COPY_IN_OTHER_INTAKE' if other else 'NEW')
        per[f][v] += 1
        out.append(f'{f}\t{name}\t{v}\t' + '; '.join(f'{a} [{b}]' for a, b in (dag + ml)[:3] + [(a, b) for a, b in other[:2]]))
    open('dag/dupscan.tsv', 'w', encoding='utf-8').write('\n'.join(out) + '\n')
    tot = collections.Counter(); [tot.update(c) for c in per.values()]
    L = ['# DUPSCAN — the intake backlog against the DAG and Mathlib, by Lean statement', '',
         'Generated by `scripts/dupscan.py` (do not edit). A theorem is IN_DAG when a theorem of Theorems/Definitions/Vendor/Solutions has '
         'the same elaborated statement up to renaming; IN_MATHLIB likewise against the loaded Mathlib; COPY_IN_OTHER_INTAKE when only '
         'another backlog file has it; NEW otherwise (no statement-identical copy; the same mathematics in another form is not detected).', '',
         f'Totals over compiled files: ' + ', '.join(f'{k} {v}' for k, v in tot.most_common()), '',
         '| file | theorems | IN_DAG | IN_MATHLIB | COPY_IN_OTHER_INTAKE | NEW | status |', '|---|---:|---:|---:|---:|---:|---|']
    for f, (m, s) in sorted(st.items()):
        c = per.get(f, collections.Counter())
        L.append(f'| `{f.split("intake/raw/")[1]}` | {sum(c.values())} | {c["IN_DAG"]} | {c["IN_MATHLIB"]} | {c["COPY_IN_OTHER_INTAKE"]} | {c["NEW"]} | {s if s != "ok" else ""} |')
    open('dag/DUPSCAN.md', 'w', encoding='utf-8').write('\n'.join(L) + '\n')
    print('totals', dict(tot))
