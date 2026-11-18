#!/usr/bin/python3
"""scripts/intake_graph.py — put the compiled intake work on the Lean map beside the frozen statements.

Tom 2026-11-12: "doesn't lean have a graph and dag blueprint", "is there an easier way", "Add them": the generated map
(dag/graph.jsonl, dag/viewer/index.html) reads only what `lake build` compiles, so no intake work was on it. This script
compiles the intake files listed in scripts/intake_modules.tsv as modules and reads them, with no lakefile target and no
edit to intake.
  build  compile each listed file whose module is missing from .lake/intake_build/ (gitignored) or older than its source,
         one at a time: `lake env lean --root=<folder> -o <module>.olean -i <module>.ilean <file>` with .lake/intake_build/
         (and .lake/intake_ym/ for the rows marked `ym`, .lake/intake_thesis/ for the rows marked `thesis`) on the search path,
         as each folder's build.sh does.
         A file whose imports name other intake files the old way (`Plans.<date>.<name>`), name statements that were never
         frozen (`Theorems.Thm_RH_<namespace>_...` with no such file: the intake file declaring that namespace), or that
         needs an import its folder supplied by concatenation (column `imports`), or whose other lines another listed file
         declares (column `spans`: the line ranges kept), is compiled from a copy in .lake/intake_layout/ (gitignored)
         with only those changes; its proofs are untouched. A copy that changes makes its module stale.
  graph  run scripts/intake_graph_body.lean on each compiled module, one Lean process per module (so declarations of two
         intake folders never meet in one environment), and write dag/intake_graph.jsonl: one line per theorem with its
         dependencies on frozen statements and on other intake theorems, door/equivalence, hypotheses, axioms and source.
scripts/viewer.py then draws the intake theorems on the same map, marked as intake.
Usage (repository root): /usr/bin/python3 scripts/intake_graph.py [build] [graph [M1 M2 …]]    (no argument: both; graph with
module names reads only those and replaces their rows in dag/intake_graph.jsonl)
"""
import json, os, re, shlex, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(REPO, '.lake', 'intake_build')
YM = os.path.join(REPO, '.lake', 'intake_ym')
THESIS = os.path.join(REPO, '.lake', 'intake_thesis')
WORK = os.path.join(REPO, '.lake', 'intake_graph')
LAYOUT = os.path.join(REPO, '.lake', 'intake_layout')
TSV = os.path.join(REPO, 'scripts', 'intake_modules.tsv')
BODY = os.path.join(REPO, 'scripts', 'intake_graph_body.lean')
COLS = ('module', 'source', 'search', 'root', 'aliases', 'imports', 'spans')


def rows():
    rs = []
    for line in open(TSV, encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        c = line.rstrip('\n').split('\t') + [''] * len(COLS)
        if c[0] == 'module':
            continue
        rs.append(dict(zip(COLS, c)))
    return rs


def dirs_of(r):
    return [OUT] + ([YM] if r['search'] == 'ym' else []) + ([THESIS] if r['search'] == 'thesis' else [])


def lean(dirs, args, extra_env=None):
    cmd = 'LEAN_PATH="$LEAN_PATH:' + ':'.join(dirs) + '" lean ' + ' '.join(shlex.quote(a) for a in args)
    env = dict(os.environ, **(extra_env or {}))
    return subprocess.run(['lake', 'env', 'sh', '-c', cmd], cwd=REPO, env=env, capture_output=True, text=True)


def olean(m):
    return os.path.join(OUT, *m.split('.')) + '.olean'


def fname(m):
    return m.replace('.', '_')


def layout_of(r, rs):
    """The copy to compile, or None when the file compiles as it is. Only import lines change."""
    alias = {}
    declares = {}
    for x in rs:
        alias[x['module'].split('.')[-1]] = x['module']
        for a in filter(None, x['aliases'].split(',')):
            alias[a] = x['module']
        for ns in re.findall(r'^namespace (\S+)', open(os.path.join(REPO, x['source']), encoding='utf-8').read(), re.M):
            declares.setdefault(ns.replace('.', '_'), x['module'])
    lines = open(os.path.join(REPO, r['source']), encoding='utf-8').read().split('\n')
    changed = False
    if r['spans']:   # keep only these line ranges (1-based, inclusive): a file whose other lines another listed file declares
        kept = []
        for sp in r['spans'].split(','):
            a, z = map(int, sp.split('-'))
            kept += lines[a - 1:z]
        lines, changed = kept, True
    imps, rest = [], []
    for l in lines:
        m = re.match(r'^import (\S+)\s*$', l)
        if not m:
            rest.append(l)
            continue
        name = m.group(1)
        if name.startswith('Plans.'):
            t = alias.get(name.split('.')[-1])
            if t is None:
                raise SystemExit(f'{r["module"]}: no listed module for {name}')
            imps.append(f'import {t}'); changed = True
        elif name.split('.')[0] in ('Theorems', 'Definitions', 'Vendor') and \
                not os.path.exists(os.path.join(REPO, *name.split('.')) + '.lean'):
            stem = name.split('.', 1)[1].split('_', 1)[1] if '_' in name else name
            best = max((ns for ns in declares if stem.startswith(ns + '_')), key=len, default=None)
            if best is None or declares[best] == r['module']:
                raise SystemExit(f'{r["module"]}: {name} is not a file and no listed module declares its namespace')
            imps.append(f'import {declares[best]}'); changed = True
        else:
            imps.append(l)
    for e in filter(None, r['imports'].split(',')):
        imps.append(f'import {e}'); changed = True
    if not changed:
        return None
    seen, uniq = set(), []
    for l in imps:
        if l not in seen:
            seen.add(l); uniq.append(l)
    what = f'lines {r["spans"]} kept, ' if r['spans'] else ''
    return '\n'.join(uniq) + f'\n-- LAID OUT by scripts/intake_graph.py from {r["source"]}: {what}import lines rewritten, nothing else.\n' + \
        '\n'.join(rest)


def build():
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(WORK, exist_ok=True)
    chunks = [f for f in os.listdir(OUT) if f.startswith('QiChunk_') and f.endswith('.olean')]
    rs = rows()
    failed = []
    for r in rs:
        m, src = r['module'], os.path.join(REPO, r['source'])
        o = olean(m)
        lay = layout_of(r, rs)
        lfile = os.path.join(LAYOUT, *m.split('.')) + '.lean'
        if lay is None:
            if os.path.exists(lfile):   # the row no longer needs a copy: drop it and rebuild from the source
                os.remove(lfile)
                if os.path.exists(o):
                    os.remove(o)
            stamp = os.path.getmtime(src)
        else:
            if not os.path.exists(lfile) or open(lfile, encoding='utf-8').read() != lay:
                os.makedirs(os.path.dirname(lfile), exist_ok=True)
                open(lfile, 'w', encoding='utf-8').write(lay)
            stamp = max(os.path.getmtime(src), os.path.getmtime(lfile))
        if os.path.exists(o) and os.path.getmtime(o) >= stamp:
            print(f'up to date  {m}', flush=True)
            continue
        if m == 'Cover' and len(chunks) < 124:
            print(f'skipped     {m}: {len(chunks)} of 124 QiChunk modules built (run qi_level_four/build_chunks.sh)', flush=True)
            failed.append(m)
            continue
        if r['search'] == 'ym' and not os.path.isdir(YM):
            print(f'skipped     {m}: .lake/intake_ym missing (run ym_positivity/build_ym_cluster.sh)', flush=True)
            failed.append(m)
            continue
        if r['search'] == 'thesis' and not os.path.isdir(THESIS):
            print(f'skipped     {m}: .lake/intake_thesis missing (run plans_2026-11-12/thesis_unit11_layout/build.sh)', flush=True)
            failed.append(m)
            continue
        if lay is None:
            root, file = (r['root'] or os.path.dirname(r['source'])), r['source']
        else:
            root, file = LAYOUT, lfile
        os.makedirs(os.path.dirname(o), exist_ok=True)
        t0 = time.time()
        p = lean(dirs_of(r), [f'--root={root}', '-o', o, '-i', o[:-len('.olean')] + '.ilean', file])
        log = os.path.join(WORK, f'build_{fname(m)}.log')
        open(log, 'w', encoding='utf-8').write(p.stdout + p.stderr)
        if p.returncode != 0:
            for x in (o, o[:-len('.olean')] + '.ilean'):
                if os.path.exists(x):
                    os.remove(x)
            failed.append(m)
            first = next((l for l in (p.stdout + p.stderr).splitlines() if 'error' in l), '').strip()
            print(f'FAILED      {m} ({time.time() - t0:.0f} s): {first[:220]} (log .lake/intake_graph/build_{fname(m)}.log)',
                  flush=True)
        else:
            print(f'built       {m}{" (laid out)" if lay else ""} ({time.time() - t0:.0f} s)', flush=True)
    print(f'build: {len(rs) - len(failed)} of {len(rs)} modules compiled; failed or skipped: {failed or "none"}')
    return failed


def graph(only=()):
    """Read every compiled module into dag/intake_graph.jsonl; with `only` (module names), read just those and replace
    their rows (matched by source file) in the existing file, leaving every other row as it is."""
    os.makedirs(WORK, exist_ok=True)
    body = open(BODY, encoding='utf-8').read()
    rs = [r for r in rows() if os.path.exists(olean(r['module']))]
    missing = [r['module'] for r in rows() if not os.path.exists(olean(r['module']))]
    chunks = sorted(f[:-len('.olean')] for f in os.listdir(OUT) if f.startswith('QiChunk_') and f.endswith('.olean'))
    nodes = ','.join(r['module'] for r in rs)
    allm = ','.join([r['module'] for r in rs] + chunks)
    if only:
        unknown = [m for m in only if m not in {r['module'] for r in rs}]
        if unknown:
            sys.exit(f'not listed or not compiled: {unknown}')
        rs = [r for r in rs if r['module'] in only]
    out, failed = [], []
    for r in rs:
        m = r['module']
        g = os.path.join(WORK, f'G_{fname(m)}.lean')
        j = os.path.join(WORK, f'{fname(m)}.jsonl')
        open(g, 'w', encoding='utf-8').write(f'import {m}\n' + body)
        if os.path.exists(j):
            os.remove(j)
        t0 = time.time()
        p = lean(dirs_of(r), [g], {'INTAKE_MODULE': m, 'INTAKE_NODES': nodes, 'INTAKE_ALL': allm, 'INTAKE_OUT': j})
        if p.returncode != 0 or not os.path.exists(j):
            failed.append(m)
            first = next((l for l in (p.stdout + p.stderr).splitlines() if 'error' in l), '').strip()
            print(f'FAILED      {m}: {first[:200]}', flush=True)
            continue
        got = [json.loads(l) for l in open(j, encoding='utf-8') if l.strip()]
        for x in got:
            x['source'] = r['source']
        out += got
        print(f'read        {m}: {len(got)} theorems ({time.time() - t0:.0f} s)', flush=True)
    if only:   # keep the other modules' rows as they are; a failed module keeps its old rows
        read = {r['source'] for r in rs if r['module'] not in failed}
        path = os.path.join(REPO, 'dag', 'intake_graph.jsonl')
        old = [json.loads(l) for l in open(path, encoding='utf-8') if l.strip()] if os.path.exists(path) else []
        kept = []
        for x in old:
            if x['source'] in read:
                continue
            if x.get('also_in'):
                x['also_in'] = [s for s in x['also_in'] if s not in read]
                if not x['also_in']:
                    del x['also_in']
            kept.append(x)
        out = kept + out
    # a name declared in two intake files (each compiled on its own) is listed once, with the other files in `also_in`
    by_name = {}
    for x in out:
        if x['name'] in by_name:
            by_name[x['name']].setdefault('also_in', []).append(x['source'])
        else:
            by_name[x['name']] = x
    out = sorted(by_name.values(), key=lambda x: x['name'])
    with open(os.path.join(REPO, 'dag', 'intake_graph.jsonl'), 'w', encoding='utf-8') as f:
        for x in out:
            f.write(json.dumps(x, ensure_ascii=False, separators=(',', ':')) + '\n')
    doors = sum(1 for x in out if x['door'] or x['equiv'])
    print(f'graph: {len(out)} intake theorems from {len(rs) - len(failed)} modules ({doors} doors or equivalences); '
          f'not compiled: {missing or "none"}; failed: {failed or "none"}; wrote dag/intake_graph.jsonl')


if __name__ == '__main__':
    steps = sys.argv[1:] or ['build', 'graph']
    if 'build' in steps:
        build()
    if 'graph' in steps:   # `graph M1 M2 …`: read only those modules and merge their rows into the existing file
        graph(tuple(a for a in steps if a not in ('build', 'graph')))
