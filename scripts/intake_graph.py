#!/usr/bin/python3
"""scripts/intake_graph.py — put the compiled intake work on the Lean map beside the frozen statements.

Tom 2026-11-12: "doesn't lean have a graph and dag blueprint", "is there an easier way": the generated map (dag/graph.jsonl,
dag/viewer/index.html) reads only what `lake build` compiles, so no intake work was on it. This script reads the intake
files that compile as modules on their own (scripts/intake_modules.tsv), with no lakefile target and no edit to intake.
  build  compile each listed file whose module is missing from .lake/intake_build/ (gitignored) or older than its source,
         one at a time: `lake env lean --root=<its folder> -o <module>.olean -i <module>.ilean <file>` with
         .lake/intake_build/ (and .lake/intake_ym/ for the rows marked `ym`) on the search path, as each folder's build.sh does.
  graph  run scripts/intake_graph_body.lean on each compiled module, one Lean process per module (so declarations of two
         intake folders never meet in one environment), and write dag/intake_graph.jsonl: one line per theorem with its
         dependencies on frozen statements and on other intake theorems, door/equivalence, hypotheses, axioms and source.
scripts/viewer.py then draws the intake theorems on the same map, marked as intake.
Usage (repository root): /usr/bin/python3 scripts/intake_graph.py [build] [graph]    (no argument: both)
"""
import json, os, shlex, subprocess, sys, time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(REPO, '.lake', 'intake_build')
YM = os.path.join(REPO, '.lake', 'intake_ym')
WORK = os.path.join(REPO, '.lake', 'intake_graph')
TSV = os.path.join(REPO, 'scripts', 'intake_modules.tsv')
BODY = os.path.join(REPO, 'scripts', 'intake_graph_body.lean')


def rows():
    rs = []
    for line in open(TSV, encoding='utf-8'):
        if line.startswith('#') or not line.strip():
            continue
        c = line.rstrip('\n').split('\t') + ['', '']
        if c[0] == 'module':
            continue
        rs.append({'module': c[0], 'source': c[1], 'search': c[2]})
    return rs


def dirs_of(r):
    return [OUT] + ([YM] if r['search'] == 'ym' else [])


def lean(dirs, args, extra_env=None):
    cmd = 'LEAN_PATH="$LEAN_PATH:' + ':'.join(dirs) + '" lean ' + ' '.join(shlex.quote(a) for a in args)
    env = dict(os.environ, **(extra_env or {}))
    return subprocess.run(['lake', 'env', 'sh', '-c', cmd], cwd=REPO, env=env, capture_output=True, text=True)


def olean(m):
    return os.path.join(OUT, m + '.olean')


def build():
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(WORK, exist_ok=True)
    chunks = [f for f in os.listdir(OUT) if f.startswith('QiChunk_') and f.endswith('.olean')]
    failed = []
    for r in rows():
        m, src = r['module'], os.path.join(REPO, r['source'])
        o = olean(m)
        if os.path.exists(o) and os.path.getmtime(o) >= os.path.getmtime(src):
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
        t0 = time.time()
        p = lean(dirs_of(r), [f'--root={os.path.dirname(r["source"])}', '-o', o, '-i', os.path.join(OUT, m + '.ilean'),
                              r['source']])
        log = os.path.join(WORK, f'build_{m}.log')
        open(log, 'w', encoding='utf-8').write(p.stdout + p.stderr)
        if p.returncode != 0:
            for x in (o, os.path.join(OUT, m + '.ilean')):
                if os.path.exists(x):
                    os.remove(x)
            failed.append(m)
            first = next((l for l in (p.stdout + p.stderr).splitlines() if 'error' in l), '').strip()
            print(f'FAILED      {m} ({time.time() - t0:.0f} s): {first[:200]} (log .lake/intake_graph/build_{m}.log)', flush=True)
        else:
            print(f'built       {m} ({time.time() - t0:.0f} s)', flush=True)
    print(f'build: {len(rows()) - len(failed)} of {len(rows())} modules compiled; failed or skipped: {failed or "none"}')
    return failed


def graph():
    os.makedirs(WORK, exist_ok=True)
    body = open(BODY, encoding='utf-8').read()
    rs = [r for r in rows() if os.path.exists(olean(r['module']))]
    missing = [r['module'] for r in rows() if not os.path.exists(olean(r['module']))]
    chunks = sorted(f[:-len('.olean')] for f in os.listdir(OUT) if f.startswith('QiChunk_') and f.endswith('.olean'))
    nodes = ','.join(r['module'] for r in rs)
    allm = ','.join([r['module'] for r in rs] + chunks)
    out, failed = [], []
    for r in rs:
        m = r['module']
        g = os.path.join(WORK, f'G_{m}.lean')
        j = os.path.join(WORK, f'{m}.jsonl')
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
    out.sort(key=lambda x: x['name'])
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
    if 'graph' in steps:
        graph()
