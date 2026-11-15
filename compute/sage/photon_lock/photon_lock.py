# photon_lock.py -- exp photon_lock (registered 2026-11-15, compute/receipts/2026-11-15_photon_lock/proposal.md).
# With widen_budget's high-precision method (compute/sage/widen_budget/widen_budget.py, read end to end and imported
# unchanged: _load, gl_nodes, level, msum, cmin), at integer levels: the full Weil form A0 + 2 c c^T's three lowest
# eigenvalues relative to G and the pole moments c0, c1 of its two lowest eigenvectors, the photon-free minimum, and
#   q = lambda_PF / lambda_1(full).
# Usage (repository root):
#   sage -python compute/sage/photon_lock/photon_lock.py run <cache.json> <out.jsonl> <levels> <J,..> <dps,..> <N>
#   sage -python compute/sage/photon_lock/photon_lock.py report <out.jsonl> <widen_budget.jsonl> <results.json>
import os, sys, json, time, importlib.util
from multiprocessing import get_context

here = os.path.dirname(os.path.abspath(__file__))


def _wb():
    spec = importlib.util.spec_from_file_location('wb', os.path.join(here, '..', 'widen_budget', 'widen_budget.py'))
    wb = importlib.util.module_from_spec(spec); spec.loader.exec_module(wb)
    return wb


def _task(task):
    import mpmath as mp
    cache, x, J, dps, N = task
    wb = _wb()
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    Lv = wb.level(mp, data, nodes, x, J, mp.mpf(1))
    G, c = Lv['G'], Lv['c']
    A0 = Lv['Ar'] + wb.msum(mp, J, Lv['Pr'].values())
    A = A0 + 2 * (c * c.T)
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * A * Li.T; B = (B + B.T) / 2
    E, Q = mp.eigsy(B)
    order = sorted(range(J), key=lambda k: E[k])
    ct = Li * c
    c0 = mp.fsum(ct[i] * Q[i, order[0]] for i in range(J))
    c1 = mp.fsum(ct[i] * Q[i, order[1]] for i in range(J))
    Epf = wb.cmin(mp, A0, G, c)
    nf = lambda t: mp.nstr(t, 40)
    lam = [E[k] for k in order[:3]]
    q = Epf[0] / lam[1]
    return {'x': x, 'J': J, 'dps': dps, 'N': N, 'lam0': nf(lam[0]), 'lam1': nf(lam[1]), 'lam2': nf(lam[2]),
            'lam_pf': nf(Epf[0]), 'lam_pf2': nf(Epf[1]), 'c0': nf(c0), 'c1': nf(c1), 'q': nf(q),
            'two_level': nf(c0 ** 2 / (c0 ** 2 + c1 ** 2)), 'c_norm2': nf(mp.fsum(ct[i] ** 2 for i in range(J))),
            'wall_s': round(time.time() - t0, 1)}


def stage_run(cache, out, levels, Js, dpss, N, nproc=12):
    tasks = [(cache, x, J, d, N) for d in dpss for J in Js for x in levels]
    tasks.sort(key=lambda t: -(t[2] ** 3 * t[3]))
    t0 = time.time()
    with get_context('spawn').Pool(min(nproc, len(tasks))) as pool, open(out, 'a') as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + '\n'); f.flush()
            print('[%5.0fs] x=%2d J=%d dps=%d  q %.10f  two-level %.10f  lam0 %.3e lam1 %.3e lam_pf %.3e  (%ss)' % (
                time.time() - t0, r['x'], r['J'], r['dps'], float(r['q']), float(r['two_level']), float(r['lam0']),
                float(r['lam1']), float(r['lam_pf']), r['wall_s']), flush=True)


def stage_report(out, wbjsonl, resfile):
    import mpmath as mp
    mp.mp.dps = 60
    rows = [json.loads(l) for l in open(out)]
    get = lambda x, J, d: next((r for r in rows if r['x'] == x and r['J'] == J and r['dps'] == d), None)
    Js = sorted({r['J'] for r in rows}); ds = sorted({r['dps'] for r in rows})
    Jhi, Jlo, dhi, dlo = Js[-1], Js[0], ds[-1], ds[0]
    levels = sorted({r['x'] for r in rows})
    res = {'J': [Jlo, Jhi], 'dps': [dlo, dhi], 'levels': {}}
    h1_rows = []
    for x in levels:
        H, Lr = get(x, Jhi, dhi), get(x, Jlo, dhi)
        if not (H and Lr): continue
        qh, ql = mp.mpf(H['q']), mp.mpf(Lr['q'])
        ok = abs(qh - ql) <= mp.mpf('5e-4')
        row = {'q_Jhi': mp.nstr(qh, 15), 'q_Jlo': mp.nstr(ql, 15), 'resolved': bool(ok), 'two_level': mp.nstr(mp.mpf(H['two_level']), 15),
               'c1_over_c0': mp.nstr(abs(mp.mpf(H['c1']) / mp.mpf(H['c0'])), 15), 'lam0': mp.nstr(mp.mpf(H['lam0']), 8),
               'lam1': mp.nstr(mp.mpf(H['lam1']), 8), 'lam_pf': mp.nstr(mp.mpf(H['lam_pf']), 8),
               'lam_pf_rel_J': mp.nstr(abs(mp.mpf(H['lam_pf']) - mp.mpf(Lr['lam_pf'])) / abs(mp.mpf(H['lam_pf'])), 4),
               'q_minus_16_25': mp.nstr(qh - mp.mpf(16) / 25, 6)}
        res['levels'][str(x)] = row
        if ok and x >= 4: h1_rows.append((x, qh, mp.mpf(H['two_level'])))
        print('x=%2d  q %s (J=%d %s)  resolved %s  q-16/25 %s  two-level %s  |c1/c0| %s' % (
            x, row['q_Jhi'], Jlo, row['q_Jlo'], ok, row['q_minus_16_25'], row['two_level'], row['c1_over_c0']))
    res['resolved_levels_ge4'] = [x for x, _, _ in h1_rows]
    res['H1'] = bool(h1_rows and all(abs(q - mp.mpf('0.640')) <= mp.mpf('0.002') for _, q, _ in h1_rows))
    ex = [(x, q) for x, q, _ in h1_rows if x >= 5]
    res['H2'] = 'EXACT-CANDIDATE' if (ex and all(abs(q - mp.mpf(16) / 25) <= mp.mpf('1e-4') for _, q in ex)) else 'NOT-EXACT'
    res['H3'] = bool(h1_rows and all(abs(q - t) <= mp.mpf('0.01') * q for _, q, t in h1_rows))
    # controls
    wbrows = [json.loads(l) for l in open(wbjsonl)]
    c2 = []
    for x in (3, 4, 5):
        H = get(x, Jhi, dhi)
        W = next((r for r in wbrows if r['n'] == x - 1 and r['J'] == Jhi and r['dps'] == dhi), None)
        if H and W:
            c2.append({'level': x, 'here': H['lam_pf'][:32], 'widen_budget': W['lam_m'],
                       'rel_diff': mp.nstr(abs(mp.mpf(H['lam_pf']) - mp.mpf(W['lam_m'])) / abs(mp.mpf(W['lam_m'])), 4)})
    res['C2'] = {'rows': c2, 'pass': bool(len(c2) == 3 and all(mp.mpf(r['rel_diff']) < mp.mpf('1e-25') for r in c2))}
    c3 = []
    for x in levels:
        a, b = get(x, Jlo, dhi), get(x, Jlo, dlo)
        if a and b and dlo != dhi: c3.append(abs(mp.mpf(a['q']) - mp.mpf(b['q'])))
    res['C3'] = {'max_abs_q_diff': mp.nstr(max(c3), 4) if c3 else None, 'pass': bool(c3 and max(c3) < mp.mpf('1e-20'))}
    q4, q5 = get(4, Jhi, dhi), get(5, Jhi, dhi)
    res['C4'] = {'q4': q4 and q4['q'][:12], 'q5': q5 and q5['q'][:12],
                 'pass': bool(q4 and q5 and abs(mp.mpf(q4['q']) - mp.mpf('0.63976')) <= mp.mpf('5e-4')
                              and abs(mp.mpf(q5['q']) - mp.mpf('0.63978')) <= mp.mpf('5e-4'))}
    res['controls_pass_C2_C3_C4'] = bool(res['C2']['pass'] and res['C3']['pass'] and res['C4']['pass'])
    enough = len(h1_rows) >= 4 and sum(1 for x, _, _ in h1_rows if x >= 6) >= 2
    viol = bool(h1_rows and not res['H1'])
    res['verdict_without_C1'] = 'NEG' if viol else ('POS' if (res['H1'] and enough and res['controls_pass_C2_C3_C4']) else 'INCONCLUSIVE')
    print('resolved levels >= 4: %s   H1 %s   H2 %s   H3 %s   C2 %s  C3 %s  C4 %s   VERDICT (C1 checked separately) %s' % (
        res['resolved_levels_ge4'], res['H1'], res['H2'], res['H3'], res['C2']['pass'], res['C3']['pass'], res['C4']['pass'],
        res['verdict_without_C1']))
    json.dump(res, open(resfile, 'w'), indent=1)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'run':
        stage_run(sys.argv[2], sys.argv[3], [int(t) for t in sys.argv[4].split(',')], [int(t) for t in sys.argv[5].split(',')],
                  [int(t) for t in sys.argv[6].split(',')], int(sys.argv[7]))
    elif cmd == 'report':
        stage_report(sys.argv[2], sys.argv[3], sys.argv[4])
