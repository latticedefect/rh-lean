"""lock_fields.py -- a quick test, not a receipt (Tom 2026-11-17: "the clock and the torus doubling is the same thing",
"Yes, test it").

The lock of compute/receipts/2026-11-15_photon_lock: q = lambda_PF / lambda_1, the photon-free minimum of the Weil form
over the second eigenvalue of the full form (pole square included), with the pole moments c0, c1 of the full form's two
lowest eigenvectors and the two-level value c0^2 / (c0^2 + c1^2). There it is measured for zeta only. Here the same
quantities for the forms of three quadratic fields, in the same basis:

  zeta        the form of photon_lock (control: its q at levels 3, 4)
  Q(i)        zeta * L(., chi_-4)   (compute/sage/dedekind_gaussian, used unchanged; 2 ramified)
  Q(sqrt -3)  zeta * L(., chi_-3)   (odd character, conductor 3; 2 inert)
  Q(sqrt 5)   zeta * L(., chi_5)    (even character, conductor 5; 2 inert)

Each field's form is zeta's form plus the form of its character: archimedean kernel Re psi(3/4 + it/2) - log pi + log N
(odd) or Re psi(1/4 + it/2) - log pi + log N (even), primes weighted by chi(m). The pole square 2 M0^2 is zeta's.

Imported unchanged and read end to end: widen_budget (_load, gl_nodes, level, cmin), dedekind_gaussian (arch_chi_mats, chi4).

Usage (repository root):
  sage -python compute/sage/widen_budget/widen_budget.py polys 40 <cache.json>
  sage -python intake/raw/plans_2026-11-17/lock_doubling/scratch/lock_fields.py <cache.json> <out.jsonl> <levels> <J,..> <dps> <N>
"""
import os, sys, json, time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'widen_budget'))
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'dedekind_gaussian'))
import widen_budget as wb
import dedekind_gaussian as dg

FIELDS = ['zeta', 'Q(i)', 'Q(sqrt-3)', 'Q(sqrt5)']


def chi3(m):
    r = m % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


def chi5(m):
    r = m % 5
    return 0 if r == 0 else (1 if r in (1, 4) else -1)


def _task(task):
    import mpmath as mp
    cache, x, J, dps, N = task
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, J)
    nodes = wb.gl_nodes(mp, N)
    L = wb.level(mp, data, nodes, x, J, mp.mpf(1))
    G, Ar, Pr, c = L['G'], L['Ar'], L['Pr'], L['c']
    A1, A2 = dg.arch_chi_mats(mp, data, nodes, x, J, G, Ar)      # chi_-4: odd, conductor 4, computed two ways
    Wz = Ar.copy()
    for m, M in Pr.items(): Wz += M

    def chi_part(arch, chi):
        W = arch.copy()
        for m, M in Pr.items():
            if chi(m): W += chi(m) * M
        return W

    forms = {'zeta': Wz,
             'Q(i)': Wz + chi_part(A1, dg.chi4),
             'Q(sqrt-3)': Wz + chi_part(A1 + (mp.log(3) - mp.log(4)) * G, chi3),
             'Q(sqrt5)': Wz + chi_part(Ar + mp.log(5) * G, chi5)}
    Lc = mp.cholesky(G); Li = mp.inverse(Lc); ct = Li * c
    nf = lambda t: mp.nstr(t, 25)
    row = {'x': x, 'J': J, 'dps': dps, 'N': N, 'fields': {}}
    for name in FIELDS:
        A0 = forms[name]
        A = A0 + 2 * (c * c.T)
        B = Li * A * Li.T; B = (B + B.T) / 2
        E, Q = mp.eigsy(B)
        order = sorted(range(J), key=lambda k: E[k])
        c0 = mp.fsum(ct[i] * Q[i, order[0]] for i in range(J))
        c1 = mp.fsum(ct[i] * Q[i, order[1]] for i in range(J))
        Epf = wb.cmin(mp, A0, G, c)
        lam = [E[k] for k in order[:3]]
        row['fields'][name] = {'lam0': nf(lam[0]), 'lam1': nf(lam[1]), 'lam2': nf(lam[2]), 'lam_pf': nf(Epf[0]),
                               'lam_pf2': nf(Epf[1]), 'q': nf(Epf[0] / lam[1]), 'c1_over_c0': nf(abs(c1 / c0)),
                               'two_level': nf(c0 ** 2 / (c0 ** 2 + c1 ** 2))}
    row['wall_s'] = round(time.time() - t0, 1)
    return row


def main(cache, out, levels, Js, dps, N, nproc=12):
    tasks = [(cache, x, J, dps, N) for J in Js for x in levels]
    tasks.sort(key=lambda t: -(t[2] ** 3 * t[1]))
    t0 = time.time()
    with get_context('spawn').Pool(min(nproc, len(tasks))) as pool, open(out, 'a') as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + '\n'); f.flush()
            print('[%4.0fs] x=%2d J=%d (%ss)' % (time.time() - t0, r['x'], r['J'], r['wall_s']), flush=True)


def table(out):
    rows = [json.loads(l) for l in open(out)]
    Js = sorted({r['J'] for r in rows}); levels = sorted({r['x'] for r in rows})
    get = lambda x, J: next((r for r in rows if r['x'] == x and r['J'] == J), None)
    for name in FIELDS:
        print('\n== %s ==  (J = %d; in brackets q at J = %d; "res" = the two q agree to 5e-4)' % (name, Js[-1], Js[0]))
        print('  x     lam0        lam1        lam2        lam_PF      q=lam_PF/lam1         two-level   |c1/c0|   res')
        for x in levels:
            H, Lo = get(x, Js[-1]), get(x, Js[0])
            if not (H and Lo): continue
            h, l = H['fields'][name], Lo['fields'][name]
            res = abs(float(h['q']) - float(l['q'])) <= 5e-4
            print('  %2d  %10.3e  %10.3e  %10.3e  %10.3e  %.6f (%.6f)  %.6f  %.5f   %s' % (
                x, float(h['lam0']), float(h['lam1']), float(h['lam2']), float(h['lam_pf']), float(h['q']), float(l['q']),
                float(h['two_level']), float(h['c1_over_c0']), 'yes' if res else 'no'))


if __name__ == '__main__':
    if sys.argv[1] == 'table':
        table(sys.argv[2])
    else:
        main(sys.argv[1], sys.argv[2], [int(t) for t in sys.argv[3].split(',')], [int(t) for t in sys.argv[4].split(',')],
             int(sys.argv[5]), int(sys.argv[6]))
        table(sys.argv[2])
