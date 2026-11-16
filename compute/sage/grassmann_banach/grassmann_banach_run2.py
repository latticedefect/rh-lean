"""grassmann_banach run 2 (proposal addendum A): Grassmann approximants on widen_budget's exact machinery.
Usage (repository root): sage -python compute/sage/grassmann_banach/grassmann_banach_run2.py <cache80.json> <out.jsonl>"""
import sys, os, json, time, itertools, importlib.util
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
WB = os.path.join(HERE, '..', 'widen_budget', 'widen_budget.py')

def _wb():
    spec = importlib.util.spec_from_file_location('widen_budget', WB)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m

def eig_c(mp, wb, M, G, c):
    """all eigenpairs of v^T M v / v^T G v on {c^T v = 0} (widen_budget.cmin's transform), vectors G-normalised."""
    J = M.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * M * Li.T; B = (B + B.T) / 2
    b = Li * c; nb2 = mp.fsum(b[i] ** 2 for i in range(J))
    hv = b.copy(); hv[0] += mp.sign(b[0]) * mp.sqrt(nb2)
    H = mp.eye(J) - 2 * (hv * hv.T) / mp.fsum(hv[i] ** 2 for i in range(J))
    C = H * B * H
    Cs = mp.matrix(J - 1, J - 1)
    for i in range(1, J):
        for j in range(1, J): Cs[i - 1, j - 1] = C[i, j]
    Cs = (Cs + Cs.T) / 2
    E, Q = mp.eigsy(Cs)
    order = sorted(range(J - 1), key=lambda k: E[k])
    def vec(k):
        y = mp.matrix(J, 1)
        for i in range(1, J): y[i] = Q[i - 1, k]
        return Li.T * (H * y)
    return [E[k] for k in order], vec(order[0]), vec(order[-1])

def task(t):
    import mpmath as mp
    cache, n, J, dps, N = t
    wb = _wb(); mp.mp.dps = dps; t0 = time.time()
    data = wb._load(cache, mp, J); nodes = wb.gl_nodes(mp, N)
    Lv = wb.level(mp, data, nodes, n + 1, J, mp.mpf(1))
    G, Ar, Pr, c = Lv['G'], Lv['Ar'], Lv['Pr'], Lv['c']
    P = [p for p in range(2, n + 1) if wb.mangoldt(p) == p]
    byp = {p: wb.msum(mp, J, [M for m, M in Pr.items() if wb.mangoldt(m) == p]) for p in P}
    W = Ar + wb.msum(mp, J, list(byp.values()))
    nf = lambda x: mp.nstr(x, 30)
    out = {'n': n, 'J': J, 'dps': dps, 'N': N, 'primes': P, 'lam': {}, 'E': {}}
    for r in range(len(P) + 1):
        for S in itertools.combinations(P, r):
            key = '-'.join(map(str, S)) or '0'
            Q = Ar + wb.msum(mp, J, [byp[p] for p in S])
            out['lam'][key] = nf(wb.cmin(mp, Q, G, c)[0])
            if r < len(P):
                Ek = Q - W
                ev, u, v = eig_c(mp, wb, Ek, G, c)
                rec = {'min': nf(ev[0]), 'max': nf(ev[-1])}
                if ev[0] < 0 < ev[-1]:
                    th = mp.atan(mp.sqrt(-ev[0] / ev[-1]))
                    g = mp.cos(th) * u + mp.sin(th) * v
                    rec['wit_E'] = nf(wb.qf(g, Ek, g)); rec['wit_pole'] = nf((c.T * g)[0])
                    rec['wit_norm'] = nf(wb.qf(g, G, g))
                    rec['wit_next'] = {}
                    for p in P:
                        if p not in S:
                            Qn = Q + byp[p]
                            rec['wit_next'][str(p)] = nf(wb.qf(g, Qn - W, g))
                out['E'][key] = rec
    out['wall_s'] = round(time.time() - t0, 1)
    return out

if __name__ == '__main__':
    cache, outp = sys.argv[1], sys.argv[2]
    tasks = [(cache, n, J, 150, 300) for n in range(2, 9) for J in (80, 60, 40)] + [(cache, 2, 80, 100, 300)]
    tasks.sort(key=lambda t: -(t[2] ** 3 * 2 ** t[1]))
    t0 = time.time()
    with get_context('spawn').Pool(14) as pool, open(outp, 'w') as f:
        for r in pool.imap_unordered(task, tasks):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(f"[{time.time()-t0:6.0f}s] n={r['n']} J={r['J']} dps={r['dps']} lam0 {float(r['lam']['0']):+.4e} "
                  f"lamW {float(r['lam']['-'.join(map(str, r['primes']))]):+.4e} ({r['wall_s']}s)", flush=True)
