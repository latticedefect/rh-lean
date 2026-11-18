# zs2.py -- quick test (zero_side_minima, H104, 2026-11-17). Not a receipt.
# The zero side with the zeros above gamma_N replaced by the smooth Riemann-von Mangoldt density (tail.py):
#   Z(N) = 2 sum_{n <= N} e(gamma_n) e(gamma_n)^T + Ts(T0),  T0 in (gamma_N, gamma_{N+1}) with N_s(T0) = N,
# lambda_zs(N) = min of Z(N) / G on c^perp (widen_budget.cmin). Prime mode (J <= 80) also compares with widen_budget's
# exact A0 + 2cc^T. Usage (sage -python): zs2.py <prime|zero> <x,..> <J,..> <dps> <N,..> <out.jsonl>
import sys, os, json, time
from multiprocessing import get_context
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zs, tail


def _task(task):
    import mpmath as mp
    mode, x, J, dps, Ns = task
    mp.mp.dps = dps
    t0 = time.time()
    wb = zs._wb()
    Z0 = json.load(open(zs.ZEROS))
    Nz = max(Ns)
    gam = [mp.mpf(Z0[str(n)]) for n in range(1, Nz + 2)]
    a, G, c = zs.zero_side_basics(mp, x, J)
    nf = lambda t, d=25: mp.nstr(t, d)
    res = {'mode': mode, 'x': x, 'J': J, 'dps': dps, 'Ns': Ns, 'tail_model': 'smooth + Landau term n = x' if wb.mangoldt(x) else 'smooth'}
    E = [zs.evec(mp, a, J, g) for g in gam[:Nz]]
    Z = mp.matrix(J, J); done = 0; ZN = {}; T0s = {}
    for N in sorted(Ns):
        for n in range(done, N):
            e = E[n]
            for i in range(J):
                ei2 = 2 * e[i]
                for k in range(i, J): Z[i, k] += ei2 * e[k]
        done = N
        S = mp.matrix(J, J)
        for i in range(J):
            for k in range(i, J): S[i, k] = S[k, i] = Z[i, k]
        T0, how = tail.pick_T0(mp, gam[N - 1], gam[N], N)
        Ts = tail.smooth_tail(mp, a, J, T0)
        lam_x = wb.mangoldt(x)
        if lam_x: Ts = Ts + tail.landau_tail(mp, a, J, T0, mp.log(lam_x) / (mp.pi * mp.sqrt(x)))
        ZN[N] = (S, Ts); T0s[N] = (T0, how)
    rows = []; vzs = {}
    for N in sorted(Ns):
        S, Ts = ZN[N]
        Ez, vz = wb.cmin(mp, S + Ts, G, c, vec=True)
        vzs[N] = vz
        lamz = Ez[0]
        rows.append({'N': N, 'T0': nf(T0s[N][0], 12), 'T0_rule': T0s[N][1], 'lam_zs': nf(lamz, 30), 'lam_zs2': nf(Ez[1], 12),
                     'lam_zeros_only': nf(wb.cmin(mp, S, G, c)[0], 12),
                     'smooth_tail_share_of_vz': nf((vz.T * Ts * vz)[0] / lamz, 10)})
    res['rows'] = rows
    Nmax = max(Ns)
    S, Ts = ZN[Nmax]
    Zfull = S + Ts
    lf, uf = zs.lowest_full(mp, Zfull, G, 3)
    res.update(lam0=nf(lf[0]), lam1=nf(lf[1]), lam2=nf(lf[2]), c0=nf(zs.dot(c, uf[0])), c1=nf(zs.dot(c, uf[1])),
               c2=nf(zs.dot(c, uf[2])))
    vz = vzs[Nmax]; lamz = mp.mpf(rows[-1]['lam_zs'])
    for tag, v, lv in (('pf', vz, lamz), ('u0', uf[0], lf[0]), ('u1', uf[1], lf[1])):
        gh = [zs.dot(E[n], v) for n in range(Nz)]
        res['share_' + tag] = [mp.nstr(2 * g ** 2 / lv, 8) for g in gh]
        res['smooth_share_' + tag] = nf((v.T * Ts * v)[0] / lv, 10)
        res['coef_' + tag] = [mp.nstr(v[i], 70) for i in range(J)]
        res['endpoint_' + tag] = [nf(sum(v[i] * mp.mpf(zs.legendre_deriv_at_1(2 * i, k)) for i in range(J)) / a ** k, 6)
                                  for k in range(4)]
    if mode == 'prime':
        data = wb._load(zs.CACHE, mp, J)
        nodes = wb.gl_nodes(mp, 300)
        Lv = wb.level(mp, data, nodes, x, J, mp.mpf(1))
        A0 = Lv['Ar'] + wb.msum(mp, J, Lv['Pr'].values())
        Zinf = A0 + 2 * (c * c.T)
        Ep, vp = wb.cmin(mp, A0, G, c, vec=True)
        lam = Ep[0]
        res['lam_pf_prime'] = nf(lam, 30)
        for r in rows:
            N = r['N']; S, Ts = ZN[N]
            exact_tail = ((vp.T * (Zinf - S) * vp)[0]) / lam
            smooth = ((vp.T * Ts * vp)[0]) / lam
            r.update(rel_zs_vs_prime=nf(mp.mpf(r['lam_zs']) / lam - 1, 6), vp_exact_tail_share=nf(exact_tail, 8),
                     vp_smooth_tail_share=nf(smooth, 8), vz_on_Zinf=nf(((vzs[N].T * Zinf * vzs[N])[0]) / lam - 1, 6))
            # matrix-level comparison of the smooth tail with the exact tail
            D = (Zinf - S) - Ts; D = (D + D.T) / 2
            ld = zs.lowest_full(mp, D, G, 1)[0][0]
            L = mp.cholesky(G); Li = mp.inverse(L)
            B = Li * D * Li.T; B = (B + B.T) / 2
            ev = mp.eigsy(B, eigvals_only=True)
            r.update(tail_diff_min_eig=nf(min(ev), 6), tail_diff_max_eig=nf(max(ev), 6))
        res['lam0_prime'] = nf(zs.lowest_full(mp, Zinf, G, 1)[0][0])
    res['wall_s'] = round(time.time() - t0, 1)
    return res


def run(mode, xs, Js, dps, Ns, out, nproc=int(os.environ.get("NPROC", "4"))):
    tasks = [(mode, x, J, dps, Ns) for J in Js for x in xs]
    tasks.sort(key=lambda t: -t[2])
    t0 = time.time()
    with get_context('spawn').Pool(min(nproc, len(tasks))) as pool, open(out, 'a') as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + '\n'); f.flush()
            z = r['rows'][-1]
            print(f"[{time.time() - t0:6.0f}s] {mode} x={r['x']} J={r['J']} N={z['N']} lam_zs {float(z['lam_zs']):.6e} "
                  f"prime {float(r['lam_pf_prime']) if 'lam_pf_prime' in r else '-'}  rel {z.get('rel_zs_vs_prime', '-')} ({r['wall_s']}s)",
                  flush=True)


if __name__ == '__main__':
    run(sys.argv[1], [int(t) for t in sys.argv[2].split(',')], [int(t) for t in sys.argv[3].split(',')], int(sys.argv[4]),
        [int(t) for t in sys.argv[5].split(',')], sys.argv[6])
