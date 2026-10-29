"""golden_cone part (A): the golden Weil element w = alpha + beta t at the six golden levels, its cone geometry, and the
checks (integrality of T_l = a + b T2 for l <= 97, span residual, Sage Newforms cross-check, p_l vs M(l,k), PARI zeros).
Usage: sage -python gc_cone.py DATADIR   (reads DATADIR/B_<p>.npz; writes DATADIR/fn_cache.pkl, partA.json, checksA.json)"""
import sys, os, json, math, time, pickle
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gc_core import (fn_values, Golden, cone, p_l, LEVELS, KINDS, SCAN, GRID, EPS, TPLUS, TMINUS, TestFn, arch_A,
                     prime_powers, primes_upto)


def fstage(args):
    return fn_values(*args)


def main():
    D = sys.argv[1]
    t0 = time.time()
    cache = os.environ.get('GC_CACHE', os.path.join(D, 'fn_cache.pkl'))
    if os.path.exists(cache):
        FN = pickle.load(open(cache, 'rb'))
    else:
        with Pool(8) as pool:
            fs = pool.map(fstage, [(k, X) for k in KINDS for X in SCAN])
        FN = {(f['kind'], f['X']): f for f in fs}
        pickle.dump(FN, open(cache, 'wb'))
    print(f"function stage {time.time() - t0:.1f}s", flush=True)
    from sage.all import Newforms, QQ, PolynomialRing
    rows, checks = [], {}
    for p in LEVELS:
        G = Golden(os.path.join(D, f'B_{p}.npz'))
        ck = dict(p=p, H=G.lev.H, null_sv=G.null_sv, next_sv=G.next_sv, ab_max_dev_from_integer_or_residual=G.ab_err,
                  T2_charpoly=[float(np.trace(G.T2)), float(np.linalg.det(G.T2))], invariance_max=G.inv_err)
        ck['a_l_b_l'] = {str(l): G.abi[l] for l in primes_upto(100) if l != p}
        # Sage Newforms cross-check: {a + b t+, a + b t-} = embeddings of a_l of the golden orbit
        nf = [f for f in Newforms(p, names='c') if f.hecke_eigenvalue_field().degree() == 2
              and f[2].minpoly() == PolynomialRing(QQ, 'x')('x^2 + x - 1')]
        f = nf[0]
        K = f.hecke_eigenvalue_field()
        embs = K.embeddings(__import__('sage.all', fromlist=['RR']).RR)
        dev = 0.0
        for l in primes_upto(100):
            vals = sorted(float(e(f[l])) for e in embs)
            if l == p:
                ck['a_p_newform'] = vals
                continue
            a, b = G.abi[l]
            mine = sorted([a + b * TPLUS, a + b * TMINUS])
            dev = max(dev, abs(vals[0] - mine[0]), abs(vals[1] - mine[1]))
        ck['newform_dev'] = dev
        # p_l formula vs eigenvalue of M(l,k) on V (each embedding)
        pdev = 0.0
        for (l, k), M in G.lev.M.items():
            MV = G.restrict(M)
            ev = np.sort(np.linalg.eigvals(MV).real)
            a, b = G.abi[l]
            gv1 = {(l, j): (1.0 if j == k else 0.0) for j in range(1, k + 1)}
            mine = np.sort([p_l(l, gv1, [a + b * t])[0] / math.log(l) for t in (TPLUS, TMINUS)])
            pdev = max(pdev, float(np.abs(ev - mine).max()))
        ck['p_l_vs_M_maxdev'] = pdev
        span = 0.0
        for kind in KINDS:
            for X in SCAN:
                fv = FN[(kind, float(X))]
                wv = G.weil(fv)
                c = cone(wv['alpha'], wv['beta'])
                span = max(span, wv['span_res'], wv['inv_res'])
                mn = min(c['Wp'], c['Wm'])
                rows.append(dict(p=p, eps=EPS[p], kind=kind, X=float(X), A=wv['A'], alpha=wv['alpha'], beta=wv['beta'],
                                 Wp=c['Wp'], Wm=c['Wm'], N=c['N'], Tr=c['Tr'], minW=mn,
                                 argmin='W+' if c['Wp'] <= c['Wm'] else 'W-', delta=mn / wv['A'], ghat0=fv['ghat0'],
                                 minW_over_ghat0=mn / fv['ghat0'], rho=c['Wp'] / c['Wm'] if c['Wm'] != 0 else None,
                                 grid=float(X) in GRID))
        ck['span_or_invariance_max_residual'] = span
        checks[p] = ck
        print(p, json.dumps({k: v for k, v in ck.items() if k != 'a_l_b_l'}), flush=True)
    # PARI zeros normalisation check at 23 and 107, rcos, X = 8, 20, 50
    from sage.all import pari
    norm = []
    for p in (23, 107):
        mf = pari.mfinit([p, 2], 0)
        EB, FL = pari.mfeigenbasis(mf), pari.mffields(mf)
        F = [EB[i] for i in range(len(EB)) if int(pari.poldegree(FL[i])) == 2]
        Ls = pari.lfunmf(mf, F[0])
        zs = [[float(z) for z in pari.lfunzeros(Ls[i], 120)] for i in range(2)]
        for X in (8, 20, 50):
            T = TestFn('rcos', math.log(X) / 2)
            fv = dict(X=float(X), A0=arch_A(T, 1.0), gv={(l, k): T.g(k * math.log(l)) for (l, k) in prime_powers(X)})
            G = Golden(os.path.join(D, f'B_{p}.npz'))
            c = cone(**{k: v for k, v in G.weil(fv).items() if k in ('alpha', 'beta')})
            sums = [sum((1 if abs(z) < 1e-8 else 2) * T.ghat(z) for z in zz) for zz in zs]
            mine = sorted([c['Wp'], c['Wm']])
            sums_s = sorted(sums)
            norm.append(dict(p=p, X=X, zero_sums=sums_s, W=mine, n_zeros=[len(z) for z in zs],
                             central_zero=[sum(1 for z in zz if abs(z) < 1e-8) for zz in zs],
                             rel_err=max(abs(a - b) / abs(a) for a, b in zip(sums_s, mine)), ghat_at_T=T.ghat(120)))
            print(norm[-1], flush=True)
    checks['pari_norm'] = norm
    json.dump(rows, open(os.path.join(D, 'partA.json'), 'w'), indent=0)
    json.dump(checks, open(os.path.join(D, 'checksA.json'), 'w'), indent=1)
    print(f"done {time.time() - t0:.1f}s")


if __name__ == '__main__':
    main()
