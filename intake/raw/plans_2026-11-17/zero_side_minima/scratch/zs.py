# zs.py -- quick test (zero_side_minima, H104, 2026-11-17). Not a receipt.
# The photon-free minimum lambda(x) of widen_budget (Legendre basis P_{2i}(w/a) on [-a, a], a = log(x)/2) read from the
# zeros. On even windows the full Weil form is Z = 2 sum_{gamma>0} e(gamma) e(gamma)^T with
#   e_i(t) = ghat_i(t) = int_{-a}^{a} P_{2i}(w/a) e^{itw} dw = 2a (-1)^i j_{2i}(a t),
# the pole vector is c_i = 2a i_{2i}(a/2) and the Gram matrix G = a diag(2/(4i+1)). widen_budget's photon-free matrix
# A0 = Ar + sum Pr equals Z - 2 c c^T (explicit formula), so Z_inf := A0 + 2cc^T is the zero sum over ALL zeros, exactly.
# widen_budget.py (compute/sage/widen_budget/widen_budget.py) is imported unchanged (read end to end): _load, gl_nodes,
# level, msum, cmin. Its cache wb_cache80.json is read from .lake/grassmann_banach/ (not written).
#
# Usage (run with `sage -python`, from anywhere):
#   zs.py prime <x,..> <J,..> <dps> <Nz> <out.jsonl>      prime side + zero side, J <= 80
#   zs.py zero  <x,..> <J,..> <dps> <Nz> <out.jsonl>      zero side only (any J)
import sys, os, json, time, importlib.util
from fractions import Fraction
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', '..'))
CACHE = os.path.join(REPO, '.lake', 'grassmann_banach', 'wb_cache80.json')
ZEROS = os.path.join(HERE, 'zeros.json')
CHECK_N = [60, 80, 100, 150, 200, 300, 500, 750, 1000, 1500, 2000, 3000, 4000, 6000]


def _wb():
    spec = importlib.util.spec_from_file_location('wb', os.path.join(REPO, 'compute', 'sage', 'widen_budget', 'widen_budget.py'))
    wb = importlib.util.module_from_spec(spec); spec.loader.exec_module(wb)
    return wb


def sphj(mp, nmax, z):
    """[j_0(z), ..., j_nmax(z)], z > 0. Forward recurrence where z exceeds nmax (stable for n < z), else Miller's
    backward recurrence normalised by sum (2n+1) j_n^2 = 1, sign fixed by j_0 = sin z / z or j_1."""
    s, co = mp.sin(z), mp.cos(z)
    j0 = s / z; j1 = s / z ** 2 - co / z
    if z > 1.3 * nmax + 30:
        out = [j0, j1]
        for n in range(1, nmax):
            out.append((2 * n + 1) / z * out[n] - out[n - 1])
        return out[:nmax + 1]
    N0 = int(max(nmax, float(z))) + 2 * mp.mp.dps + 60
    jp, jc = mp.mpf(0), mp.mpf(10) ** (-50)
    out = [None] * (nmax + 1); S = mp.mpf(0)
    for n in range(N0, 0, -1):
        if n <= nmax: out[n] = jc
        S += (2 * n + 1) * jc ** 2
        jp, jc = jc, (2 * n + 1) / z * jc - jp
    out[0] = jc; S += jc ** 2
    nrm = 1 / mp.sqrt(S)
    out = [t * nrm for t in out]
    ref, got = (j0, out[0]) if abs(j0) > abs(j1) else (j1, out[1])
    if (ref < 0) != (got < 0): out = [-t for t in out]
    return out


def evec(mp, a, J, t):
    j = sphj(mp, 2 * J - 2, a * t)
    return [2 * a * (-1) ** i * j[2 * i] for i in range(J)]


def zero_side_basics(mp, x, J):
    a = mp.log(mp.mpf(x)) / 2
    G = mp.matrix(J, J)
    for i in range(J): G[i, i] = a * mp.mpf(2) / (4 * i + 1)
    c = mp.matrix([2 * a * mp.besseli(2 * i + mp.mpf(1) / 2, a / 2) * mp.sqrt(mp.pi / a) for i in range(J)])
    return a, G, c


def lowest_full(mp, M, G, k=3):
    """k lowest eigenvalues of M relative to G and their eigenvectors (v^T G v = 1)."""
    J = M.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * M * Li.T; B = (B + B.T) / 2
    E, Q = mp.eigsy(B)
    order = sorted(range(J), key=lambda t: E[t])
    vecs = [Li.T * mp.matrix([Q[i, t] for i in range(J)]) for t in order[:k]]
    return [E[t] for t in order[:k]], vecs


def dot(u, v): return sum(u[i] * v[i] for i in range(len(u)))


def legendre_deriv_at_1(n, k):
    # P_n^{(k)}(1) = (n+k)! / (2^k k! (n-k)!)
    if k > n: return 0
    from math import factorial
    return Fraction(factorial(n + k), 2 ** k * factorial(k) * factorial(n - k))


def _task(task):
    import mpmath as mp
    mode, x, J, dps, Nz = task
    mp.mp.dps = dps
    t0 = time.time()
    wb = _wb()
    zs = json.load(open(ZEROS))
    gam = [mp.mpf(zs[str(n)]) for n in range(1, Nz + 1)]
    a, G, c = zero_side_basics(mp, x, J)
    nf = lambda t, d=25: mp.nstr(t, d)
    res = {'mode': mode, 'x': x, 'J': J, 'dps': dps, 'Nz': Nz, 'gamma_Nz': nf(gam[-1], 12)}
    # evaluation matrix rows e(gamma_n)
    E = [evec(mp, a, J, g) for g in gam]
    # control: spherical Bessel against mpmath.besselj at three zeros, all orders
    errs = []
    for n in (0, Nz // 2, Nz - 1):
        z = a * gam[n]
        for i in range(0, J, max(1, J // 8)):
            ref = 2 * a * (-1) ** i * mp.besselj(2 * i + mp.mpf(1) / 2, z) * mp.sqrt(mp.pi / (2 * z))
            errs.append(abs(E[n][i] - ref))
    res['ctl_bessel_maxabs'] = nf(max(errs), 3)
    # cumulative zero sums at checkpoints
    Ns = [N for N in CHECK_N if N <= Nz]
    if Nz not in Ns: Ns.append(Nz)
    Z = mp.matrix(J, J); done = 0; ZN = {}
    for N in Ns:
        for n in range(done, N):
            e = E[n]
            for i in range(J):
                ei2 = 2 * e[i]
                for k in range(i, J): Z[i, k] += ei2 * e[k]
        done = N
        S = mp.matrix(J, J)
        for i in range(J):
            for k in range(i, J): S[i, k] = S[k, i] = Z[i, k]
        ZN[N] = S
    # zero-side minima at each checkpoint (N >= J)
    zrows = []
    for N in Ns:
        if N < J: continue
        Ez, vz = wb.cmin(mp, ZN[N], G, c, vec=True)
        lf, uf = lowest_full(mp, ZN[N], G, 2)
        zrows.append({'N': N, 'lam_pf_zero': nf(Ez[0]), 'lam_pf2_zero': nf(Ez[1]), 'lam0_zero': nf(lf[0]), 'lam1_zero': nf(lf[1]),
                      'g_a': nf(sum(vz[i] for i in range(J)), 6)})
        res.setdefault('_vz', {})[N] = vz
    res['zero_rows'] = zrows
    vzN = res.pop('_vz')
    if mode == 'prime':
        data = wb._load(CACHE, mp, J)
        nodes = wb.gl_nodes(mp, 300)
        Lv = wb.level(mp, data, nodes, x, J, mp.mpf(1))
        res['ctl_G'] = nf(max(abs(Lv['G'][i, k] - G[i, k]) for i in range(J) for k in range(J)), 3)
        res['ctl_c'] = nf(max(abs(Lv['c'][i] - c[i]) for i in range(J)), 3)
        A0 = Lv['Ar'] + wb.msum(mp, J, Lv['Pr'].values())
        Zinf = A0 + 2 * (c * c.T)
        Ep, vp = wb.cmin(mp, A0, G, c, vec=True)
        lam = Ep[0]
        lf, uf = lowest_full(mp, Zinf, G, 3)
        res.update(lam_pf=nf(lam, 30), lam_pf2=nf(Ep[1]), lam0=nf(lf[0]), lam1=nf(lf[1]), lam2=nf(lf[2]),
                   c0=nf(dot(c, uf[0])), c1=nf(dot(c, uf[1])), c2=nf(dot(c, uf[2])))
        # tail matrices Zinf - Z_N: lowest eigenvalue (PSD check) and the minimiser's tail
        tails = []
        for N in Ns:
            T = Zinf - ZN[N]; T = (T + T.T) / 2
            lt = lowest_full(mp, T, G, 1)[0] if N in (Ns[0], Ns[len(Ns) // 2], Ns[-1]) else [None]
            q = lambda v: (v.T * T * v)[0]
            row = {'N': N, 'tail_min_eig': lt[0] is not None and nf(lt[0], 6), 'tail_pf_share': nf(q(vp) / lam, 8),
                   'tail_u0_share': nf(q(uf[0]) / lf[0], 8), 'tail_u1_share': nf(q(uf[1]) / lf[1], 8)}
            if N in vzN:
                vz = vzN[N]; row['vN_on_Zinf'] = nf(((vz.T * Zinf * vz)[0]), 12)
            tails.append(row)
        res['tails'] = tails
        # per-zero decomposition of the prime-side minimiser and of the two lowest full-form eigenvectors
        for tag, v, lv in (('pf', vp, lam), ('u0', uf[0], lf[0]), ('u1', uf[1], lf[1])):
            gh = [dot(E[n], v) for n in range(Nz)]
            res['share_' + tag] = [mp.nstr(2 * g ** 2 / lv, 8) for g in gh]
            res['ghat_' + tag] = [mp.nstr(g, 8) for g in gh[:300]]
        # endpoint derivatives and value at 0 of the minimiser, u0, u1
        for tag, v in (('pf', vp), ('u0', uf[0]), ('u1', uf[1])):
            res['endpoint_' + tag] = [nf(sum(v[i] * mp.mpf(legendre_deriv_at_1(2 * i, k)) for i in range(J)) / a ** k, 6)
                                     for k in range(6)]
            res['ghat0_' + tag] = nf(2 * a * v[0], 12)
            res['ghat_grid_' + tag] = [mp.nstr(dot(evec(mp, a, J, mp.mpf(k) / 4), v), 8) for k in range(1, 4 * 80 + 1)]
            res['coef_' + tag] = [mp.nstr(v[i], 70) for i in range(J)]
    else:
        # zero side only: minimiser at the largest N, its decomposition over the zeros used
        Nmax = Ns[-1]
        vz = vzN[Nmax]
        lam = mp.mpf(zrows[-1]['lam_pf_zero'])
        gh = [dot(E[n], vz) for n in range(Nz)]
        res['share_pf'] = [mp.nstr(2 * g ** 2 / lam, 8) for g in gh]
        res['coef_pf'] = [mp.nstr(vz[i], 70) for i in range(J)]
        res['endpoint_pf'] = [nf(sum(vz[i] * mp.mpf(legendre_deriv_at_1(2 * i, k)) for i in range(J)) / a ** k, 6) for k in range(6)]
        lf, uf = lowest_full(mp, ZN[Nmax], G, 2)
        res.update(c0=nf(dot(c, uf[0])), c1=nf(dot(c, uf[1])))
        for tag, v, lv in (('u0', uf[0], lf[0]), ('u1', uf[1], lf[1])):
            gh = [dot(E[n], v) for n in range(Nz)]
            res['share_' + tag] = [mp.nstr(2 * g ** 2 / lv, 8) for g in gh]
            res['coef_' + tag] = [mp.nstr(v[i], 70) for i in range(J)]
    res['wall_s'] = round(time.time() - t0, 1)
    return res


def run(mode, xs, Js, dps, Nz, out, nproc=4):
    tasks = [(mode, x, J, dps, Nz) for J in Js for x in xs]
    tasks.sort(key=lambda t: -t[2])
    t0 = time.time()
    with get_context('spawn').Pool(min(nproc, len(tasks))) as pool, open(out, 'a') as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + '\n'); f.flush()
            z = r['zero_rows'][-1]
            print(f"[{time.time() - t0:6.0f}s] {mode} x={r['x']} J={r['J']} Nz={r['Nz']} "
                  f"lam_pf(prime) {r.get('lam_pf', '-')[:12]}  lam_pf(zero,N={z['N']}) {z['lam_pf_zero'][:12]}  "
                  f"bessel {r['ctl_bessel_maxabs']} ({r['wall_s']}s)", flush=True)


if __name__ == '__main__':
    mode = sys.argv[1]
    run(mode, [int(t) for t in sys.argv[2].split(',')], [int(t) for t in sys.argv[3].split(',')], int(sys.argv[4]),
        int(sys.argv[5]), sys.argv[6])
