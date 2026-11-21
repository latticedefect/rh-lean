"""Quick test (not a receipt): the amplifier at the lift's height on the icosian Brandt forms against zeta_K's deficit at (2).
Tom, 2026-11-21: "Yes, test it" (the weight that depends on the form and on the lift's height, still a square,
w_f(tau) = |sum c_n lambda_f(n) N n^(-i tau)|^2, left untested by icosian_amplified.py).
Setup as icosian_amplified.py (same windows, levels 47 ... 257, Hecke data from icosian_hecke.json, r0 = 1, r1 = zeta_K's smooth
density), now with the weight on each lift:
  D_B(l, x) = sum_f (16 - t_f^2) sum over the lifts tau of f, |tau| <= T1, of r(tau) ghat_x(tau)^2 W_f(tau).
Quadratic amplifiers over the 16 ideals of norm <= 64 made of (2), (3), 11a/b, 19a/b, 29a/b, 31a/b: W_f(tau) = c^T U U^* c with
U_n = lambda_f(n) N n^(-i tau), so D_B = c^T M_x c with M_x(n, m) = sum_f (16 - t_f^2) lambda_f(n) lambda_f(m) F_x(theta_f, log(N n/N m)),
F_x(theta, l) = sum over the lifts of r ghat_x^2 cos(l tau) (real: the two lift families are mirror images). F on a theta grid by
F = Re sum_s e^(i l s theta/L) [Phi_s @ e^(2 pi i l k/L)], interpolated at theta_f; r0 checked against Poisson,
F = 2L sum_m cos(m theta) (a(mL - l) + a(mL + l))/2, a = g * g.
Named, made without the zeros: lift-height L1 c = 1, L2 c = Lambda_K/sqrt N, L4 c = N^(-1/2) (partial L(f, 1/2 + i tau)) over the 12
ideals of norm <= 31; per lift directly: L3 Iwaniec |sum_P lambda(P) N P^(-i tau)|^2 + |sum_P lambda(P^2) N P^(-2 i tau)|^2, L5 the
partial Euler product |prod_P (1 - lambda(P) z + z^2)^(-1)|^2, z = N P^(-1/2 - i tau), over the ten primes, L6 its inverse (the
mollifier), L7 and L8 the same without (2); and the plain P1, P2, P4 (no phase) as controls against icosian_amplified.json.
Bound for every sum of squares: SDP (cvxopt) for the least spread over C_plain, C_lift >= 0 (16 x 16) of
<C_plain, M_x^plain> + <C_lift, M_x^lift>, per level and for the average sum_l D_B(l, x)/h_l, against D_K, D_two (primes other than
(2) removed), D_arch.
Prediction from the level limit (independent angles at different primes, odd moments of lambda(P) zero under each local Plancherel
law): the cross terms with different odd parts die with the level, so the floor tends to the plain one, 1.282 (7 windows, r1).
Run (repository root): sage -python intake/raw/plans_2026-11-21/amplified_weights/scratch/lift_amplifier.py
"""
import os, sys, json, time, importlib.util
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
from multiprocessing import Pool
from scipy.interpolate import CubicSpline

spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
HERE = os.path.dirname(os.path.abspath(__file__))
XS_B = [2.0, 2.5, 3.0, 4.0, 5.0, 7.0, 11.0]
XS_D = sorted(set(float(v) for v in np.round(np.geomspace(2.0, 11.0, 25), 6)) | set(XS_B))
T1 = 3000.0
LQ = np.log(4.0)
H = 0.05
MTH = 4097
NP = 14
TH = np.linspace(0.0, np.pi, MTH)
NORM = {'2': 4, '3': 9, '11a': 11, '11b': 11, '19a': 19, '19b': 19, '29a': 29, '29b': 29, '31a': 31, '31b': 31}
KMAX = int(T1 * LQ / (2 * np.pi)) + 2
KS = np.arange(-KMAX, KMAX + 1)


def chi5(n):
    return {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}[n % 5]


def lamK(n):
    return be.vonmangoldt(n) * (1 + chi5(n))


def ideals(nmax):
    out = {'1': (1, {})}
    for name in NORM:
        new = {}
        for k, (nn, ex) in out.items():
            q, e = NORM[name], 1
            while nn * q ** e <= nmax:
                ex2 = dict(ex); ex2[name] = e
                new[(k + '*' if k != '1' else '') + f"{name}^{e}"] = (nn * q ** e, ex2)
                e += 1
        out.update(new)
    return out


IDS = ideals(64)
INAMES = list(IDS)
INORM = np.array([IDS[k][0] for k in INAMES], dtype=float)
ODD = [tuple(sorted((p, e) for p, e in IDS[k][1].items() if p != '2')) for k in INAMES]
LOGR = np.abs(np.log(INORM[:, None] / INORM[None, :]))
ELL = np.unique(np.round(LOGR, 12))
IDX = np.searchsorted(ELL, np.round(LOGR, 12))
SMALL = [i for i, k in enumerate(INAMES) if IDS[k][0] <= 31]


def rw(a, which):
    if which == 0:
        return np.ones_like(a)
    return np.maximum(2 * np.log(np.maximum(a, 1e-300) / (2 * np.pi)) + np.log(5.0), 0) / (2 * np.pi)


def window(x):
    L = np.log(x) / 2
    wn, wt = be.nodes(L)
    gv = be.qbump(wn, L)
    taus, tw = be.tau_grid(T1)
    f2 = be.cos_transform(gv, wn, wt, taus) ** 2 * tw
    kK = 2 * be.archK(taus) + np.log(5.0)
    s2 = np.sin(taus * LQ) ** 2; c2 = np.cos(taus * LQ) ** 2
    arch = (1 / np.pi) * np.sum(f2 * 16 * s2 * kK)
    two = 0.0; other = 0.0
    for n in range(2, int(16 * x) + 1):
        lk = lamK(n)
        if not lk:
            continue
        cn = np.cos(taus * np.log(n))
        term = 16 * c2 * cn * (2 / np.pi) * lk / np.sqrt(n)
        if n <= int(x):
            term = term - 16 * cn * (2 / np.pi) * lk / np.sqrt(n)
        val = float(np.sum(f2 * term))
        m = n
        while m % 4 == 0:
            m //= 4
        if m == 1:
            two += val
        else:
            other += val
    tu = np.arange(0.0, T1 + 1.0, H)
    g2u = be.cos_transform(gv, wn, wt, tu) ** 2
    spl = CubicSpline(tu, g2u)
    Om_c = np.cos(np.outer(2 * np.pi * KS / LQ, ELL)); Om_s = np.sin(np.outer(2 * np.pi * KS / LQ, ELL))
    F = np.zeros((2, MTH, len(ELL)))
    for s in (1, -1):
        fr = (s * TH[:, None] + 2 * np.pi * KS[None, :]) / LQ
        a = np.abs(fr)
        g2 = np.where(a <= T1, spl(np.minimum(a, T1)), 0.0)
        ph = np.outer(s * TH, ELL) / LQ
        for which in (0, 1):
            phi = g2 * rw(a, which)
            Sc, Ss = phi @ Om_c, phi @ Om_s
            F[which] += np.cos(ph) * Sc - np.sin(ph) * Ss
    # Poisson control for r0 at four frequencies
    lw = 2 * L
    def acorr(u):
        u = abs(u)
        return be.autocorr_direct(be.qbump, L, u) if u < lw else 0.0
    prel = 0.0
    for j in sorted(set([0, 1, len(ELL) // 2, len(ELL) - 1])):
        l = ELL[j]
        ms = [m for m in range(0, 64) if m * LQ - l < lw]
        b = np.array([(acorr(m * LQ - l) + acorr(m * LQ + l)) / 2 for m in ms])
        Fp = 2 * LQ * (b[0] + 2 * sum(b[i] * np.cos(ms[i] * TH) for i in range(1, len(ms))))
        prel = max(prel, float(np.max(np.abs(F[0][:, j] - Fp)) / max(np.max(np.abs(F[0][:, 0])), 1e-300)))
    return dict(x=x, D=float(arch + two + other), arch=float(arch), two=float(two), other=float(other), F=F, g2u=g2u, poisson=prel)


def lam_primes(a):
    return {p: np.asarray(a[p]) / np.sqrt(NORM[p]) for p in NORM}


def lambdas(lp):
    one = np.ones_like(lp['2'])
    pp = {}
    for name in NORM:
        x = lp[name]
        prev, cur = one, x
        pp[(name, 1)] = x
        for k in range(2, 8):
            prev, cur = cur, x * cur - prev
            pp[(name, k)] = cur
    out = []
    for key in INAMES:
        v = one
        for name, k in IDS[key][1].items():
            v = v * pp[(name, k)]
        out.append(v)
    return np.array(out).T          # forms x 16


DIRECT = ['L1d flat (direct)', 'L3 Iwaniec', 'L5 Euler product', 'L6 mollifier', 'L7 Euler prime to (2)', 'L8 mollifier prime to (2)']
WD = {}


def init_direct(levs, g2s):
    WD['levs'] = levs; WD['g2s'] = g2s


def direct_task(args):
    li, x = args
    lv = WD['levs'][li]
    lp = lam_primes(lv['a'])
    th = np.arccos(np.clip(np.asarray(lv['a']['2']) / 4.0, -1, 1))
    base = 16 - np.asarray(lv['a']['2']) ** 2
    lam = lambdas(lp)
    spl = CubicSpline(np.arange(0.0, T1 + 1.0, H), WD['g2s'][x])
    out = {k: np.zeros(2) for k in DIRECT}
    for s in (1, -1):
        tau = (s * th[:, None] + 2 * np.pi * KS[None, :]) / LQ          # forms x lifts
        a = np.abs(tau)
        g2 = np.where(a <= T1, spl(np.minimum(a, T1)), 0.0)
        phis = [g2 * rw(a, 0), g2 * rw(a, 1)]
        u = {p: np.exp(-1j * tau * np.log(NORM[p])) for p in NORM}
        Wd = {}
        A = sum(lam[:, i][:, None] * np.exp(-1j * tau * np.log(INORM[i])) for i in SMALL)
        Wd['L1d flat (direct)'] = np.abs(A) ** 2
        Wd['L3 Iwaniec'] = np.abs(sum(lp[p][:, None] * u[p] for p in NORM)) ** 2 + \
            np.abs(sum((lp[p] ** 2 - 1)[:, None] * u[p] ** 2 for p in NORM)) ** 2
        loc = {p: np.abs(1 - lp[p][:, None] * u[p] / np.sqrt(NORM[p]) + u[p] ** 2 / NORM[p]) ** 2 for p in NORM}
        e_all = np.prod([loc[p] for p in NORM], axis=0)
        e_odd = np.prod([loc[p] for p in NORM if p != '2'], axis=0)
        Wd['L5 Euler product'] = 1 / e_all; Wd['L6 mollifier'] = e_all
        Wd['L7 Euler prime to (2)'] = 1 / e_odd; Wd['L8 mollifier prime to (2)'] = e_odd
        for k in DIRECT:
            for r in (0, 1):
                out[k][r] += float(np.sum(base[:, None] * phis[r] * Wd[k]))
    return dict(li=li, x=x, out={k: v.tolist() for k, v in out.items()})


def spread(R):
    R = np.asarray(R)
    return float(R.max() / R.min()) if R.min() > 0 else float('inf')


def sdp_floor(blocks, tgt, tr_bound=1e4):
    """least s with C_b >= 0, 1 <= sum_b <C_b, M_b,x>/tgt_x <= s (cvxopt)."""
    from cvxopt import matrix as cm, solvers
    solvers.options['show_progress'] = False
    solvers.options['abstol'] = 1e-9; solvers.options['reltol'] = 1e-9; solvers.options['feastol'] = 1e-9
    nw = len(tgt)
    vars_, cols = [], []
    for b, Ms in enumerate(blocks):
        Mt = Ms / tgt[:, None, None]
        d = np.sqrt(np.abs(np.mean(np.diagonal(Mt, axis1=1, axis2=2), axis=0))); d[d <= 0] = 1.0
        Mt = Mt / d[None, :, None] / d[None, None, :]
        n = Mt.shape[1]
        for i in range(n):
            for j in range(i, n):
                vars_.append((b, i, j)); cols.append(Mt[:, i, j] * (1.0 if i == j else 2.0))
    nv = len(vars_) + 1
    A = np.array(cols).T
    tr = np.array([1.0 if i == j else 0.0 for (_, i, j) in vars_])
    Gl = np.vstack([np.hstack([-A, np.zeros((nw, 1))]), np.hstack([A, -np.ones((nw, 1))]), np.append(tr, 0.0)[None, :]])
    hl = np.concatenate([-np.ones(nw), np.zeros(nw), [tr_bound]])
    Gs, hs = [], []
    for b, Ms in enumerate(blocks):
        n = Ms.shape[1]
        G = np.zeros((n * n, nv))
        for v, (bb, i, j) in enumerate(vars_):
            if bb == b:
                G[i + j * n, v] = -1.0; G[j + i * n, v] = -1.0
        Gs.append(cm(G)); hs.append(cm(np.zeros((n, n))))
    c = np.zeros(nv); c[-1] = 1.0
    sol = solvers.sdp(cm(c), Gl=cm(Gl), hl=cm(hl), Gs=Gs, hs=hs)
    if sol['x'] is None:
        return sol['status'], float('nan')
    return sol['status'], float(sol['x'][nv - 1])


if __name__ == '__main__':
    t0 = time.time()
    levs = json.load(open(os.path.join(HERE, 'icosian_hecke.json')))
    for lv in levs:
        lv['a'] = {n: np.array(v) for n, v in lv['a'].items()}
    LEVELS = [lv['l'] for lv in levs]
    print(f"{len(INAMES)} ideals of norm <= 64: {', '.join(INAMES)}; {len(ELL)} frequencies log(N n/N m); "
          f"lifts |tau| <= {T1:g}, {2 * len(KS)} per form", flush=True)
    with Pool(NP) as pool:
        wins = pool.map(window, XS_D, chunksize=1)
    W = {w['x']: w for w in wins}
    ref = json.load(open(os.path.join(HERE, 'icosian_amplified.json')))
    print(f"{len(XS_D)} windows, {time.time() - t0:.0f} s; Poisson control (r0, four frequencies) {max(w['poisson'] for w in wins):.1e}; "
          f"D_K against icosian_amplified.json {max(abs(W[x]['D'] - ref['windows'][str(x)]['D']) / ref['windows'][str(x)]['D'] for x in XS_D):.1e}",
          flush=True)
    Dz = np.array([W[x]['D'] for x in XS_D]); ib = [XS_D.index(x) for x in XS_B]
    # quadratic forms per level
    Mlift, Mplain, cross = {}, {}, {}
    i11 = XS_D.index(11.0)
    for li, lv in enumerate(levs):
        a2 = lv['a']['2']
        th = np.arccos(np.clip(a2 / 4.0, -1, 1)); base = 16 - a2 ** 2
        lam = lambdas(lam_primes(lv['a']))
        for r in (0, 1):
            ML = np.zeros((len(XS_D), len(INAMES), len(INAMES))); MP = np.zeros_like(ML)
            for xi, x in enumerate(XS_D):
                Fv = CubicSpline(TH, W[x]['F'][r], axis=0)(th)          # forms x frequencies
                P = Fv[:, IDX]                                          # forms x 16 x 16
                ML[xi] = np.einsum('f,fi,fj,fij->ij', base, lam, lam, P)
                MP[xi] = np.einsum('f,fi,fj,f->ij', base, lam, lam, Fv[:, 0])
            Mlift[(li, r)] = ML; Mplain[(li, r)] = MP
        M = Mlift[(li, 1)][i11]
        d = np.sqrt(np.diag(M))
        cross[li] = max(abs(M[i, j]) / (d[i] * d[j]) for i in range(len(INAMES)) for j in range(len(INAMES)) if ODD[i] != ODD[j])
    # control: the plain quadratic forms against icosian_amplified.json, and r0/r1 equal weights against icosian_latch
    cA = {'P1 flat': np.array([1.0 if i in SMALL else 0.0 for i in range(len(INAMES))])}
    cA['P2 Lambda_K/sqrt N'] = np.array([np.log(NORM[list(IDS[k][1])[0]]) / np.sqrt(IDS[k][0]) if (i in SMALL and len(IDS[k][1]) == 1) else 0.0
                                          for i, k in enumerate(INAMES)])
    cA['P4 centre'] = np.array([1 / np.sqrt(INORM[i]) if i in SMALL else 0.0 for i in range(len(INAMES))])
    refmap = {'P1 flat': 'A1 flat N<=31', 'P2 Lambda_K/sqrt N': 'A2 Lambda_K/sqrt N', 'P4 centre': 'A4 centre N^-1/2'}
    ctl = 0.0
    for name, c in cA.items():
        for r in (0, 1):
            for li in range(len(levs)):
                v = np.einsum('i,xij,j->x', c, Mplain[(li, r)], c)
                ctl = max(ctl, abs(spread(v[ib] / Dz[ib]) - ref['per_level'][f"{refmap[name]} r{r}"][li]))
    print(f"control: plain amplifiers from the quadratic forms against icosian_amplified.json per-level spreads, max abs diff {ctl:.1e}",
          flush=True)
    print("largest relative cross term between ideals with different odd parts (x = 11, r1), per level: " +
          " ".join(f"{LEVELS[li]}:{cross[li]:.3f}" for li in range(len(levs))), flush=True)
    # named lift-height amplifiers
    named = {'L1 flat': cA['P1 flat'], 'L2 Lambda_K/sqrt N': cA['P2 Lambda_K/sqrt N'], 'L4 centre (partial L)': cA['P4 centre']}
    rows = {}
    for name, c in named.items():
        for r in (0, 1):
            vals = [np.einsum('i,xij,j->x', c, Mlift[(li, r)], c) for li in range(len(levs))]
            rows[(name, r)] = vals
    with Pool(NP, initializer=init_direct, initargs=(levs, {x: W[x]['g2u'] for x in XS_D})) as pool:
        dres = pool.map(direct_task, [(li, x) for li in range(len(levs)) for x in XS_D], chunksize=1)
    for k in DIRECT:
        for r in (0, 1):
            vals = []
            for li in range(len(levs)):
                d = {q['x']: q['out'][k][r] for q in dres if q['li'] == li}
                vals.append(np.array([d[x] for x in XS_D]))
            rows[(k, r)] = vals
    dctl = max(float(np.max(np.abs(rows[('L1d flat (direct)', r)][li] - rows[('L1 flat', r)][li]) / np.abs(rows[('L1 flat', r)][li])))
               for r in (0, 1) for li in range(len(levs)))
    print(f"control: L1 by the quadratic form against L1 lift by lift, max rel {dctl:.1e}; {time.time() - t0:.0f} s", flush=True)
    H_ = [lv['h'] - 1 for lv in levs]
    out = dict(ideals=INAMES, frequencies=ELL.tolist(), cross=[cross[li] for li in range(len(levs))], per_level={}, average={}, sdp={},
               controls=dict(poisson=max(w['poisson'] for w in wins), plain_vs_ref=ctl, direct_vs_quadratic=dctl))
    print(f"\nspread of D_B/D_K over the 7 windows (levels {' '.join(map(str, LEVELS))} | average sum_l D_B/h_l | the same, "
          f"{len(XS_D)} windows):", flush=True)
    for (name, r), vals in rows.items():
        sp = [spread(v[ib] / Dz[ib]) for v in vals]
        avg = sum(v / h for v, h in zip(vals, H_)) / Dz
        out['per_level'][f"{name} r{r}"] = sp
        out['average'][f"{name} r{r}"] = dict(spread_7=spread(avg[ib]), spread_dense=spread(avg), R7=(avg[ib] / avg[ib].mean()).tolist())
        print(f"  {name:27s} r{r}: " + " ".join(f"{v:6.3f}" for v in sp) + f" | {spread(avg[ib]):6.3f} | {spread(avg):6.3f}", flush=True)
    # SDP floors
    targets = {'D_K': Dz, 'D_two': np.array([W[x]['arch'] + W[x]['two'] for x in XS_D]), 'D_arch': np.array([W[x]['arch'] for x in XS_D])}
    print("\nleast spread over every sum of squares, plain and at the lift's height, on the 16 ideals (SDP):", flush=True)
    print("  per level, r1, 7 windows, against D_K (plain only | lift-height only | both):", flush=True)
    for li in range(len(levs)):
        res = []
        for blocks in ([Mplain[(li, 1)][ib]], [Mlift[(li, 1)][ib]], [Mplain[(li, 1)][ib], Mlift[(li, 1)][ib]]):
            st, s = sdp_floor(blocks, Dz[ib]); res.append((st, s))
        out['sdp'][f"level {LEVELS[li]} r1 D_K 7"] = [s for _, s in res]
        print(f"    level {LEVELS[li]:4d} h {H_[li] + 1:5d}: " + " | ".join(f"{s:.4f} ({st})" for st, s in res), flush=True)
    avgP = {r: sum(Mplain[(li, r)] / H_[li] for li in range(len(levs))) for r in (0, 1)}
    avgL = {r: sum(Mlift[(li, r)] / H_[li] for li in range(len(levs))) for r in (0, 1)}
    print("  average over the levels (plain only | lift-height only | both):", flush=True)
    for r in (0, 1):
        for tname, tgt in targets.items():
            for wname, sel in (('7 windows', ib), (f'{len(XS_D)} windows', list(range(len(XS_D))))):
                if np.any(tgt[sel] <= 0):
                    print(f"    r{r} {tname:6s} {wname}: target not positive", flush=True)
                    continue
                res = [sdp_floor(bl, tgt[sel]) for bl in ([avgP[r][sel]], [avgL[r][sel]], [avgP[r][sel], avgL[r][sel]])]
                out['sdp'][f"average r{r} {tname} {wname}"] = [s for _, s in res]
                print(f"    r{r} {tname:6s} {wname:10s}: " + " | ".join(f"{s:.4f} ({st})" for st, s in res), flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'lift_amplifier.json'), 'w'), indent=1)
    print(f"elapsed {time.time() - t0:.0f} s")
