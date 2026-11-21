"""Quick test (not a receipt): amplified (squared) weights on Brandt forms against zeta's Hecke-2 deficit.
Tom, 2026-11-21: "The amplified weights are the next thing to test: each form weighted by a square, w_f = |sum c_n lambda_f(n)|^2,
which keeps every term nonnegative. ... Squared weights averaged over levels can put zeta's prime terms back in, which is what the
frozen shape says is missing."
Setup verbatim from latch_battery/scratch/battery.py (read end to end): q = 2, L = log 2, qbump windows of half-width log(x)/2,
  D_zeta(x) = (1/pi) int 8 sin^2(tau L) ghat^2 k - 2 (1/pi) int ghat^2 [8 comb_x - 8 cos^2(tau L) comb_4x],
  D_B(p, x) = sum_f w_f (8 - t2_f^2) sum over the lifts tau = (+-theta_f + 2 pi k)/L, |tau| <= T1, of r(tau) ghat_x(tau)^2,
r0 = 1 (battery W0) or r1 = max(log(|tau|/2 pi), 0)/(2 pi) (battery W1, the smooth zero density). Score: the spread max/min
over the windows of D_B/D_zeta (one scale per level is allowed; 1 = the latch's input met on these windows).
Amplifiers, lambda_f(n) = a_f(n)/sqrt n from the Brandt Hecke matrices at the primes l <= 31 (one eigenbasis, photon removed):
  A0 w = 1; A1 c_n = 1, n <= 31; A2 c_n = Lambda(n)/sqrt n, 2 <= n <= 31 (zeta's prime coefficients);
  A3 Iwaniec (sum_{l<=31} lambda(l))^2 + (sum_{l<=31} lambda(l^2))^2; A4 c_n = n^{-1/2}, n <= 31 (the centre);
  A5 c_n = 1, odd n <= 31; A6 c_n = 1, n in {1, 2, 4, 8, 16}.
Level average: sum_p D_B(p, x)/sum_f w_f(p) over every prime level 101 <= p <= 2003.
Bound for every weighting: a form's term depends on the form only through theta_f (its Hecke-2 angle), so every choice of
nonnegative weights on forms, at any levels and averaged over any levels, gives D_B(x) = int 8 sin^2(theta) G_x(theta) dnu(theta)
for a positive measure nu on [0, pi]. LP: the least spread over every such nu (theta grid), against D_zeta, against D_zeta with
the terms of the odd prime powers removed (D_two), and against the archimedean part alone (D_arch).
Prediction from the structure: amplifiers in odd n only leave theta_2's limiting law (the 2-adic Plancherel measure) unchanged,
so A5 freezes at A0's spread; no nu reaches spread 1 against D_zeta, because the odd primes' terms are not in the cone.
Run (repository root): sage -python intake/raw/plans_2026-11-21/amplified_weights/scratch/amplified.py
"""
import os, sys, json, time, importlib.util
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
from multiprocessing import Pool
from scipy.interpolate import CubicSpline
from scipy.optimize import linprog

spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
HERE = os.path.dirname(os.path.abspath(__file__))
XS_B = [2.0, 2.5, 3.0, 4.0, 5.0, 7.0, 11.0, 17.0]
XS_D = sorted(set(float(v) for v in np.round(np.geomspace(2.0, 17.0, 31), 6)) | set(XS_B))
LEVELS_B = [101, 263, 503, 1009, 2003]
T1 = 3000.0
L2 = np.log(2.0)
H = 0.02            # uniform tau spacing for the spline of ghat^2 (band-limited to 2 log(x)/2 <= 2.84)
MTH = 4097          # theta grid on [0, pi]
NAMP = 31
NP = 14


def primes_upto(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = False
    return [int(i) for i in np.nonzero(s)[0]]


ELLS = primes_upto(NAMP)
LEVELS_AVG = [p for p in primes_upto(2003) if p >= 101]
TH = np.linspace(0.0, np.pi, MTH)


def lift_sums(theta, spl, which):
    """sum over s = +-1 and k of r(tau) ghat^2(tau), tau = (s theta + 2 pi k)/L, |tau| <= T1."""
    K = int(T1 * L2 / (2 * np.pi)) + 2
    ks = np.arange(-K, K + 1)
    out = np.zeros(len(theta))
    for s in (1, -1):
        fr = ((s * theta)[:, None] + 2 * np.pi * ks[None, :]) / L2
        a = np.abs(fr)
        m = a <= T1
        g2 = np.where(m, spl(np.minimum(a, T1)), 0.0)
        if which == 1:
            g2 = g2 * np.maximum(np.log(np.maximum(a, 1e-300) / (2 * np.pi)), 0) / (2 * np.pi)
        out += g2.sum(axis=1)
    return out


def window(x):
    L = np.log(x) / 2
    wn, wt = be.nodes(L)
    gv = be.qbump(wn, L)
    taus, tw = be.tau_grid(T1)
    f2 = be.cos_transform(gv, wn, wt, taus) ** 2 * tw
    k = be.archK(taus)
    s2 = np.sin(taus * L2) ** 2; c2 = np.cos(taus * L2) ** 2
    arch = (1 / np.pi) * np.sum(f2 * 8 * s2 * k)
    prime_odd = 0.0; prime_two = 0.0
    for n in range(2, int(4 * x) + 1):
        lam = be.vonmangoldt(n)
        if not lam:
            continue
        cn = np.cos(taus * np.log(n))
        term = 8 * c2 * cn * (2 / np.pi) * lam / np.sqrt(n)
        if n <= int(x):
            term = term - 8 * cn * (2 / np.pi) * lam / np.sqrt(n)
        val = float(np.sum(f2 * term))
        if (n & (n - 1)) == 0:
            prime_two += val
        else:
            prime_odd += val
    D = arch + prime_two + prime_odd
    tu = np.arange(0.0, T1 + 1.0, H)
    gu = be.cos_transform(gv, wn, wt, tu)
    spl = CubicSpline(tu, gu ** 2)
    G0 = lift_sums(TH, spl, 0); G1 = lift_sums(TH, spl, 1)
    # control: Poisson, sum_{s, k} ghat^2((s theta + 2 pi k)/L) = 2 L [a(0) + 2 sum_{m >= 1} a(m L) cos(m theta)], a = g * g
    ms = [m for m in range(0, 64) if m * L2 < 2 * L]
    am = np.array([be.autocorr_direct(be.qbump, L, m * L2) for m in ms])
    G0p = 2 * L2 * (am[0] + 2 * sum(am[i] * np.cos(ms[i] * TH) for i in range(1, len(ms))))
    poisson_rel = float(np.max(np.abs(G0 - G0p)) / np.max(np.abs(G0p)))
    return dict(x=x, D=float(D), arch=float(arch), two=float(prime_two), odd=float(prime_odd), G0=G0.tolist(), G1=G1.tolist(),
                poisson_rel=poisson_rel, n_autocorr=len(ms))


def lambdas(a, n_max):
    """normalised lambda(n), n <= n_max, from a(l) at the primes: lambda(l^(k+1)) = lambda(l) lambda(l^k) - lambda(l^(k-1)),
    and multiplicativity."""
    one = np.ones_like(a[2])
    pp = {1: one}
    for l in a:
        x = a[l] / np.sqrt(l)
        prev, cur, q = one, x, l
        pp[q] = cur
        while q * l <= n_max:
            prev, cur, q = cur, x * cur - prev, q * l
            pp[q] = cur
    out = {}
    for n in range(1, n_max + 1):
        m, v = n, one
        for l in a:
            q = 1
            while m % l == 0:
                m //= l; q *= l
            if q > 1:
                v = v * pp[q]
        assert m == 1
        out[n] = v
    return out


def level(p):
    from sage.all import BrandtModule
    M = BrandtModule(p)
    mats = {l: np.array(M.hecke_matrix(l).numpy(dtype=float)) for l in ELLS}
    rng = np.random.default_rng(p)
    C = sum(rng.standard_normal() * mats[l] / np.sqrt(l) for l in ELLS)
    ev, V = np.linalg.eig(C)
    Vi = np.linalg.inv(V)
    a, off, im = {}, 0.0, 0.0
    for l in ELLS:
        D = Vi @ mats[l] @ V
        d = np.diag(D)
        off = max(off, float(np.max(np.abs(D - np.diag(d)))) / (2 * np.sqrt(l)))
        im = max(im, float(np.max(np.abs(d.imag))))
        a[l] = d.real
    iph = int(np.argmin(np.abs(a[2] - 3) + np.abs(a[3] - 4) + np.abs(a[5] - 6)))
    photon_err = max(abs(a[l][iph] - (l + 1)) for l in ELLS)
    keep = [i for i in range(len(a[2])) if i != iph]
    a = {l: a[l][keep] for l in ELLS}
    ram = max(float(np.max(np.abs(a[l]))) / (2 * np.sqrt(l)) for l in ELLS)
    return dict(p=p, dim=len(keep), a={l: a[l].tolist() for l in ELLS}, offdiag=off, imag=im, photon_err=float(photon_err),
                ramanujan_max=ram)


def vm(n):
    return be.vonmangoldt(n)


def amp_weights(lam):
    W = {}
    one = lam[1]
    W['A0 w = 1'] = np.ones_like(one)
    W['A1 flat n<=31'] = sum(lam[n] for n in range(1, NAMP + 1)) ** 2
    W['A2 Lambda(n)/sqrt n'] = sum(vm(n) / np.sqrt(n) * lam[n] for n in range(2, NAMP + 1)) ** 2
    W['A3 Iwaniec'] = sum(lam[l] for l in ELLS) ** 2 + sum(lam[l] ** 2 - 1 for l in ELLS) ** 2
    W['A4 centre n^-1/2'] = sum(lam[n] / np.sqrt(n) for n in range(1, NAMP + 1)) ** 2
    W['A5 odd n<=31'] = sum(lam[n] for n in range(1, NAMP + 1, 2)) ** 2
    W['A6 n=1,2,4,8,16'] = sum(lam[n] for n in (1, 2, 4, 8, 16)) ** 2
    return W


AMP_NAMES = ['A0 w = 1', 'A1 flat n<=31', 'A2 Lambda(n)/sqrt n', 'A3 Iwaniec', 'A4 centre n^-1/2', 'A5 odd n<=31',
             'A6 n=1,2,4,8,16']


def spread(R):
    R = np.asarray(R)
    return float(R.max() / R.min()) if R.min() > 0 else float('inf')


def lp_floor(cols):
    """least s with nu >= 0, 1 <= cols @ nu <= s (rows: windows, columns: atoms, entries D_B-atom / target)."""
    nw, na = cols.shape
    scale = cols.max(axis=0); scale[scale <= 0] = 1.0
    A = cols / scale
    c = np.zeros(na + 1); c[-1] = 1.0
    A_ub = np.vstack([np.hstack([-A, np.zeros((nw, 1))]), np.hstack([A, -np.ones((nw, 1))])])
    b_ub = np.concatenate([-np.ones(nw), np.zeros(nw)])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * (na + 1), method='highs')
    if res.status != 0:
        return float('nan'), None
    nu = res.x[:-1] / scale
    return float(res.x[-1]), nu


if __name__ == '__main__':
    t0 = time.time()
    with Pool(NP) as pool:
        wins = pool.map(window, XS_D, chunksize=1)
    W = {w['x']: w for w in wins}
    print(f"{len(XS_D)} windows, {time.time() - t0:.0f} s; Poisson control max rel {max(w['poisson_rel'] for w in wins):.1e}", flush=True)
    bat = json.load(open(os.path.join('intake', 'raw', 'plans_2026-11-20', 'latch_battery', 'scratch', 'battery.json')))
    print("D_zeta against battery.json: max rel " +
          f"{max(abs(W[x]['D'] - bat['windows'][str(x)]) / bat['windows'][str(x)] for x in XS_B):.1e}", flush=True)
    print("windows x, D_zeta, arch, two-power primes, odd primes:", flush=True)
    for x in XS_B:
        w = W[x]
        print(f"  x {x:5.2f}  D {w['D']:11.5g}  arch {w['arch']:11.5g}  two {w['two']:11.5g}  odd {w['odd']:11.5g}", flush=True)
    with Pool(NP) as pool:
        levs = pool.map(level, LEVELS_AVG, chunksize=1)
    print(f"{len(levs)} levels 101..2003, {sum(l['dim'] for l in levs)} cusp forms, {time.time() - t0:.0f} s; "
          f"offdiag {max(l['offdiag'] for l in levs):.1e}, imag {max(l['imag'] for l in levs):.1e}, "
          f"photon {max(l['photon_err'] for l in levs):.1e}, max |a(l)|/2 sqrt l {max(l['ramanujan_max'] for l in levs):.6f}",
          flush=True)
    splines = {(x, r): CubicSpline(TH, np.array(W[x]['G0' if r == 0 else 'G1'])) for x in XS_D for r in (0, 1)}
    rows = {}
    per_level_B = {}
    avg_num = {}; avg_den = {}
    for lv in levs:
        a = {l: np.array(lv['a'][l]) for l in ELLS}
        th = np.arccos(np.clip(a[2] / (2 * np.sqrt(2.0)), -1, 1))
        base = 8 - a[2] ** 2
        lam = lambdas(a, NAMP)
        amps = amp_weights(lam)
        for name, w in amps.items():
            for r in (0, 1):
                vals = np.array([np.sum(w * base * splines[(x, r)](th)) for x in XS_D])
                key = (name, r)
                avg_num[key] = avg_num.get(key, 0) + vals / np.sum(w)
                if lv['p'] in LEVELS_B:
                    per_level_B[(name, r, lv['p'])] = vals
    # control: battery's W0 and W1 at its five levels
    ib = [XS_D.index(x) for x in XS_B]
    ctl = 0.0
    for p in LEVELS_B:
        for r, k in ((0, 'W0'), (1, 'W1')):
            mine = per_level_B[('A0 w = 1', r, p)][ib] / np.array([W[x]['D'] for x in XS_B])
            ctl = max(ctl, float(np.max(np.abs(mine - np.array(bat['results'][k][str(p)]['R'])) / np.array(bat['results'][k][str(p)]['R']))))
    print(f"control: A0 against battery W0/W1 at its five levels, max rel {ctl:.1e}", flush=True)
    Dz = np.array([W[x]['D'] for x in XS_D])
    out = dict(windows={str(x): {k: W[x][k] for k in ('D', 'arch', 'two', 'odd')} for x in XS_D}, per_level={}, average={}, lp={})
    print(f"\nspread of D_B/D_zeta over the battery's 8 windows (per level 101 263 503 1009 2003 | average over {len(levs)} "
          f"levels | the same average, {len(XS_D)} windows):", flush=True)
    for name in AMP_NAMES:
        for r in (0, 1):
            sp = [spread(per_level_B[(name, r, p)][ib] / Dz[ib]) for p in LEVELS_B]
            avgR = avg_num[(name, r)] / Dz
            sa, sd = spread(avgR[ib]), spread(avgR)
            out['per_level'][f"{name} r{r}"] = sp
            out['average'][f"{name} r{r}"] = dict(spread_8=sa, spread_dense=sd, R8=(avgR[ib] / avgR[ib].mean()).tolist())
            print(f"  {name:22s} r{r}: " + " ".join(f"{v:6.3f}" for v in sp) + f" | {sa:6.3f} | {sd:6.3f}", flush=True)
    print("\nper window, average over levels, normalised to its mean (battery's 8 windows):", flush=True)
    for name in out['average']:
        print(f"  {name:25s} " + " ".join(f"{v:6.3f}" for v in out['average'][name]['R8']), flush=True)
    # LP over every positive measure on theta (covers every weighting of forms at any levels)
    print("\nleast spread over every positive measure nu on theta_2 (LP on a 4097-point grid):", flush=True)
    sin2 = 8 * np.sin(TH) ** 2
    for r in (0, 1):
        for tname, tk in (('D_zeta', None), ('D_two (odd primes removed)', 'odd'), ('D_arch (smooth part)', 'arch')):
            for wname, xs in (('8 windows', XS_B), (f'{len(XS_D)} windows', XS_D)):
                tgt = np.array([W[x]['D'] if tk is None else (W[x]['D'] - W[x]['odd'] if tk == 'odd' else W[x]['arch']) for x in xs])
                if np.any(tgt <= 0):
                    print(f"  r{r} {tname:28s} {wname}: target not positive at x = {[x for x, t in zip(xs, tgt) if t <= 0]}", flush=True)
                    continue
                cols = np.array([sin2 * np.array(W[x]['G0' if r == 0 else 'G1']) for x in xs]) / tgt[:, None]
                s, nu = lp_floor(cols)
                atoms = TH[nu > 1e-12 * nu.max()] if nu is not None else []
                out['lp'][f"r{r} {tname} {wname}"] = dict(floor=s, atoms=[float(v) for v in atoms])
                print(f"  r{r} {tname:28s} {wname}: floor {s:.4f}, atoms at theta/pi = " +
                      " ".join(f"{v / np.pi:.3f}" for v in atoms[:12]), flush=True)
    # LP over the forms of the largest level only (any nonnegative weights there)
    lv = next(l for l in levs if l['p'] == 2003)
    th = np.arccos(np.clip(np.array(lv['a'][2]) / (2 * np.sqrt(2.0)), -1, 1))
    for r in (0, 1):
        cols = np.array([(8 - np.array(lv['a'][2]) ** 2) * splines[(x, r)](th) for x in XS_B]) / Dz[ib][:, None]
        s, _ = lp_floor(cols)
        out['lp'][f"r{r} D_zeta level 2003 forms 8 windows"] = dict(floor=s)
        print(f"  r{r} any weights on the 168 forms of level 2003, 8 windows: floor {s:.4f}", flush=True)
    out['controls'] = dict(poisson=max(w['poisson_rel'] for w in wins), battery_R=ctl,
                           offdiag=max(l['offdiag'] for l in levs), ramanujan_max=max(l['ramanujan_max'] for l in levs))
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'amplified.json'), 'w'), indent=1)
    print(f"elapsed {time.time() - t0:.0f} s")
