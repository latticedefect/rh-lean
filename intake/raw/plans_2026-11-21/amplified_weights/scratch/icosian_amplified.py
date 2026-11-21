"""Quick test (not a receipt): amplified (squared) weights on the icosian Brandt forms against zeta_K's deficit at (2), K = Q(sqrt5).
Tom, 2026-11-21: "The amplified weights are the next thing to test: each form weighted by a square, w_f = |sum c_n lambda_f(n)|^2,
which keeps every term nonnegative. ... Squared weights averaged over levels can put zeta's prime terms back in, which is what the
frozen shape says is missing"; "we've using the icosians".
Setup verbatim from plans_2026-11-20/icosian_latch/scratch/icosian_latch.py (read end to end): Eichler orders I cap pi I pi^-1 of the
icosian ring at the inert levels l = 47 ... 257 (compute/sage/icosian_167/ic_core.py, read end to end, imported unchanged; classes
by (2)-neighbours as there); Hecke prime q = (2), N(q) = 4, lifts (+-theta + 2 pi k)/log 4, t = 4 cos theta;
  D_K(x) = (1/pi) int ghat^2 16 sin^2(tau log 4) k_K - 2 (1/pi) int ghat^2 [16 comb_x - 16 cos^2(tau log 4) comb_16x],
  k_K = 2 (Re psi(1/4 + i tau/2) - log pi) + log 5, comb_y = sum_{n <= y} Lambda(n)(1 + chi_5(n)) n^{-1/2} cos(tau log n);
  D_B(l, x) = sum_cusp w_f (16 - t_f^2) sum over the lifts, |tau| <= T1, of r(tau) ghat_x(tau)^2,
  r0 = 1 (W0), r1 = max(2 log(|tau|/2 pi) + log 5, 0)/(2 pi) (W1, zeta_K's smooth zero density).
New here: the Brandt matrices at (3) (inert, norm 9) and at both primes above 11, 19, 29, 31 (generators from
compute/sage/icosian_167/run_brandt.sh), one orthonormal eigenbasis of the symmetrised matrices E^-1/2 B E^1/2, the photon
(a(P) = N P + 1) removed, lambda_f(n) = a_f(n)/sqrt(N n) on the ideals n of Z[phi] made of these primes (the Hecke relation
lambda(P^(k+1)) = lambda(P) lambda(P^k) - lambda(P^(k-1)), multiplicativity). (sqrt5) is not computed, so no ideal divisible by it.
Amplifiers (ideals n with N n <= 31 unless said): A0 w = 1; A1 c_n = 1; A2 c_n = Lambda_K(n)/sqrt(N n), n a prime power (zeta_K's
prime coefficients); A3 Iwaniec (sum_P lambda(P))^2 + (sum_P lambda(P^2))^2 over the ten primes; A4 c_n = N n^(-1/2); A5 c_n = 1 on n
prime to (2); A6 c_n = 1 on n = 1, (2), (4), (8).
Score: spread max/min over the windows of D_B/D_K, per level and for the average over levels sum_l D_B(l, x)/sum_f w_f(l).
Bound for every weighting: a form enters only through theta_f, its angle at (2), so every nonnegative weighting of forms at any levels,
averaged over any levels, gives D_B(x) = int 16 sin^2(theta) G_x(theta) dnu(theta), nu >= 0 on [0, pi]. LP: the least spread over every
such nu, against D_K, against D_K less the terms of the primes other than (2) (D_two), and against the archimedean part (D_arch).
Run (repository root): sage -python intake/raw/plans_2026-11-21/amplified_weights/scratch/icosian_amplified.py
"""
import os, sys, json, time, importlib.util
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np
from multiprocessing import Pool
from scipy.interpolate import CubicSpline
from scipy.optimize import linprog

ROOT = os.getcwd()
sys.path.insert(0, os.path.join(ROOT, 'compute', 'sage', 'icosian_167'))
spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
HERE = os.path.dirname(os.path.abspath(__file__))
LEVELS = [47, 67, 97, 127, 167, 227, 257]
XS_B = [2.0, 2.5, 3.0, 4.0, 5.0, 7.0, 11.0]
XS_D = sorted(set(float(v) for v in np.round(np.geomspace(2.0, 11.0, 25), 6)) | set(XS_B))
T1 = 3000.0
LQ = np.log(4.0)
TINV = 40
H = 0.05
MTH = 4097
NP = 14
TH = np.linspace(0.0, np.pi, MTH)
# (name, x, y, ell, inert): pi_P = x + y phi totally positive; norms 4, 9, 11, 11, 19, 19, 29, 29, 31, 31
PRIMES = [('2', 2, 0, 2, True), ('3', 3, 0, 3, True), ('11a', 3, 1, 11, False), ('11b', 4, -1, 11, False),
          ('19a', 4, 1, 19, False), ('19b', 5, -1, 19, False), ('29a', 5, 1, 29, False), ('29b', 6, -1, 29, False),
          ('31a', 5, 2, 31, False), ('31b', 7, -2, 31, False)]
NORM = {'2': 4, '3': 9, '11a': 11, '11b': 11, '19a': 19, '19b': 19, '29a': 29, '29b': 29, '31a': 31, '31b': 31}


def chi5(n):
    return {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}[n % 5]


def lamK(n):
    return be.vonmangoldt(n) * (1 + chi5(n))


def classes_at(l):
    """icosian_latch.build_and_B2 at level l: the Eichler order, its classes by (2)-neighbours (deterministic order), e_i."""
    from ic_core import (icosian_units, coords, hnf, is_order, Ideal, A, qi, qj, qk, intersect, is_sub, elt, invariant,
                         equivalent, left_order_units, PrimeData, neighbours)
    from sage.all import QQ, matrix
    MI = hnf(matrix(QQ, [coords(u) for u in icosian_units()]))
    r = int(l ** 0.5) + 1
    cands = sorted([(a, b, c, -b - c) for a in range(0, r) for b in range(-r, r + 1) for c in range(-r, r + 1)
                    if a * a + b * b + c * c + (b + c) ** 2 == l], key=lambda t: (-t[0], t))
    a, b, c, d = cands[0]
    pi = A(a) + b * qi + c * qj + d * qk
    assert pi.reduced_norm() == l
    pinv = pi ** -1
    Mconj = hnf(matrix(QQ, [coords(pi * elt(rr) * pinv) for rr in MI.rows()]))
    MO = intersect(MI, Mconj)
    assert is_order(MO) and is_sub(l * MI, MO)
    O = Ideal(MO, 1)
    P2 = PrimeData(O, 2, 2, True)
    classes, bucket, rows = [O], {}, []
    bucket.setdefault(invariant(O, TINV), []).append(0)
    i = 0
    while i < len(classes):
        row = {}
        for J in neighbours(classes[i], P2):
            inv = invariant(J, TINV)
            hit = next((cc for cc in bucket.get(inv, []) if equivalent(classes[cc], J)), None)
            if hit is None:
                classes.append(J); bucket.setdefault(inv, []).append(len(classes) - 1)
                hit = len(classes) - 1
            row[hit] = row.get(hit, 0) + 1
        rows.append(row)
        i += 1
    e = [left_order_units(I) // 2 for I in classes]
    mass_ok = sum(QQ(1) / x for x in e) == QQ(l * l + 1) / 60
    return O, classes, bucket, rows, e, bool(mass_ok)


def hecke_task(args):
    l, name, x, y, ell, inert = args
    from ic_core import PrimeData, neighbours, invariant, equivalent, K, phi
    from sage.all import QQ
    t0 = time.time()
    O, classes, bucket, rows2, e, mass_ok = classes_at(l)
    if name == '2':
        rows = rows2
    else:
        piP = QQ(x) + QQ(y) * phi
        assert all(s > 0 for s in K(piP).complex_embeddings())
        Pd = PrimeData(O, piP, ell, inert)
        assert Pd.norm == NORM[name]
        rows = []
        for I in classes:
            row = {}
            for J in neighbours(I, Pd):
                inv = invariant(J, TINV)
                hit = next((cc for cc in bucket.get(inv, []) if equivalent(classes[cc], J)), None)
                assert hit is not None, 'neighbour outside the closed class set'
                row[hit] = row.get(hit, 0) + 1
            rows.append(row)
    return dict(l=l, name=name, h=len(classes), e=e, mass_ok=mass_ok, rows=[sorted(r.items()) for r in rows],
                secs=time.time() - t0)


def lift_sums(theta, spl, which):
    K_ = int(T1 * LQ / (2 * np.pi)) + 2
    ks = np.arange(-K_, K_ + 1)
    out = np.zeros(len(theta))
    for s in (1, -1):
        fr = ((s * theta)[:, None] + 2 * np.pi * ks[None, :]) / LQ
        a = np.abs(fr)
        g2 = np.where(a <= T1, spl(np.minimum(a, T1)), 0.0)
        if which == 1:
            g2 = g2 * np.maximum(2 * np.log(np.maximum(a, 1e-300) / (2 * np.pi)) + np.log(5.0), 0) / (2 * np.pi)
        out += g2.sum(axis=1)
    return out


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
            two += val          # n = 4^j: the ideal (2)^j
        else:
            other += val
    D = arch + two + other
    tu = np.arange(0.0, T1 + 1.0, H)
    spl = CubicSpline(tu, be.cos_transform(gv, wn, wt, tu) ** 2)
    G0 = lift_sums(TH, spl, 0); G1 = lift_sums(TH, spl, 1)
    ms = [m for m in range(0, 64) if m * LQ < 2 * L]
    am = np.array([be.autocorr_direct(be.qbump, L, m * LQ) for m in ms])
    G0p = 2 * LQ * (am[0] + 2 * sum(am[i] * np.cos(ms[i] * TH) for i in range(1, len(ms))))
    return dict(x=x, D=float(D), arch=float(arch), two=float(two), other=float(other), G0=G0.tolist(), G1=G1.tolist(),
                poisson_rel=float(np.max(np.abs(G0 - G0p)) / np.max(np.abs(G0p))), moments=len(ms))


def ideals(nmax):
    """ideals of Z[phi] made of the ten primes, norm <= nmax: dict name -> (norm, {prime: exponent})."""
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


def lambdas(a, ids):
    """lambda_f(n) for the ideals n in ids, from a_f(P) at the ten primes."""
    one = np.ones_like(a['2'])
    pp = {}
    for name in NORM:
        x = a[name] / np.sqrt(NORM[name])
        prev, cur = one, x
        pp[(name, 1)] = x
        for k in range(2, 8):
            prev, cur = cur, x * cur - prev
            pp[(name, k)] = cur
    out = {}
    for key, (nn, ex) in ids.items():
        v = one
        for name, k in ex.items():
            v = v * pp[(name, k)]
        out[key] = v
    return out


AMP_NAMES = ['A0 w = 1', 'A1 flat N<=31', 'A2 Lambda_K/sqrt N', 'A3 Iwaniec', 'A4 centre N^-1/2', 'A5 prime to (2)', 'A6 (2)-powers']


def amp_weights(lam, ids):
    small = {k: v for k, v in ids.items() if v[0] <= 31}
    W = {}
    W['A0 w = 1'] = np.ones_like(lam['1'])
    W['A1 flat N<=31'] = sum(lam[k] for k in small) ** 2
    W['A2 Lambda_K/sqrt N'] = sum(np.log(NORM[list(ex)[0]]) / np.sqrt(nn) * lam[k] for k, (nn, ex) in small.items() if len(ex) == 1) ** 2
    W['A3 Iwaniec'] = sum(lam[f"{p}^1"] for p in NORM) ** 2 + sum(lam[f"{p}^1"] ** 2 - 1 for p in NORM) ** 2
    W['A4 centre N^-1/2'] = sum(lam[k] / np.sqrt(nn) for k, (nn, ex) in small.items()) ** 2
    W['A5 prime to (2)'] = sum(lam[k] for k, (nn, ex) in small.items() if '2' not in ex) ** 2
    W['A6 (2)-powers'] = (lam['1'] + lam['2^1'] + lam['2^2'] + lam['2^3']) ** 2
    return W


def spread(R):
    R = np.asarray(R)
    return float(R.max() / R.min()) if R.min() > 0 else float('inf')


def lp_floor(cols):
    nw, na = cols.shape
    scale = cols.max(axis=0); scale[scale <= 0] = 1.0
    A_ = cols / scale
    c = np.zeros(na + 1); c[-1] = 1.0
    A_ub = np.vstack([np.hstack([-A_, np.zeros((nw, 1))]), np.hstack([A_, -np.ones((nw, 1))])])
    b_ub = np.concatenate([-np.ones(nw), np.zeros(nw)])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0, None)] * (na + 1), method='highs')
    if res.status != 0:
        return float('nan'), None
    return float(res.x[-1]), res.x[:-1] / scale


def diagonalise(tasks_l):
    by = {t['name']: t for t in tasks_l}
    h = by['2']['h']; e = np.array(by['2']['e'], dtype=float)
    assert all(t['h'] == h and t['e'] == by['2']['e'] for t in tasks_l)
    s = np.sqrt(e)
    S, chk = {}, dict(row_sums=True, eichler=0.0, comm=0.0)
    for name in NORM:
        B = np.zeros((h, h))
        for i, row in enumerate(by[name]['rows']):
            for j, v in row:
                B[i, j] = v
        chk['row_sums'] &= bool(np.all(B.sum(axis=1) == NORM[name] + 1))
        M = B / e[:, None]
        chk['eichler'] = max(chk['eichler'], float(np.max(np.abs(M - M.T))))
        Sm = (B * s[None, :]) / s[:, None]
        S[name] = (Sm + Sm.T) / 2
    names = list(NORM)
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            A_, B_ = S[names[i]], S[names[j]]
            chk['comm'] = max(chk['comm'], float(np.max(np.abs(A_ @ B_ - B_ @ A_))))
    rng = np.random.default_rng(by['2']['l'])
    C = sum(rng.standard_normal() * S[n] / np.sqrt(NORM[n]) for n in names)
    ev, V = np.linalg.eigh(C)
    a, off = {}, 0.0
    for n in names:
        Dm = V.T @ S[n] @ V
        d = np.diag(Dm).copy()
        off = max(off, float(np.max(np.abs(Dm - np.diag(d)))) / (2 * np.sqrt(NORM[n])))
        a[n] = d
    iph = int(np.argmin(sum(np.abs(a[n] - (NORM[n] + 1)) for n in names)))
    chk['photon_err'] = float(max(abs(a[n][iph] - (NORM[n] + 1)) for n in names))
    keep = [i for i in range(h) if i != iph]
    a = {n: a[n][keep] for n in names}
    chk['offdiag'] = off
    chk['min_gap_C'] = float(np.min(np.diff(np.sort(ev))))
    chk['ramanujan_max'] = float(max(np.max(np.abs(a[n])) / (2 * np.sqrt(NORM[n])) for n in names))
    chk['mass_ok'] = all(t['mass_ok'] for t in tasks_l)
    return dict(l=by['2']['l'], h=h, a=a, chk=chk)


if __name__ == '__main__':
    t0 = time.time()
    cache = os.path.join(HERE, 'icosian_hecke.json')
    if os.path.exists(cache):
        levs = json.load(open(cache))
        for lv in levs:
            lv['a'] = {n: np.array(v) for n, v in lv['a'].items()}
        print(f"Hecke data from {os.path.basename(cache)}", flush=True)
    else:
        tasks = sorted([(l, *pr) for l in LEVELS for pr in PRIMES], key=lambda t: (-t[0], -NORM[t[1]]))
        with Pool(NP) as pool:
            res = pool.map(hecke_task, tasks, chunksize=1)
        levs = [diagonalise([r for r in res if r['l'] == l]) for l in LEVELS]
        json.dump([dict(l=lv['l'], h=lv['h'], chk=lv['chk'], a={n: v.tolist() for n, v in lv['a'].items()}) for lv in levs],
                  open(cache, 'w'))
        print(f"Hecke matrices at {len(PRIMES)} primes on {len(LEVELS)} levels, {time.time() - t0:.0f} s "
              f"(longest task {max(r['secs'] for r in res):.0f} s)", flush=True)
    for lv in levs:
        c = lv['chk']
        print(f"  level {lv['l']:4d} h {lv['h']:5d}: mass {c['mass_ok']}, row sums {c['row_sums']}, Eichler {c['eichler']:.0e}, "
              f"commutators {c['comm']:.0e}, offdiag {c['offdiag']:.0e}, least gap of C {c['min_gap_C']:.1e}, "
              f"photon {c['photon_err']:.0e}, max |a(P)|/2 sqrt N {c['ramanujan_max']:.6f}", flush=True)
    with Pool(NP) as pool:
        wins = pool.map(window, XS_D, chunksize=1)
    W = {w['x']: w for w in wins}
    ref = json.load(open(os.path.join('intake', 'raw', 'plans_2026-11-20', 'icosian_latch', 'scratch', 'icosian_latch.json')))
    print(f"{len(XS_D)} windows, {time.time() - t0:.0f} s; Poisson control {max(w['poisson_rel'] for w in wins):.1e}; "
          f"moments read by r0 at x <= 11: {max(w['moments'] for w in wins)}; D_K against icosian_latch.json "
          f"{max(abs(W[x]['D'] - ref['windows'][str(x)]) / ref['windows'][str(x)] for x in XS_B):.1e}", flush=True)
    for x in XS_B:
        w = W[x]
        print(f"  x {x:5.2f}  D_K {w['D']:11.5g}  arch {w['arch']:11.5g}  (2)-terms {w['two']:11.5g}  other primes {w['other']:11.5g}",
              flush=True)
    ids = ideals(64)
    print(f"ideals of norm <= 31 used: {sum(1 for v in ids.values() if v[0] <= 31)} "
          f"({', '.join(k for k, v in ids.items() if v[0] <= 31)})", flush=True)
    splines = {(x, r): CubicSpline(TH, np.array(W[x]['G0' if r == 0 else 'G1'])) for x in XS_D for r in (0, 1)}
    Dz = np.array([W[x]['D'] for x in XS_D])
    ib = [XS_D.index(x) for x in XS_B]
    per, num = {}, {}
    for lv in levs:
        a = lv['a']
        th = np.arccos(np.clip(a['2'] / 4.0, -1, 1))
        base = 16 - a['2'] ** 2
        amps = amp_weights(lambdas(a, ids), ids)
        for name in AMP_NAMES:
            w = amps[name]
            for r in (0, 1):
                vals = np.array([np.sum(w * base * splines[(x, r)](th)) for x in XS_D])
                per[(name, r, lv['l'])] = vals
                num[(name, r)] = num.get((name, r), 0) + vals / np.sum(w)
    ctl = 0.0
    for rec in ref['results']:
        for r, k in ((0, 'W0'), (1, 'W1')):
            mine = per[('A0 w = 1', r, rec['l'])][ib] / Dz[ib]
            ctl = max(ctl, float(np.max(np.abs(mine - np.array(rec[k]['R'])) / np.array(rec[k]['R']))))
    print(f"control: A0 against icosian_latch W0/W1 at its seven levels, max rel {ctl:.1e}", flush=True)
    out = dict(windows={str(x): {k: W[x][k] for k in ('D', 'arch', 'two', 'other')} for x in XS_D},
               checks={str(lv['l']): lv['chk'] for lv in levs}, per_level={}, average={}, lp={}, control_ref=ctl)
    print(f"\nspread of D_B/D_K over the 7 windows (levels {' '.join(str(l) for l in LEVELS)} | average over the levels | "
          f"the same average, {len(XS_D)} windows):", flush=True)
    for name in AMP_NAMES:
        for r in (0, 1):
            sp = [spread(per[(name, r, l)][ib] / Dz[ib]) for l in LEVELS]
            avgR = num[(name, r)] / Dz
            out['per_level'][f"{name} r{r}"] = sp
            out['average'][f"{name} r{r}"] = dict(spread_7=spread(avgR[ib]), spread_dense=spread(avgR),
                                                  R7=(avgR[ib] / avgR[ib].mean()).tolist())
            print(f"  {name:20s} r{r}: " + " ".join(f"{v:6.3f}" for v in sp) +
                  f" | {spread(avgR[ib]):6.3f} | {spread(avgR):6.3f}", flush=True)
    print("\nper window, average over the levels, normalised to its mean (7 windows x = " + " ".join(f"{x:g}" for x in XS_B) + "):",
          flush=True)
    for k, v in out['average'].items():
        print(f"  {k:23s} " + " ".join(f"{u:6.3f}" for u in v['R7']), flush=True)
    print("\nleast spread over every positive measure nu on theta_(2) (LP, 4097-point grid):", flush=True)
    sin2 = 16 * np.sin(TH) ** 2
    for r in (0, 1):
        for tname, tk in (('D_K', 'full'), ('D_two (other primes removed)', 'two'), ('D_arch', 'arch')):
            for wname, xs in (('7 windows', XS_B), (f'{len(XS_D)} windows', XS_D)):
                tgt = np.array([W[x]['D'] if tk == 'full' else (W[x]['arch'] + W[x]['two'] if tk == 'two' else W[x]['arch']) for x in xs])
                if np.any(tgt <= 0):
                    print(f"  r{r} {tname:30s} {wname}: target not positive at x = {[x for x, t in zip(xs, tgt) if t <= 0]}", flush=True)
                    out['lp'][f"r{r} {tname} {wname}"] = dict(floor=None, nonpositive=[x for x, t in zip(xs, tgt) if t <= 0])
                    continue
                cols = np.array([sin2 * np.array(W[x]['G0' if r == 0 else 'G1']) for x in xs]) / tgt[:, None]
                s, nu = lp_floor(cols)
                atoms = TH[nu > 1e-9 * nu.max()] if nu is not None else np.array([])
                out['lp'][f"r{r} {tname} {wname}"] = dict(floor=s, atoms=[float(v) for v in atoms])
                print(f"  r{r} {tname:30s} {wname}: floor {s:.4f}, atoms at theta/pi " +
                      " ".join(f"{v / np.pi:.3f}" for v in atoms[:10]), flush=True)
    lv = levs[-1]
    th = np.arccos(np.clip(lv['a']['2'] / 4.0, -1, 1))
    for r in (0, 1):
        cols = np.array([(16 - lv['a']['2'] ** 2) * splines[(x, r)](th) for x in XS_B]) / Dz[ib][:, None]
        s, _ = lp_floor(cols)
        out['lp'][f"r{r} D_K any weights on the forms of level {lv['l']}, 7 windows"] = dict(floor=s)
        print(f"  r{r} any weights on the {lv['h'] - 1} cusp forms of level {lv['l']}, 7 windows: floor {s:.4f}", flush=True)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'icosian_amplified.json'), 'w'), indent=1)
    print(f"elapsed {time.time() - t0:.0f} s")
