"""golden_cone part (B): box vs lattice lower bounds W_box(g; N), W_R(g; N) for R in {Z[phi], Z[sqrt2], Z[sqrt3], Z},
thresholds X_box, X_R (first support where the bound is negative; scan + bisection to 0.1 % in X), the Deligne comparator
X_D (brandt_sos), per-prime gains, and the conductor-free gain Delta_R = 2(S_box - S_R).
Usage: sage -python gc_bounds.py DATADIR   (reads DATADIR/fn_cache.pkl from gc_cone.py; writes DATADIR/partB.json)"""
import sys, os, json, math, time, pickle
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gc_core import (fn_values, p_l, p_ram, box_max, lattice_max, RINGS, KINDS, SCAN, GRID, primes_upto)

NS = [23, 67, 107, 167, 191, 199, 10 ** 3, 10 ** 4, 10 ** 6, 10 ** 9]
BOUNDS = ['box'] + list(RINGS) + ['deligne']


def prime_terms(fv):
    """per prime l <= X: max of p_l over the box, over each L_l(R), and the Deligne term 2 sum log l |g| l^{-k/2};
    plus the ramified value p_ram(l) (used when l = N)."""
    X, gv = fv['X'], fv['gv']
    out = {}
    for l in primes_upto(int(X)):
        if (l, 1) not in gv:
            continue
        d = dict(box=box_max(l, gv), ram=p_ram(l, gv))
        for R in RINGS:
            d[R] = lattice_max(R, l, gv)
        k, s = 1, 0.0
        while (l, k) in gv:
            s += abs(gv[(l, k)]) * l ** (-k / 2)
            k += 1
        d['deligne'] = 2 * math.log(l) * s
        out[l] = d
    return out


def bound(fv, terms, N, which):
    S = 0.0
    for l, d in terms.items():
        S += d['ram'] if l == N else d[which]
    return fv['A0'] + math.log(N) - 2 * S


def threshold(args):
    kind, N, which, scanvals = args
    prev = None
    for X, val in scanvals:
        if val < 0:
            if prev is None:
                return dict(kind=kind, N=N, which=which, X=X, note='negative at first scan point')
            lo, hi = prev, X
            while hi / lo > 1.001:
                mid = math.sqrt(lo * hi)
                fv = fn_values(kind, mid)
                if bound(fv, prime_terms(fv), N, which) < 0:
                    hi = mid
                else:
                    lo = mid
            return dict(kind=kind, N=N, which=which, X=hi, X_lo=lo)
        prev = X
    return dict(kind=kind, N=N, which=which, X=None, note='>= 0 through X = 100')


def scanstage(args):
    fv = args
    return (fv['kind'], fv['X']), prime_terms(fv)


def main():
    D = sys.argv[1]
    t0 = time.time()
    FN = pickle.load(open(os.environ.get('GC_CACHE', os.path.join(D, 'fn_cache.pkl')), 'rb'))
    keys = [(k, float(X)) for k in KINDS for X in SCAN]
    with Pool(8) as pool:
        TERMS = dict(pool.map(scanstage, [FN[k] for k in keys]))
    print(f"scan terms {time.time() - t0:.1f}s", flush=True)
    jobs = []
    for kind in KINDS:
        for N in NS:
            for which in BOUNDS:
                sv = [(float(X), bound(FN[(kind, float(X))], TERMS[(kind, float(X))], N, which)) for X in SCAN]
                jobs.append((kind, N, which, sv))
    with Pool(8) as pool:
        TH = pool.map(threshold, jobs)
    print(f"thresholds {time.time() - t0:.1f}s", flush=True)
    # per-prime gains at X_box (nearest scan point at or below X_box), per ring
    gains = []
    for kind in KINDS:
        for N in NS:
            xb = next(t['X'] for t in TH if t['kind'] == kind and t['N'] == N and t['which'] == 'box')
            if xb is None:
                continue
            Xs = max(X for X in SCAN if X <= xb)
            terms = TERMS[(kind, float(Xs))]
            gains.append(dict(kind=kind, N=N, X=float(Xs), per_l={str(l): {R: 2 * (d['box'] - d[R]) for R in RINGS}
                                                                  for l, d in terms.items() if l != N}))
    # conductor-free gain on GRID (no ramified prime)
    cf = []
    for kind in KINDS:
        for X in GRID:
            terms = TERMS[(kind, float(X))]
            Sb = sum(d['box'] for d in terms.values())
            row = dict(kind=kind, X=float(X), S_box=Sb, S_deligne=sum(d['deligne'] for d in terms.values()),
                       A0=FN[(kind, float(X))]['A0'])
            for R in RINGS:
                SR = sum(d[R] for d in terms.values())
                row[f'S_{R}'] = SR
                row[f'Delta_{R}'] = 2 * (Sb - SR)
            # least conductor at which each bound is >= 0 at this X: log N = 2S - A0
            row['logN_box'] = 2 * Sb - row['A0']
            for R in RINGS:
                row[f'logN_{R}'] = 2 * row[f'S_{R}'] - row['A0']
            cf.append(row)
    lat = {R: {str(l): sorted(set(round(v, 6) for v in __import__('gc_core').lattice_vals(R, l)))[-3:]
               for l in primes_upto(100)} for R in RINGS}
    json.dump(dict(thresholds=TH, gains=gains, conductor_free=cf, lattice_top3=lat), open(os.path.join(D, 'partB.json'), 'w'),
              indent=0)
    for t in TH:
        print(t, flush=True)
    print(f"done {time.time() - t0:.1f}s")


if __name__ == '__main__':
    main()
