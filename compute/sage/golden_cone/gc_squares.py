"""golden_cone part (C) (Tom's "put in 2 please", proposal addendum §C): rational approximations w_d of the golden Weil
element, exact sums of squares in Z[phi] (Maass), uniformity across supports, and the Z[sqrt2], Z[sqrt3] controls (Siegel).
Usage: python gc_squares.py DATADIR   (reads DATADIR/partA.json; writes DATADIR/partC.json, DATADIR/partC_tables.md)"""
import sys, os, json, math, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gc_core import Ring, sos, PHI, LEVELS, KINDS

KS = [2, 4, 6]
BUDGET = 5_000_000


def decompose(R, a, b):
    """try 3, then 4, then 5 squares; returns (nsq or None, squares, tested)."""
    tested = 0
    for nsq in (3, 4, 5):
        sq, t = sos(R, a, b, nsq, BUDGET)
        tested += t
        if sq is not None:
            # exact verification
            sa = sum(R.sq(u, v)[0] for u, v in sq)
            sb = sum(R.sq(u, v)[1] for u, v in sq)
            assert (sa, sb) == (a, b), (R.name, a, b, sq)
            return nsq, sq, tested
    return None, None, tested


def job(row):
    p, kind, X, al, be = row['p'], row['kind'], row['X'], row['alpha'], row['beta']
    out = dict(p=p, kind=kind, X=X, alpha=al, beta=be, Wp=row['Wp'], Wm=row['Wm'], cases=[])
    for k in KS:
        d = 10 ** k
        # golden: w = (alpha - beta) + beta phi
        R = Ring('Z[phi]')
        a, b = int(round(d * (al - be))), int(round(d * be))
        s1, s2 = R.emb(a, b)
        tp_w = row['Wp'] > 0 and row['Wm'] > 0
        tp_d = s1 > 0 and s2 > 0
        c = dict(ring='Z[phi]', k=k, a=a, b=b, w_tp=tp_w, wd_tp=tp_d, err=max(abs(s1 / d - row['Wp']), abs(s2 / d - row['Wm'])))
        t0 = time.time()
        if tp_d:
            c['nsq'], c['squares'], c['tested'] = decompose(R, a, b)
        c['sec'] = round(time.time() - t0, 3)
        out['cases'].append(c)
        for name in ('Z[sqrt2]', 'Z[sqrt3]'):
            R = Ring(name)
            a, b = int(round(d * al)), int(round(d * be))
            s1, s2 = R.emb(a, b)
            w1, w2 = al + be * R.w, al + be * R.wc
            c = dict(ring=name, k=k, a=a, b=b, w_tp=(w1 > 0 and w2 > 0), wd_tp=(s1 > 0 and s2 > 0), b_odd=bool(b % 2))
            t0 = time.time()
            if c['wd_tp'] and not c['b_odd']:
                c['nsq'], c['squares'], c['tested'] = decompose(R, a, b)
            elif c['wd_tp']:
                c['nsq'], c['squares'], c['tested'] = None, None, 0   # obstructed: (u + v sqrtD)^2 has even sqrtD-coefficient
            c['sec'] = round(time.time() - t0, 3)
            out['cases'].append(c)
    return out


def main():
    D = sys.argv[1]
    A = json.load(open(os.path.join(D, 'partA.json')))
    rows = [r for r in A if r['grid']]
    t0 = time.time()
    with Pool(8) as pool:
        res = pool.map(job, rows, chunksize=1)
    print(f"decompositions {time.time() - t0:.1f}s", flush=True)
    # C3 (a): rho range per level over the full scan; (c) cone of unit squares
    c3 = []
    L4 = math.log(PHI ** 4)
    for p in LEVELS:
        for kind in KINDS:
            rr = sorted([r for r in A if r['p'] == p and r['kind'] == kind], key=lambda r: r['X'])
            lr = [math.log(r['Wp'] / r['Wm']) for r in rr]
            Xs = [r['X'] for r in rr]
            nmin = max(1, math.ceil(max(abs(x) for x in lr) / L4))
            # longest contiguous X-run with |log rho| <= log phi^4 (cone of {phi^2, phi^-2}, contains 1)
            best, cur = (None, None, 0.0), None
            for X, x in zip(Xs, lr):
                if abs(x) <= L4:
                    cur = (cur[0], X) if cur else (X, X)
                    if math.log(cur[1] / cur[0]) >= best[2]:
                        best = (cur[0], cur[1], math.log(cur[1] / cur[0]))
                else:
                    cur = None
            # rho constant within 1 % over some doubling of X?
            # only X >= 2 (for X < 2 the prime sum is empty, beta = 0, rho = 1 trivially)
            const = []
            for i in range(len(Xs)):
                if Xs[i] < 2:
                    continue
                for j in range(i + 1, len(Xs)):
                    if Xs[j] >= 2 * Xs[i]:
                        seg = lr[i:j + 1]
                        if max(seg) - min(seg) <= math.log(1.01):
                            const.append([Xs[i], Xs[j]])
                        break
            c3.append(dict(p=p, kind=kind, rho_min=math.exp(min(lr)), rho_max=math.exp(max(lr)), n_units_needed=nmin,
                           unit_cone_run=[best[0], best[1]], rho_const_1pct_over_a_doubling=const[:1] + const[-1:]))
    # C3 (b): shared squares between adjacent GRID supports (k = 4, 6), up to sign
    shared = []
    for p in LEVELS:
        for kind in KINDS:
            rr = sorted([r for r in res if r['p'] == p and r['kind'] == kind], key=lambda r: r['X'])
            for k in (4, 6):
                n = 0
                for r1, r2 in zip(rr, rr[1:]):
                    def sset(r):
                        c = [c for c in r['cases'] if c['ring'] == 'Z[phi]' and c['k'] == k][0]
                        return {tuple(sorted([(u, v), (-u, -v)]))[1] for u, v in (c.get('squares') or []) if (u, v) != (0, 0)}
                    n += len(sset(r1) & sset(r2))
                shared.append(dict(p=p, kind=kind, k=k, shared_between_adjacent=n))
    json.dump(dict(results=res, c3=c3, shared=shared), open(os.path.join(D, 'partC.json'), 'w'), indent=0)
    # tables
    T = ["## Part C (addendum) — rational approximations and sums of squares", ""]
    T += ["### C1, C2, C4 — counts over 6 levels × 3 g × 13 GRID supports (234 elements per ring per k)", "",
          "| ring | k | w tot. pos. | w_d tot. pos. | breaks (w tp, w_d not) | b odd (obstructed) | decomposed: 3 / 4 / 5 squares | not found in budget | max candidates tested | max seconds |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for ring in ('Z[phi]', 'Z[sqrt2]', 'Z[sqrt3]'):
        for k in KS:
            cs = [c for r in res for c in r['cases'] if c['ring'] == ring and c['k'] == k]
            tpw = sum(c['w_tp'] for c in cs)
            tpd = sum(c['wd_tp'] for c in cs)
            brk = sum(1 for c in cs if c['w_tp'] and not c['wd_tp'])
            odd = sum(1 for c in cs if c['wd_tp'] and c.get('b_odd'))
            n3 = sum(1 for c in cs if c.get('nsq') == 3)
            n4 = sum(1 for c in cs if c.get('nsq') == 4)
            n5 = sum(1 for c in cs if c.get('nsq') == 5)
            nf = sum(1 for c in cs if c['wd_tp'] and not c.get('b_odd') and c.get('nsq') is None)
            mt = max([c.get('tested') or 0 for c in cs])
            ms = max(c['sec'] for c in cs)
            T.append(f"| {ring} | {k} | {tpw} | {tpd} | {brk} | {odd if ring != 'Z[phi]' else '—'} | {n3} / {n4} / {n5} | {nf} | {mt} | {ms} |")
    T += ["", "Breaks (w totally positive, w_d not) and elements whose w is not totally positive:", ""]
    for r in res:
        for c in r['cases']:
            if (c['w_tp'] and not c['wd_tp']) or (c['ring'] == 'Z[phi]' and not c['w_tp']):
                T.append(f"- {c['ring']} k = {c['k']}: p = {r['p']}, {r['kind']}, X = {r['X']:g}, W₊ = {r['Wp']:.4g}, W₋ = {r['Wm']:.4g}, "
                         f"w_d = ({c['a']} + {c['b']}ω)/10^{c['k']}")
    T += ["", "### C2 — example decompositions in ℤ[φ] (x = u + vφ acts on the golden pair as (u + v)·I + v·T₂), rcos, k = 6", "",
          "| p | X | n = a + bφ (d = 10⁶) | x₁, x₂, x₃ (u, v) | as Hecke elements (u+v, v) |", "|---|---|---|---|---|"]
    for r in res:
        if r['kind'] == 'rcos' and r['X'] in (4, 16, 50, 100):
            c = [c for c in r['cases'] if c['ring'] == 'Z[phi]' and c['k'] == 6][0]
            if c.get('squares'):
                T.append(f"| {r['p']} | {r['X']:g} | {c['a']} + {c['b']}φ | {c['squares']} | {[(u + v, v) for u, v in c['squares']]} |")
    T += ["", "### C3 — uniformity", "",
          "| p | g | ρ = W₊/W₋ range over X ∈ [1.2, 100] | ρ constant within 1 % over a doubling [X, 2X], X ≥ 2 | least n: {φ^{±2n}} covers all X | longest X-run inside the cone of {φ², φ⁻²} (ratio ∈ [0.146, 6.85]) |",
          "|---|---|---|---|---|---|"]
    for c in c3:
        run = c['unit_cone_run']
        T.append(f"| {c['p']} | {c['kind']} | [{c['rho_min']:.4g}, {c['rho_max']:.4g}] | {('yes: ' + ', '.join(f"[{a:.3g}, {b:.3g}]" for a, b in c['rho_const_1pct_over_a_doubling']) + ' (first, last window)') if c['rho_const_1pct_over_a_doubling'] else 'no'} | "
                 f"{c['n_units_needed']} | {run[0]:g} – {run[1]:g} |")
    T += ["", "Squares (up to sign) shared between adjacent GRID supports, ℤ[φ] decompositions:", "",
          "| p | g | k = 4 | k = 6 |", "|---|---|---|---|"]
    for p in LEVELS:
        for kind in KINDS:
            s = {x['k']: x['shared_between_adjacent'] for x in shared if x['p'] == p and x['kind'] == kind}
            T.append(f"| {p} | {kind} | {s[4]} | {s[6]} |")
    open(os.path.join(D, 'partC_tables.md'), 'w').write("\n".join(T) + "\n")
    print("\n".join(T[:14]))
    print(f"done {time.time() - t0:.1f}s")


if __name__ == '__main__':
    main()
