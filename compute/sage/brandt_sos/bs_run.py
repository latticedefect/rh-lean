"""brandt_sos run: for each level npz (from bs_brandt.py), each test function kind and each support X = e^{2a}, the Weil
operator 𝒲(g) = A·I − 2P(g), the Dirichlet-form certificate and its gap bounds, and the controls.
Usage: sage -python bs_run.py OUTDIR level1.npz [level2.npz ...]
Writes OUTDIR/run_<p>.json and OUTDIR/table_<p>.md, OUTDIR/thresholds.json."""
import sys, os, json, math, time
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bs_core import (TestFn, arch_A, prime_powers, Level, offdiag_min, reversibility_defect, identity_check, cheeger,
                     random_control)

KINDS = ['fejer', 'rcos', 'bump', 'osc', 'bad']
GRID = [1.5, 2, 3, 4, 6, 8, 12, 16, 24, 32, 50, 75, 100]
SCAN = sorted(set(GRID) | set(np.round(np.exp(np.linspace(math.log(1.2), math.log(100), 80)), 6)))
NRAND = 20
SEED = 20261029


def fn_stage(args):
    kind, X = args
    T = TestFn(kind, math.log(X) / 2)
    A0 = arch_A(T, 1.0)  # A = A0 + log p
    gv = {(l, k): T.g(k * math.log(l)) for (l, k) in prime_powers(X)}
    return kind, X, A0, gv


def main():
    outdir = sys.argv[1]
    levels = [Level(f) for f in sys.argv[2:]]
    t0 = time.time()
    with Pool(8) as pool:
        fs = pool.map(fn_stage, [(k, X) for k in KINDS for X in SCAN])
    print(f"function stage {time.time() - t0:.1f}s", flush=True)
    FN = {(k, X): (A0, gv) for (k, X, A0, gv) in fs}
    thresholds = {}
    for lev in levels:
        p = lev.p
        rng = np.random.default_rng(SEED)
        rows = []
        for kind in KINDS:
            for X in SCAN:
                A0, gv = FN[(kind, X)]
                A = A0 + math.log(p)
                P = np.zeros((lev.H, lev.H))
                for (l, k), M in lev.M.items():
                    if l ** k <= X and gv.get((l, k), 0.0) != 0.0:
                        P += math.log(l) * gv[(l, k)] * M
                rs = P.sum(axis=1)
                r = float(rs.mean())
                r_formula = sum(math.log(l) * g * (1 + l ** (-k)) for (l, k), g in gv.items() if l != p)
                dsum = 2 * sum(math.log(l) * abs(g) * l ** (-k / 2) for (l, k), g in gv.items() if l != p)
                om, nneg = offdiag_min(P)
                ce = lev.cusp_eigs(P)
                maxPf = float(ce.max())
                minW = A - 2 * maxPf
                lam1 = r - maxPf
                need = (2 * r - A) / 2
                h, D, exact = cheeger(P, lev.d) if X >= 2 else (0.0, 0.0, True)
                ch = h * h / (2 * D) if D > 0 else 0.0
                row = dict(kind=kind, X=float(X), a=math.log(X) / 2, A=A, r=r, r_formula=r_formula,
                           rowsum_spread=float(rs.max() - rs.min()), A_minus_2r=A - 2 * r, offdiag_min=om,
                           offdiag_neg=nneg, rev_defect=reversibility_defect(P, lev.d),
                           id_err=identity_check(P, lev.d, A, r, rng) if X in GRID else None,
                           maxPf=maxPf, minPf=float(ce.min()), minW=minW, lam1=lam1, need=need,
                           cheeger_h=h, cheeger_D=D, cheeger_exact=exact, cheeger_bound=ch,
                           deligne_sum=dsum, deligne_margin=A - 2 * dsum,
                           cert_trivial=(A - 2 * r >= 0) and nneg == 0,
                           cert_cheeger=(A - 2 * r + 2 * ch >= 0) and nneg == 0,
                           cert_deligne=(A - 2 * dsum >= 0), actual_pos=(minW >= -1e-9))
                if kind in ('rcos', 'fejer') and X >= 2:
                    margins = []
                    for _ in range(NRAND):
                        P2 = random_control(P, lev.d, r, rng)
                        margins.append(A - 2 * float(lev.cusp_eigs(P2).max()))
                    row['rand_min_margin'] = float(min(margins))
                    row['rand_max_margin'] = float(max(margins))
                    row['rand_id_err'] = identity_check(P2, lev.d, A, r, rng, 2) if X in GRID else None
                rows.append(row)
        json.dump(dict(p=p, H=lev.H, weights=lev.w.tolist(), rows=rows), open(f"{outdir}/run_{p}.json", 'w'), indent=0)
        # thresholds: first scan X at which each property fails (None = holds to X = 100)
        th = {}
        for kind in KINDS:
            R = [x for x in rows if x['kind'] == kind]

            def first_fail(key, R=R):
                for x in R:
                    if not x[key]:
                        return x['X']
                return None

            th[kind] = dict(empty_prime_sum=2.0, free=first_fail('cert_trivial'), cheeger=first_fail('cert_cheeger'),
                            deligne=first_fail('cert_deligne'), actual=first_fail('actual_pos'),
                            offdiag_first_neg=next((x['X'] for x in R if x['offdiag_neg'] > 0), None),
                            rand_first_indef=next((x['X'] for x in R if x.get('rand_min_margin', 1) < 0), None),
                            cheeger_exact=all(x['cheeger_exact'] for x in R))
            # soundness: trivial or exact-Cheeger certificate must never hold where minW < 0
            th[kind]['soundness_violations'] = sum(1 for x in R if (x['cert_trivial'] or (x['cert_cheeger'] and x['cheeger_exact'])) and x['minW'] < -1e-9)
            th[kind]['min_minW'] = min(x['minW'] for x in R)
        thresholds[p] = th
        write_table(outdir, lev, rows, th)
        print(f"p={p} H={lev.H} done {time.time() - t0:.1f}s", flush=True)
    json.dump(thresholds, open(f"{outdir}/thresholds_{'_'.join(str(l.p) for l in levels)}.json", 'w'), indent=1)


def f(x, n=4):
    if x is None:
        return '—'
    if isinstance(x, bool):
        return 'Y' if x else 'n'
    return f"{x:.{n}g}"


def write_table(outdir, lev, rows, th):
    L = [f"### Level p = {lev.p} (H = {lev.H}, weights {sorted(set(int(w) for w in lev.w))}: "
         f"{ {int(w): int((lev.w == w).sum()) for w in sorted(set(lev.w))} })", ""]
    L.append("Thresholds (first scan X = e^{2a} at which the property fails; — = holds through X = 100; scan of "
             f"{len(SCAN)} points in [1.2, 100]):")
    L.append("")
    L.append("| g | X_free (A ≥ 2r) | X_Cheeger | Cheeger exact? | X_Deligne | X_actual (min W_f < 0) | first off-diag < 0 | random control first indefinite | soundness violations | min over X of min W_f |")
    L.append("|---|---|---|---|---|---|---|---|---|---|")
    for k, t in th.items():
        L.append(f"| {k} | {f(t['free'])} | {f(t['cheeger'])} | {f(t['cheeger_exact'])} | {f(t['deligne'])} | "
                 f"{f(t['actual'])} | {f(t['offdiag_first_neg'])} | {f(t['rand_first_indef'])} | "
                 f"{t['soundness_violations']} | {f(t['min_minW'])} |")
    L.append("")
    for kind in KINDS:
        L.append(f"#### p = {lev.p}, g = {kind}")
        L.append("")
        L.append("| X | A | r | A − 2r | off-diag min (#<0) | rev. defect | identity err | max P_f | min W_f | λ₁ = r − max P_f | needed (2r−A)/2 | Cheeger h²/2D (h, D) | Deligne margin A − 2Σ | random ctrl margin [min, max] |")
        L.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
        for x in rows:
            if x['kind'] != kind or x['X'] not in GRID:
                continue
            rc = f"[{f(x['rand_min_margin'])}, {f(x['rand_max_margin'])}]" if 'rand_min_margin' in x else '—'
            L.append(f"| {f(x['X'])} | {f(x['A'])} | {f(x['r'])} | {f(x['A_minus_2r'])} | {f(x['offdiag_min'], 3)} ({x['offdiag_neg']}) | "
                     f"{f(x['rev_defect'], 2)} | {f(x['id_err'], 2)} | {f(x['maxPf'])} | {f(x['minW'])} | {f(x['lam1'])} | {f(x['need'])} | "
                     f"{f(x['cheeger_bound'])} ({f(x['cheeger_h'], 3)}, {f(x['cheeger_D'], 3)}{'' if x['cheeger_exact'] else ', sweep'}) | {f(x['deligne_margin'])} | {rc} |")
        L.append("")
    open(f"{outdir}/table_{lev.p}.md", 'w').write("\n".join(L) + "\n")


if __name__ == '__main__':
    main()
