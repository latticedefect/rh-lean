# photon_inheritance.py -- exp photon_inheritance (registered 2026-11-15, compute/receipts/2026-11-15_photon_inheritance/
# proposal.md).  On the levels x = 2.0 .. 5.5: the full Weil form's least value lambda_full(x), the photon-free minimum
# lambda_PF(x), the pole-free form's two lowest eigenvalues, the resolvent R = c^T A0^{-1} c, the minimisers; H1
# lambda_PF(x+1) >= lambda_full(x), H2 the level x* with lambda_PF(x*) = lambda_full(x), H3 overlaps; controls C1-C4.
# Kernels and basis routines are those of compute/sage/step_domination (imported).
#
# Usage (repository root):  sage -python compute/sage/photon_inheritance/photon_inheritance.py OUTDIR [smoke]
# `smoke` runs x = 2.25, 3.25 at N = 12 (not registered values).
import os, sys, json, math, time, importlib.util
import numpy as np
from scipy.linalg import eigh, null_space

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('v2', os.path.join(here, '..', 'step_domination', 'step_domination_v2.py'))
v2 = importlib.util.module_from_spec(spec); spec.loader.exec_module(v2)
sd = v2.sd

FLOOR, AGREE = 5e-13, 0.25


def tau_grid(T):
    return v2.H2 * np.arange(0, int(round(T / v2.H2)) + 1)


def level(x, N, tau=None):
    """All quantities of one level on the basis of size N.  tau: the frequency grid (default the run's, 0..2000)."""
    L = math.log(x)
    if tau is None:
        tau = v2.TAU
    gh = v2.basis_hat(L, N, tau)
    A = sd.sym_matrix(gh, sd.F(x, tau, 'K'), v2.H2)
    A[0, 0] = v2.W_box(x, L / 2.0)
    G, c = v2.basis_direct(L, N)
    w_full, V = eigh(A, G)
    vfull = V[:, 0]
    Z = null_space(c[None, :])
    w_pf, U = eigh(Z.T @ A @ Z, Z.T @ G @ Z)
    vpf = Z @ U[:, 0]
    A0 = A - 2.0 * np.outer(c, c)
    w0 = eigh(A0, G, eigvals_only=True)
    R = float(c @ np.linalg.solve(A0, c))
    return {'x': x, 'N': N, 'lambda_full': float(w_full[0]), 'lambda_full_2nd': float(w_full[1]),
            'lambda_PF': float(w_pf[0]), 'mu0': float(w0[0]), 'mu1': float(w0[1]), 'R': R, 'margin': -(1.0 + 2.0 * R),
            'pole_sq_over_norm_full_minimiser': float((c @ vfull) ** 2 / (vfull @ G @ vfull)),
            'cond_G': float(np.linalg.cond(G))}, vfull, vpf


def window_values(x, N, coef, w):
    """The window sum_k coef_k b_k (box, tapered cosines) of level x at the points w (zero outside its support)."""
    L = math.log(x)
    inside = np.abs(w) <= L / 2.0
    beta = np.where(inside, (1.0 - (2.0 * w / L) ** 2) ** 2, 0.0)
    out = coef[0] * inside.astype(float)
    for k in range(N - 1):
        out = out + coef[k + 1] * np.cos(2 * math.pi * k * w / L) * beta
    return out


def overlap(x, N, vfull_x, vpf_x1):
    L1 = math.log(x + 1.0)
    w = np.linspace(-L1 / 2, L1 / 2, 40001); hw = w[1] - w[0]
    g = window_values(x, N, vfull_x, w); h = window_values(x + 1.0, N, vpf_x1, w)
    ip = lambda a, b: hw * (np.sum(a * b) - 0.5 * (a[0] * b[0] + a[-1] * b[-1]))
    return float(abs(ip(g, h)) / math.sqrt(ip(g, g) * ip(h, h)))


def resolved(a, b):
    return a >= FLOOR and b >= FLOOR and abs(a - b) <= AGREE * max(a, b)


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    xs = [2.25, 3.25] if smoke else [round(2.0 + 0.1 * i, 1) for i in range(36)]
    sizes = [12] if smoke else [48, 64]
    rows, vecs = {}, {}
    for x in xs:
        for N in sizes:
            r, vf, vp = level(x, N)
            rows['%.2f|%d' % (x, N)] = r; vecs[(x, N)] = (vf, vp)
            print('x=%.2f N=%d  full %.4e  PF %.4e  mu0 %.4f  mu1 %.4e  1+2R %.4e  pole^2/norm %.3e  cond %.1e' % (
                x, N, r['lambda_full'], r['lambda_PF'], r['mu0'], r['mu1'], 1.0 + 2.0 * r['R'],
                r['pole_sq_over_norm_full_minimiser'], r['cond_G']), flush=True)
    res = {'smoke': smoke, 'levels': rows}
    if smoke:
        res['overlap_2.25'] = overlap(2.25, 12, vecs[(2.25, 12)][0], vecs[(3.25, 12)][1])
        print('overlap(2.25 -> 3.25) %.4f   (%.0f s)' % (res['overlap_2.25'], time.time() - t0), flush=True)
        json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)
        return

    Na, Nb = sizes
    get = lambda x, N, k: rows['%.2f|%d' % (x, N)][k]
    ok_full = {x: resolved(get(x, Na, 'lambda_full'), get(x, Nb, 'lambda_full')) for x in xs}
    ok_pf = {x: resolved(get(x, Na, 'lambda_PF'), get(x, Nb, 'lambda_PF')) for x in xs}
    res['resolved_full'] = [x for x in xs if ok_full[x]]; res['resolved_PF'] = [x for x in xs if ok_pf[x]]

    # H1, H2
    h1, h2 = [], []
    pf_levels = [x for x in xs if ok_pf[x]]
    for x in xs:
        x1 = round(x + 1.0, 1)
        if x <= 4.5 and x1 in xs and ok_full[x] and ok_pf[x1]:
            lf, lp = get(x, Nb, 'lambda_full'), get(x1, Nb, 'lambda_PF')
            row = {'x': x, 'lambda_full': lf, 'lambda_PF_at_x_plus_1': lp, 'ratio': lp / lf,
                   'ratio_to_margin': lp / get(x, Nb, 'margin')}
            # x*: log-linear interpolation of lambda_PF on the resolved grid
            xstar = None
            for a, b in zip(pf_levels[:-1], pf_levels[1:]):
                la, lb = get(a, Nb, 'lambda_PF'), get(b, Nb, 'lambda_PF')
                if la >= lf >= lb and la > lb:
                    xstar = a + (b - a) * (math.log(la) - math.log(lf)) / (math.log(la) - math.log(lb))
                    break
            row['x_star'] = xstar; row['worth'] = None if xstar is None else xstar - x
            h1.append(row)
            print('H x=%.1f  full %.4e  PF(x+1) %.4e  ratio %.3f  ratio to margin %.3f  x* %s' % (
                x, lf, lp, lp / lf, row['ratio_to_margin'], 'none' if xstar is None else '%.3f (worth %.3f)' % (xstar, xstar - x)), flush=True)
    res['H1_rows'] = h1
    res['H1'] = bool(len(h1) > 0 and all(r['ratio'] >= 1.0 for r in h1))
    res['H2'] = bool(len(h1) > 0 and all(r['worth'] is not None and 1.0 <= r['worth'] <= 1.5 for r in h1))

    # H3
    ov = {}
    for x in (2.5, 3.0, 3.5, 4.0):
        ov[str(x)] = {'N%d' % N: overlap(x, N, vecs[(x, N)][0], vecs[(round(x + 1.0, 1), N)][1]) for N in sizes}
        print('H3 overlap x=%.1f: %s' % (x, ov[str(x)]), flush=True)
    res['H3_overlaps'] = ov
    res['H3'] = bool(all(min(v.values()) >= 0.7 for v in ov.values()))

    # controls
    c1 = {'lambda_PF_3': get(3.0, Nb, 'lambda_PF'), 'lambda_PF_4': get(4.0, Nb, 'lambda_PF'), 'lambda_PF_5': get(5.0, Nb, 'lambda_PF'),
          'margin_3': get(3.0, Nb, 'margin'), 'mu0_3': get(3.0, Nb, 'mu0')}
    c1['pass'] = bool(9.3e-4 <= c1['lambda_PF_3'] <= 1.0e-3 and 9.0e-8 <= c1['lambda_PF_4'] <= 1.2e-7
                      and 2.8e-12 <= c1['lambda_PF_5'] <= 4.5e-12 and 3.0e-8 <= c1['margin_3'] <= 5.5e-8
                      and -2.25 <= c1['mu0_3'] <= -2.10)
    res['C1'] = c1
    tau4 = tau_grid(4000.0)
    c2, c2_ok = [], True
    for x in (3.0, 4.0, 5.0):
        r4, _, _ = level(x, Na, tau4)
        for k, okd in (('lambda_PF', ok_pf), ('lambda_full', ok_full)):
            a, b = get(x, Na, k), r4[k]
            rel = abs(a - b) / max(abs(b), 1e-300)
            if okd[x]: c2_ok = c2_ok and rel < 0.05
            c2.append({'x': x, 'quantity': k, 'T2000': a, 'T4000': b, 'rel_change': rel, 'resolved': bool(okd[x])})
    res['C2'] = {'rows': c2, 'pass': bool(c2_ok)}
    c3 = max(max(r['lambda_full'] - r['lambda_PF'], r['lambda_PF'] - r['lambda_full_2nd']) for r in rows.values())
    res['C3'] = {'max_violation': float(c3), 'pass': bool(c3 <= 1e-13)}
    c4_bad = []
    for k, okd in (('lambda_PF', ok_pf), ('lambda_full', ok_full)):
        for a, b in zip(xs[:-1], xs[1:]):
            if okd[a] and okd[b] and get(b, Nb, k) > 1.10 * get(a, Nb, k):
                c4_bad.append({'quantity': k, 'from': a, 'to': b, 'values': [get(a, Nb, k), get(b, Nb, k)]})
    res['C4'] = {'violations': c4_bad, 'pass': bool(len(c4_bad) == 0)}
    controls = res['C1']['pass'] and res['C2']['pass'] and res['C3']['pass'] and res['C4']['pass']
    res['controls_pass'] = bool(controls)
    enough = len(h1) >= 10
    res['verdict'] = ('NEG' if (len(h1) > 0 and not res['H1']) else ('POS' if (res['H1'] and enough and controls) else 'INCONCLUSIVE'))
    print('C1 %s %s   C2 %s   C3 %.1e   C4 %d violations' % (c1['pass'], {k: ('%.4g' % v) for k, v in c1.items() if k != 'pass'},
          res['C2']['pass'], c3, len(c4_bad)), flush=True)
    print('H1 %s (%d levels)   H2 %s   H3 %s   controls %s   VERDICT %s   (%.0f s)' % (
        res['H1'], len(h1), res['H2'], res['H3'], controls, res['verdict'], time.time() - t0), flush=True)
    json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
