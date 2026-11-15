# step_domination_v2.py -- exp step_domination_v2 (registered 2026-11-14, compute/receipts/2026-11-14_step_domination_v2/
# proposal.md).  The form-level measurement M2' of step_domination with the box window added to the tapered basis; the
# box-box entry from the form itself.  Kernels and tapered-basis routines are imported from step_domination.py.
#
# Usage (repository root):  sage -python compute/sage/step_domination/step_domination_v2.py OUTDIR [smoke]
# `smoke` runs n = 20, N = 12 (not registered values).
import os, sys, json, math, time, importlib.util
import numpy as np
import mpmath as mp
from scipy.integrate import quad
from scipy.linalg import null_space

spec = importlib.util.spec_from_file_location('sd', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'step_domination.py'))
sd = importlib.util.module_from_spec(spec); spec.loader.exec_module(sd)

T2, H2 = 2000.0, 0.005
TAU = H2 * np.arange(0, int(round(T2 / H2)) + 1)
ARCH = sd.arch(TAU)


def basis_hat(L, N, tau):
    h = L / 2.0
    box = np.where(tau == 0.0, 2.0 * h, 2.0 * np.sin(tau * h) / np.where(tau == 0.0, 1.0, tau))
    return np.vstack([box[None, :], sd.basis_hat(L, N - 1, tau)])


def basis_direct(L, N, npts=20001):
    """Gram matrix and pole moments of {box, tapered cosines k = 0..N-2} by Simpson's rule; box-box and the box's moment exact."""
    w = np.linspace(-L / 2, L / 2, npts); hw = w[1] - w[0]
    wt = np.ones(npts); wt[1:-1:2] = 4.0; wt[2:-1:2] = 2.0; wt *= hw / 3.0
    beta = (1.0 - (2.0 * w / L) ** 2) ** 2
    g = np.vstack([np.ones(npts)[None, :]] + [(np.cos(2 * math.pi * k * w / L) * beta)[None, :] for k in range(N - 1)])
    G = (g * wt) @ g.T
    pole = (g * wt) @ np.exp(-w / 2.0)
    G[0, 0] = L
    pole[0] = 4.0 * math.sinh(L / 4.0)
    return G, pole


def arch_scalar(t):
    return float(mp.re(mp.digamma(mp.mpc(0.25, t / 2.0)))) - sd.LOGPI


def arch_box(h):
    """(2/pi) int_0^inf (1 - cos(2 h tau)) archKernel(tau) / tau^2 dtau: trapezoid on [0, T2], tails by quadrature."""
    f = np.empty_like(TAU)
    f[1:] = (1.0 - np.cos(2.0 * h * TAU[1:])) / TAU[1:] ** 2 * ARCH[1:]
    f[0] = 2.0 * h * h * ARCH[0]
    I1 = H2 * (f.sum() - 0.5 * (f[0] + f[-1]))
    I2 = quad(lambda t: arch_scalar(t) / t ** 2, T2, np.inf, epsabs=1e-15, epsrel=1e-13)[0]
    I3 = quad(lambda t: arch_scalar(t) / t ** 2, T2, np.inf, weight='cos', wvar=2.0 * h, epsabs=1e-15)[0]
    return 2.0 / math.pi * (I1 + I2 - I3)


def arch_box_mp(h):
    """The same integral by mpmath with the split at tau = 60 (independent of arch_box)."""
    mp.mp.dps = 30
    k = lambda t: mp.re(mp.digamma(mp.mpc(0.25, t / 2))) - mp.log(mp.pi)
    a = mp.quad(lambda t: (1 - mp.cos(2 * h * t)) / t ** 2 * k(t), mp.linspace(0, 60, 121))
    b = mp.quad(lambda t: k(t) / t ** 2, [60, 600, 6000, mp.inf])
    c = mp.quadosc(lambda t: k(t) / t ** 2 * mp.cos(2 * h * t), [60, mp.inf], omega=2 * h)
    return float(2 / mp.pi * (a + b - c))


def W_box(x, h):
    """The level-x Weil form of the box of half-width h (2h <= log x)."""
    comb = sum(sd.mangoldt(m) / math.sqrt(m) * max(2.0 * h - math.log(m), 0.0) for m in range(2, int(math.floor(x)) + 1))
    return 2.0 * (4.0 * math.sinh(h / 2.0)) ** 2 + arch_box(h) - 2.0 * comb


def form(L, N, kern, bb, gh):
    M = sd.sym_matrix(gh, kern, H2)
    M[0, 0] = bb
    return M


def level_matrices(x, N):
    L = math.log(x)
    gh = basis_hat(L, N, TAU)
    A = form(L, N, sd.F(x, TAU, 'K'), W_box(x, L / 2.0), gh)
    G, pole = basis_direct(L, N)
    return A, G, pole, gh


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    res = {'smoke': smoke, 'T': T2, 'h': H2}
    ns, sizes, epss = ([20], [12], [0.3]) if smoke else ([2, 3, 4], [24, 36, 48], [0.5, 0.1])

    hb = math.log(3.0) / 2.0
    c8a, c8b = arch_box(hb), arch_box_mp(hb)
    res['C8'] = {'arch_box': c8a, 'arch_box_mpmath': c8b, 'abs_diff': abs(c8a - c8b), 'pass': bool(abs(c8a - c8b) < 1e-8)}
    print('C8 box archimedean integral %.12f  mpmath %.12f  diff %.2e' % (c8a, c8b, abs(c8a - c8b)), flush=True)

    M2, gram_err = {}, 0.0
    for n in ns:
        L = math.log(n + 1); lam = L / math.log(n); h = L / 2.0
        kernA = sd.F(n + 1, TAU, 'K'); kernB = sd.F(n, lam * TAU, 'K')
        bbA = W_box(n + 1, h); bbB = lam * W_box(n, h / lam)
        for N in sizes:
            gh = basis_hat(L, N, TAU)
            A = form(L, N, kernA, bbA, gh); B = form(L, N, kernB, bbB, gh)
            G, pole = basis_direct(L, N)
            Gs = sd.sym_matrix(gh, np.ones_like(TAU), H2)
            E = np.abs(Gs - G); E[0, 0] = 0.0
            gram_err = max(gram_err, float(E.max()))
            Z = null_space(pole[None, :])
            row = {'least_eig_A_full': sd.least_eig(A, G), 'least_eig_A_photon_free': sd.least_eig(Z.T @ A @ Z, Z.T @ G @ Z),
                   'least_eig_B': sd.least_eig(B, G), 'kappa': sd.kappa(A, B, G), 'cond_G': float(np.linalg.cond(G))}
            for eps in epss:
                row['least_eig_step_eps=%g' % eps] = sd.least_eig(A - (1.0 - eps) * B, G)
            M2['%d|%d' % (n, N)] = row
            print('n=%d N=%d  full %.3e  photon-free %.4e  B %.3e  kappa %s  step: %s  cond G %.1e' % (
                n, N, row['least_eig_A_full'], row['least_eig_A_photon_free'], row['least_eig_B'],
                'none' if row['kappa'] is None else '%.3e' % row['kappa'],
                '  '.join('eps=%g %.5f' % (eps, row['least_eig_step_eps=%g' % eps]) for eps in epss), row['cond_G']), flush=True)
    res['M2prime'] = M2
    res['C5prime'] = {'gram_symbol_vs_direct_max_abs_excluding_box_box': gram_err, 'pass': bool(gram_err < 1e-8)}
    print("C5' Gram %.2e" % gram_err, flush=True)

    if not smoke:
        c7 = {}
        for N in sizes:
            A2, G2, p2, _ = level_matrices(2.0, N)
            Z2 = null_space(p2[None, :])
            c7[str(N)] = {'lambda2_photon_free': sd.least_eig(Z2.T @ A2 @ Z2, Z2.T @ G2 @ Z2),
                          'lambda3_photon_free': M2['2|%d' % N]['least_eig_A_photon_free'],
                          'lambda3_full': M2['2|%d' % N]['least_eig_A_full']}
            print('C7 N=%d  lambda(2) %.5f  lambda(3) %.4e  full level 3 %.3e' % (
                N, c7[str(N)]['lambda2_photon_free'], c7[str(N)]['lambda3_photon_free'], c7[str(N)]['lambda3_full']), flush=True)
        r = c7['36']
        res['C7'] = {'rows': c7, 'pass': bool(abs(r['lambda2_photon_free'] - 0.5470) <= 0.005
                     and 9.3e-4 <= r['lambda3_photon_free'] <= 1.2e-3 and r['lambda3_full'] >= 0.0)}
        res['H3prime'] = bool(all(M2['%d|%d' % (n, N)]['least_eig_step_eps=0.5'] < 0.0 for n in (2, 3) for N in sizes))
        res['POS_cases'] = [n for n in (3, 4) if all(M2['%d|%d' % (n, N)]['least_eig_step_eps=0.5'] >= 1e-3 for N in sizes)]
        controls = res['C7']['pass'] and res['C5prime']['pass'] and res['C8']['pass']
        res['controls_pass'] = bool(controls)
        res['verdict'] = 'INCONCLUSIVE' if not controls else ('POS' if res['POS_cases'] else ('NEG' if res['H3prime'] else 'INCONCLUSIVE'))
        print("C7 %s   H3' %s   POS cases %s   controls %s   VERDICT %s" % (res['C7']['pass'], res['H3prime'], res['POS_cases'], controls, res['verdict']), flush=True)
    res['seconds'] = time.time() - t0
    print('done in %.0f s' % res['seconds'], flush=True)
    with open(os.path.join(outdir, 'results.json'), 'w') as fh:
        json.dump(res, fh, indent=1)


if __name__ == '__main__':
    main()
