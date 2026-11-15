# step_domination.py -- exp step_domination (registered 2026-11-14, compute/receipts/2026-11-14_step_domination/proposal.md).
# The inequality of the sealed level-to-level step RH.Hammer.WeilCohnElkies.fullLevel_succ_of_domination:
#   Delta_n(tau; eps) = F_{n+1}(tau) - (1 - eps) F_n(lambda tau),  lambda = log(n+1)/log n,
# with F_x = K_x + 2 Pi_{log x} (the sealed kernels) and with the determinant form F_x^E = E_x + 2 Pi_{log x}:
# M1 where and by how much it is negative on 0 < tau <= 400; M2' (amendment 1) the step as a form on a basis of
# level-(n+1) windows: least eigenvalue of W_{n+1} - (1 - eps) W~_n and kappa_n; controls C1-C4, C5', C6, C7.
#
# Usage (repository root):  sage -python compute/sage/step_domination/step_domination.py OUTDIR [smoke]
# Writes OUTDIR/results.json and prints a log.  `smoke` runs n = 20, eps = 0.3 on short grids (not registered values).
import os, sys, json, math, time
import numpy as np
import mpmath as mp
from scipy.special import digamma
from scipy.integrate import quad
from scipy.linalg import eigh, null_space

mp.mp.dps = 25
LOGPI = math.log(math.pi)
NS = list(range(2, 13))
EPS = [1.0, 0.5, 0.1]


def arch(tau):
    return digamma(0.25 + 0.5j * np.asarray(tau, dtype=float)).real - LOGPI


def Pi(L, tau):
    """int_{-L}^{L} cosh(t/2) cos(tau t) dt, closed form."""
    tau = np.asarray(tau, dtype=float)
    z1 = 0.5 + 1j * tau
    z2 = -0.5 + 1j * tau
    return ((np.exp(z1 * L) - 1.0) / z1 + (np.exp(z2 * L) - 1.0) / z2).real


def is_prime(p):
    return p >= 2 and all(p % q for q in range(2, int(p ** 0.5) + 1))


def mangoldt(m):
    for p in range(2, m + 1):
        if is_prime(p) and m % p == 0:
            q = m
            while q % p == 0: q //= p
            return math.log(p) if q == 1 else 0.0
    return 0.0


def K(x, tau):
    tau = np.asarray(tau, dtype=float)
    out = arch(tau)
    for m in range(2, int(math.floor(x)) + 1):
        lam = mangoldt(m)
        if lam > 0.0:
            out = out - 2.0 * lam / math.sqrt(m) * np.cos(tau * math.log(m))
    return out


def E(x, tau):
    tau = np.asarray(tau, dtype=float)
    out = arch(tau)
    for p in range(2, int(math.floor(x)) + 1):
        if is_prime(p):
            r = 1.0 / math.sqrt(p)
            out = out + math.log(p) * (1.0 - (1.0 - r * r) / (1.0 - 2.0 * r * np.cos(tau * math.log(p)) + r * r))
    return out


def F(x, tau, kind):
    return (K(x, tau) if kind == 'K' else E(x, tau)) + 2.0 * Pi(math.log(x), tau)


def Delta(n, eps, tau, kind):
    lam = math.log(n + 1) / math.log(n)
    tau = np.asarray(tau, dtype=float)
    out = F(n + 1, tau, kind)
    if eps < 1.0:
        out = out - (1.0 - eps) * F(n, lam * tau, kind)
    return out


def stats(tau, d):
    neg = d < 0.0
    i = int(np.argmin(d))
    return {'neg_fraction': float(neg.mean()), 'min': float(d[i]), 'argmin_tau': float(tau[i]),
            'last_neg_tau': float(tau[neg][-1]) if neg.any() else None}


def Bhat(omega, h):
    """2 int_0^h (1 - (w/h)^2)^2 cos(omega w) dw: series for |omega h| < 1, closed form otherwise."""
    omega = np.asarray(omega, dtype=float)
    out = np.empty_like(omega)
    small = np.abs(omega * h) < 1.0
    x = omega[small] * h
    acc = np.zeros_like(x); term = np.ones_like(x)
    for jj in range(0, 16):
        acc += term * (1.0 / (2 * jj + 1) - 2.0 / (2 * jj + 3) + 1.0 / (2 * jj + 5))
        term = term * (-(x * x)) / ((2 * jj + 1) * (2 * jj + 2))
    out[small] = 2.0 * h * acc
    om = omega[~small]
    sn, cs = np.sin(om * h), np.cos(om * h)
    I0 = sn / om
    I2 = h * h * sn / om + 2 * h * cs / om ** 2 - 2 * sn / om ** 3
    I4 = h ** 4 * sn / om + 4 * h ** 3 * cs / om ** 2 - 12 * h * h * sn / om ** 3 - 24 * h * cs / om ** 4 + 24 * sn / om ** 5
    out[~small] = 2.0 * (I0 - 2.0 * I2 / h ** 2 + I4 / h ** 4)
    return out


def basis_hat(L, N, tau):
    """Transforms of g_k(w) = cos(2 pi k w / L) (1 - (2w/L)^2)^2 on |w| <= L/2, k = 0..N-1, at the points tau."""
    h = L / 2.0
    return np.array([0.5 * (Bhat(tau - 2 * math.pi * k / L, h) + Bhat(tau + 2 * math.pi * k / L, h)) for k in range(N)])


def basis_direct(L, N, npts=20001):
    """The same windows on a w-grid: Gram matrix and pole moments by Simpson's rule."""
    w = np.linspace(-L / 2, L / 2, npts); hw = w[1] - w[0]
    wt = np.ones(npts); wt[1:-1:2] = 4.0; wt[2:-1:2] = 2.0; wt *= hw / 3.0
    beta = (1.0 - (2.0 * w / L) ** 2) ** 2
    g = np.array([np.cos(2 * math.pi * k * w / L) * beta for k in range(N)])
    return (g * wt) @ g.T, (g * wt) @ np.exp(-w / 2.0)


def sym_matrix(ghat, kern, step):
    """(1/pi) int_0^T ghat_i ghat_j kern dtau by the trapezoid rule (tau grid starts at 0)."""
    wts = np.full(ghat.shape[1], step); wts[0] = wts[-1] = step / 2.0
    return (ghat * (kern * wts)) @ ghat.T / math.pi


def least_eig(M, G):
    return float(eigh(M, G, eigvals_only=True)[0])


def kappa(A, B, G, tol=1e-9):
    """sup{c >= 0 : least eigenvalue of A - c B relative to G >= -tol}, by bisection on [0, 2]; None if it fails at 0."""
    if least_eig(A, G) < -tol:
        return None
    lo, hi = 0.0, 2.0
    if least_eig(A - hi * B, G) >= -tol:
        return hi
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if least_eig(A - mid * B, G) >= -tol: lo = mid
        else: hi = mid
    return lo


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    res = {'smoke': smoke}
    ns, epss = ([20], [0.3]) if smoke else (NS, EPS)
    T1, H1 = (50.0, 0.002) if smoke else (400.0, 0.002)

    # ---- controls C1-C3 ----
    pts = [(L, tau) for L in (math.log(3), math.log(12)) for tau in (0.0, 0.7, 5.0, 40.0, 123.4, 399.0)]
    c1a = 0.0
    for L, tau in pts:
        if tau == 0.0:
            q = 2.0 * quad(lambda t: math.cosh(t / 2), 0, L, epsabs=1e-14, epsrel=1e-14)[0]
        else:
            q = 2.0 * quad(lambda t: math.cosh(t / 2), 0, L, weight='cos', wvar=tau, epsabs=1e-14, epsrel=1e-14)[0]
        c1a = max(c1a, abs(q - float(Pi(L, tau))))
    c1b = max(abs(float(arch(tau)) - (float(mp.re(mp.digamma(mp.mpc(0.25, tau / 2)))) - LOGPI)) for _, tau in pts)
    res['C1'] = {'Pi_closed_vs_quad': c1a, 'arch_vs_mpmath': c1b, 'pass': c1a < 1e-10 and c1b < 1e-10}
    c2 = 0.0
    for x in (3, 7, 12):
        lhs = float(K(x, 0.0)) + 2.0 * float(Pi(math.log(x), 0.0))
        rhs = float(arch(0.0)) - 2.0 * (sum(mangoldt(m) / math.sqrt(m) for m in range(1, x + 1)) - 2.0 * (math.sqrt(x) - 1.0 / math.sqrt(x)))
        c2 = max(c2, abs(lhs - rhs))
    res['C2'] = {'chebyshev_slice_max_abs_diff': c2, 'pass': c2 < 1e-12}
    c3 = 0.0
    taus3 = np.array([0.0, 0.3, 1.1, 2.9, 7.7, 14.1347, 21.022, 60.5, 200.25, 399.9])
    for x in (5, 12):
        far = np.zeros_like(taus3)
        for p in range(2, x + 1):
            if is_prime(p):
                for k in range(1, 401):
                    if p ** k > x:
                        far += -2.0 * math.log(p) * p ** (-k / 2.0) * np.cos(k * taus3 * math.log(p))
        c3 = max(c3, float(np.max(np.abs(E(x, taus3) - K(x, taus3) - far))))
    res['C3'] = {'E_minus_K_vs_far_series': c3, 'pass': c3 < 1e-10}
    print('C1 Pi %.2e arch %.2e   C2 %.2e   C3 %.2e' % (c1a, c1b, c2, c3), flush=True)

    # ---- M1 ----
    tau1 = H1 * np.arange(1, int(round(T1 / H1)) + 1)
    M1 = {}
    for n in ns:
        for eps in epss:
            key = '%d|%g' % (n, eps)
            M1[key] = {'K': stats(tau1, Delta(n, eps, tau1, 'K')), 'E': stats(tau1, Delta(n, eps, tau1, 'E'))}
            print('M1 n=%2d eps=%-4g  K: neg %.4f min %.4f at %.3f last %s   E: neg %.4f min %.4f at %.3f last %s' % (
                n, eps, M1[key]['K']['neg_fraction'], M1[key]['K']['min'], M1[key]['K']['argmin_tau'], M1[key]['K']['last_neg_tau'],
                M1[key]['E']['neg_fraction'], M1[key]['E']['min'], M1[key]['E']['argmin_tau'], M1[key]['E']['last_neg_tau']), flush=True)
    res['M1'] = M1
    res['H1'] = all(v['K']['neg_fraction'] > 0.0 for v in M1.values())
    worse = sum(1 for v in M1.values() if v['E']['min'] < v['K']['min'])
    res['H2'] = {'E_min_below_K_min': worse, 'cases': len(M1), 'majority': worse > len(M1) / 2.0}
    print('H1 %s   H2 E below K in %d of %d' % (res['H1'], worse, len(M1)), flush=True)

    # ---- C6 ----
    if not smoke:
        tau6 = 0.001 * np.arange(1, 400001)
        c6 = max(abs(float((Delta(n, 0.5, tau6, 'K') < 0).mean()) - M1['%d|0.5' % n]['K']['neg_fraction']) for n in (2, 12))
        res['C6'] = {'neg_fraction_change': c6, 'pass': c6 < 1e-3}
        print('C6 %.2e' % c6, flush=True)

    # ---- M2' (amendment 1): the step as a form ----
    T2, H2 = (300.0, 0.01) if smoke else (2000.0, 0.005)
    tau2 = H2 * np.arange(0, int(round(T2 / H2)) + 1)
    sizes = [12] if smoke else [24, 36]
    M2 = {}
    gram_err = 0.0
    for n in (ns if smoke else [2, 3, 4]):
        L = math.log(n + 1)
        lam = L / math.log(n)
        kernA = F(n + 1, tau2, 'K')
        kernB = F(n, lam * tau2, 'K')
        for N in sizes:
            gh = basis_hat(L, N, tau2)
            A = sym_matrix(gh, kernA, H2); B = sym_matrix(gh, kernB, H2); Gs = sym_matrix(gh, np.ones_like(tau2), H2)
            Gd, pole = basis_direct(L, N)
            if N == sizes[-1]: gram_err = max(gram_err, float(np.max(np.abs(Gs - Gd))))
            row = {'least_eig_B': least_eig(B, Gd), 'kappa': kappa(A, B, Gd)}
            for eps in epss:
                row['least_eig_step_eps=%g' % eps] = least_eig(A - (1.0 - eps) * B, Gd)
            Z = null_space(pole[None, :])
            row['least_eig_A_full'] = least_eig(A, Gd)
            row['least_eig_A_photon_free'] = least_eig(Z.T @ A @ Z, Z.T @ Gd @ Z)
            M2['%d|%d' % (n, N)] = row
            print("M2' n=%d N=%d  full %.3e  photon-free %.3e  B %.3e  kappa %s  step: %s" % (
                n, N, row['least_eig_A_full'], row['least_eig_A_photon_free'], row['least_eig_B'],
                'none' if row['kappa'] is None else '%.6f' % row['kappa'],
                '  '.join('eps=%g %.4e' % (eps, row['least_eig_step_eps=%g' % eps]) for eps in epss)), flush=True)
    res['M2prime'] = M2
    res['C5prime'] = {'gram_symbol_vs_direct_max_abs': gram_err, 'pass': gram_err < 1e-8}
    print("C5' Gram %.2e" % gram_err, flush=True)
    if not smoke:
        # C7: level 2 on its own basis, level 3 from the n = 2 pencil
        L2 = math.log(2.0)
        gh2 = basis_hat(L2, 36, tau2)
        A2 = sym_matrix(gh2, F(2.0, tau2, 'K'), H2)
        Gd2, pole2 = basis_direct(L2, 36)
        Z2 = null_space(pole2[None, :])
        lam2_pf = least_eig(Z2.T @ A2 @ Z2, Z2.T @ Gd2 @ Z2)
        lam3_pf = M2['2|36']['least_eig_A_photon_free']
        lam3_full = M2['2|36']['least_eig_A_full']
        res['C7'] = {'lambda2_photon_free': lam2_pf, 'lambda3_photon_free': lam3_pf, 'lambda3_full': lam3_full,
                     'pass': abs(lam2_pf - 0.5470) <= 0.005 and 9.3e-4 <= lam3_pf <= 1.2e-3 and lam3_full >= 0.0}
        print('C7 lambda(2) %.5f  lambda(3) %.4e  full level 3 %.4e  %s' % (lam2_pf, lam3_pf, lam3_full, res['C7']['pass']), flush=True)
        res['H3prime'] = all(M2['%d|%d' % (n, N)]['least_eig_step_eps=0.5'] < 0.0 for n in (2, 3) for N in sizes)
        res['POS_cases'] = [n for n in (3, 4) if all(M2['%d|%d' % (n, N)]['least_eig_step_eps=0.5'] >= 1e-3 for N in sizes)]

    # ---- C4: the sealed weilForm_eq_kernel_photon at level 3 on two windows ----
    if not smoke:
        L = math.log(3.0)
        w = np.linspace(-L / 2, L / 2, 8001); dw = w[1] - w[0]
        wins = {'(1-(2w/L)^2)^3': (1.0 - (2.0 * w / L) ** 2) ** 3, 'cos^2(pi w/L)': np.cos(math.pi * w / L) ** 2}
        tau4 = 0.005 * np.arange(0, 120001)
        C4 = {}
        for name, g in wins.items():
            trapw = lambda y: dw * (y.sum(axis=-1) - 0.5 * (y[..., 0] + y[..., -1]))
            ghat = np.empty(len(tau4))
            for a in range(0, len(tau4), 4000):
                ghat[a:a + 4000] = trapw(g[None, :] * np.cos(np.outer(tau4[a:a + 4000], w)))
            trapt = lambda y: 0.005 * (y.sum() - 0.5 * (y[0] + y[-1]))
            pole = float(trapw(g * np.exp(-w / 2)))
            def autoc(u):
                gs = np.interp(w + u, w, g, left=0.0, right=0.0)
                return float(trapw(g * gs))
            arch_int = trapt(ghat ** 2 * arch(tau4)) / math.pi
            comb_def = sum(mangoldt(m) / math.sqrt(m) * autoc(math.log(m)) for m in (2, 3))
            W_def = 2.0 * pole ** 2 + arch_int - 2.0 * comb_def
            W_sym = trapt(ghat ** 2 * F(3.0, tau4, 'K')) / math.pi
            C4[name] = {'W_definition': W_def, 'W_symbol': W_sym, 'abs_diff': abs(W_def - W_sym),
                        'norm_sq': float(trapw(g * g))}
            print('C4 %s: definition %.9f  symbol %.9f  diff %.2e' % (name, W_def, W_sym, abs(W_def - W_sym)), flush=True)
        res['C4'] = {'rows': C4, 'pass': all(v['abs_diff'] < 1e-6 and v['W_definition'] >= 0 and v['W_symbol'] >= 0 for v in C4.values())}

    controls = res['C1']['pass'] and res['C2']['pass'] and res['C3']['pass'] and res['C5prime']['pass'] and (
        smoke or (res['C4']['pass'] and res['C6']['pass'] and res['C7']['pass']))
    res['controls_pass'] = bool(controls)
    if not smoke:
        res['verdict'] = 'INCONCLUSIVE' if not controls else ('POS' if res['POS_cases'] else (
            'NEG' if (res['H1'] and res['H3prime']) else 'INCONCLUSIVE'))
        print("H3' %s   POS cases %s   controls %s   VERDICT %s" % (res['H3prime'], res['POS_cases'], controls, res['verdict']), flush=True)
    res['seconds'] = time.time() - t0
    print('done in %.0f s' % res['seconds'], flush=True)
    with open(os.path.join(outdir, 'results.json'), 'w') as fh:
        json.dump(res, fh, indent=1)


if __name__ == '__main__':
    main()
