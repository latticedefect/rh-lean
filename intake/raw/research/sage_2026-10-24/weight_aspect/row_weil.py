"""
row_weil.py -- items (2) and (4) of K3: the eta row's OWN Weil form at level p, weight 2, against W_eta (2026-10-24).

W_row(g) := sum_f w_f W_{L(f)}(g),  f the weight-2 Hecke eigenforms of level p (Brandt cusp space), w_f = |<P~, f>|^2/<f,f>.
Each W_{L(f)} in the convention of ../pentagonal_rows/pentagonal_weil.py: L(f, s + 1/2), Gamma_C(s + 1/2), conductor p,
  kernel k_p(tau) = 2 Re psi(1 + i tau) + log(p / 4 pi^2)  (arch_general(win, p, [1/2, 3/2])), no pole;
  Lambda_f(q^m) = (alpha^m + beta^m) log q, alpha + beta = a_f(q)/sqrt q, alpha beta = 1 (q != p); q = p is outside every window.
Linear in the a_f: alpha^m + beta^m = (a_f(q^m) - q a_f(q^{m-2})) q^{-m/2}, so with S(n) = <P~, B(n) P~> = sum_f w_f a_f(n):
  Lambda_row(q^m) = (S(q^m) - q S(q^{m-2})) q^{-m/2} log q,   S(q^{-1}) := 0.
On the window S(n) = G_eta(n) = 6 a_eta(n) (../brandt_rows, exact), sum_f w_f = S(1) = 6. We compare W_row/6 with
  W_eta = Arch_108 - Comb_eta (../joint_weil: Gamma_C(s), conductor 108, Lambda_eta from lambda_<p>.json).
Spans and windows from ../joint_weil (imported): 'thesis' (6-dim) and 'cosine' (16-dim), N = p // 108.
Usage: python3 row_weil.py      -> row_weil.json, stdout
"""
import os, sys, json, math, importlib.util
import numpy as np
from scipy.linalg import eigh, sqrtm

HERE = os.path.dirname(os.path.abspath(__file__))
def _imp(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m
jw = _imp('joint_weil', os.path.join(HERE, '..', 'joint_weil', 'joint_weil.py'))
pw = _imp('pentagonal_weil', os.path.join(HERE, '..', 'pentagonal_rows', 'pentagonal_weil.py'))
LEVELS = (5003, 20021, 50021)


def chi3(q):
    return 0 if q % 3 == 0 else (1 if q % 3 == 1 else -1)


def factor_pp(n):
    for q in range(2, n + 1):
        if n % q == 0:
            m = 0
            while n % q == 0:
                n //= q; m += 1
            return (q, m) if n == 1 else None
    return None


def lambdas(p):
    """Lambda_row/6 and Lambda_eta on n < N, plus the per-prime-power decomposition of the difference."""
    rows = np.load(os.path.join(HERE, '..', 'brandt_rows', 'rows_%d.npz' % p))
    N = int(rows['window'])
    S = np.real(rows['G'][1, 1, :N])
    a = S / 6.0
    Njw, ns, lam, _ = jw.load_lambda(p)
    assert Njw == N
    lam_eta = lam['1']                        # n = 2 .. N-1
    lam_row6 = np.zeros(N); lam_eta_chk = np.zeros(N)
    tab = []
    for n in range(2, N):
        f = factor_pp(n)
        if f is None:
            continue
        q, m = f
        a_m = a[n]; a_m2 = a[q ** (m - 2)] if m >= 2 else 0.0
        lr = (a_m - q * a_m2) * q ** (-m / 2.0) * math.log(q)
        chi = chi3(q) if q > 3 else 0
        le = (a_m - chi * a_m2) * math.log(q)
        lam_row6[n] = lr; lam_eta_chk[n] = le
        tab.append({'n': n, 'q': q, 'm': m, 'a_eta(q^m)': a_m, 'a_eta(q^{m-2})': a_m2, 'chi(q)': chi,
                    'Lambda_row/6': lr, 'Lambda_eta': le, 'diff': lr - le,
                    'normalisation part (q^{-m/2}-1) a(q^m) log q': (q ** (-m / 2.0) - 1) * a_m * math.log(q),
                    'X^2 part -(q^{1-m/2} - chi) a(q^{m-2}) log q': -(q ** (1 - m / 2.0) - chi) * a_m2 * math.log(q)})
    dev = float(np.max(np.abs(lam_eta_chk[2:] - lam_eta)))
    return N, S, lam_row6, lam_eta, tab, dev


def onb(X, Nm):
    """L2-orthonormal coordinates: Nm^{-1/2} X Nm^{-1/2}."""
    ev, V = eigh(Nm)
    R = V @ np.diag(ev ** -0.5) @ V.T
    return R @ X @ R


def analyse(p, kind):
    N, S, lam_row6, lam_eta, tab, dev = lambdas(p)
    L = math.log(N)
    win = jw.Window(L, kind)
    Nm = win.Nm
    ns = np.arange(2, N)
    tol = 3e-8
    A108 = win.arch108()
    Ap = pw.arch_general(win, float(p), [0.5, 1.5])
    Cond = math.log(p / 108.0) * win.A0
    Gshift = Ap - A108 - Cond                  # (1/pi) int ghat ghat 2 Re[psi(1+i tau) - psi(1/2+i tau)]
    Ceta = win.comb(ns, lam_eta)
    Crow = win.comb(ns, lam_row6[2:])
    Wrow = Ap - Crow; Weta = A108 - Ceta
    D = Wrow - Weta
    E = lambda X: jw.geig(X, Nm)[0]
    sg = lambda X: jw.sig(E(X), tol)
    fro = lambda X: float(np.linalg.norm(onb(X, Nm)))
    res = {'p': p, 'N': N, 'L': L, 'kind': kind, 'M': win.M, 'Lambda_eta(lambda json) vs a_eta formula max dev': dev,
           'log(p/108)': math.log(p / 108.0)}
    blocks = {'Arch_p (weight 2, cond p)': Ap, 'Arch_108': A108, 'Arch_p - Arch_108': Ap - A108,
              'conductor term log(p/108) A0': Cond, 'Gamma-shift term (psi(1+it) - psi(1/2+it))': Gshift,
              'Comb_row/6': Crow, 'Comb_eta': Ceta, 'Comb_row/6 - Comb_eta': Crow - Ceta,
              'W_row/6': Wrow, 'W_eta': Weta, 'W_row/6 - W_eta': D,
              'W_row/6 - W_eta - conductor term': D - Cond}
    res['eig'] = {k: E(v).tolist() for k, v in blocks.items()}
    res['sig (+,-,0)'] = {k: sg(v) for k, v in blocks.items()}
    res['frobenius (L2-orthonormal)'] = {k: fro(v) for k, v in blocks.items()}
    res['||W_row/6 - W_eta|| / ||W_eta||'] = fro(D) / fro(Weta)
    res['share of conductor term: ||Cond|| / ||D||'] = fro(Cond) / fro(D)
    res['||D - Cond|| / ||D||'] = fro(D - Cond) / fro(D)
    # per prime: generalized spectral norm of each prime's comb difference, cumulative
    perq = {}
    for t in tab:
        n = t['n']; q = t['q']
        X = 2 * t['diff'] / math.sqrt(n) * win.A(math.log(n))
        perq.setdefault(q, np.zeros_like(X))
        perq[q] += X
    res['per-prime comb difference: max|gen eig|'] = {str(q): float(np.max(np.abs(E(X)))) for q, X in perq.items()}
    res['Lambda table'] = tab
    return res


if __name__ == '__main__':
    out = {}
    for p in LEVELS:
        for kind in ('thesis', 'cosine'):
            r = analyse(p, kind)
            out['%s_%d' % (kind, p)] = r
            print('=== p=%d N=%d L=%.4f %s M=%d  log(p/108)=%.4f  (Lambda_eta formula vs json dev %.1e)' % (
                p, r['N'], r['L'], kind, r['M'], r['log(p/108)'], r['Lambda_eta(lambda json) vs a_eta formula max dev']))
            for k in r['eig']:
                ev = r['eig'][k]
                print('  %-48s min %+.6e max %+.6e sig %s  ||.||_F %.4f' % (k, ev[0], ev[-1], r['sig (+,-,0)'][k],
                                                                      r['frobenius (L2-orthonormal)'][k]))
            print('  ||D||/||W_eta|| = %.3f   ||Cond||/||D|| = %.3f   ||D - Cond||/||D|| = %.3f' % (
                r['||W_row/6 - W_eta|| / ||W_eta||'], r['share of conductor term: ||Cond|| / ||D||'], r['||D - Cond|| / ||D||']))
    # brandt_decomp cross-check of Lambda_row (the spectral sum) where available
    for p in (5003, 20021):
        fn = os.path.join(HERE, 'brandt_decomp_%d.json' % p)
        if os.path.exists(fn):
            bd = json.load(open(fn))
            N, S, lam_row6, lam_eta, tab, dev = lambdas(p)
            mx = max(abs(t['sum_f w_f (alpha^m+beta^m) log q'] / 6 - lam_row6[t['n']]) for t in bd['lambda_table'])
            out['spectral_check_%d' % p] = mx
            print('p=%d: max |sum_f w_f Lambda_f / 6 (eigenbasis) - Lambda_row/6 (from S)| = %.2e' % (p, mx))
    json.dump(out, open(os.path.join(HERE, 'row_weil.json'), 'w'), indent=1, default=float)
    print('wrote row_weil.json')
