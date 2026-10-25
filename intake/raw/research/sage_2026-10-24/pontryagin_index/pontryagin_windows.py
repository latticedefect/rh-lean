"""
pontryagin_windows.py -- items A-D: the inertia (n+, n0, n-) of the pole-free Weil form Q_L = arch - comb on finite
window spans (2026-10-24).

Machinery imported from ../joint_weil/joint_weil.py (not copied): Window (basis, L2 Gram Nm, M0, pole = 2 M0 M0^T,
arch108, archzeta, comb), geig, load_lambda. Conventions are joint_weil's (thesis normalization):
  g even, supported in [-L/2, L/2], L = log N; A_ij(t) = int g_i(w) g_j(w + t) dw (support |t| < L)
  W_L[i,j] = Pole[i,j] + Arch_L[i,j] - Comb_L[i,j],  Pole = 2 M0_i M0_j, M0_i = int g_i e^{-w/2} = int g_i cosh(w/2)
  Arch_L = (1/pi) int_0^oo ghat_i ghat_j k_L(tau) dtau  (real-space psi representation)
  Comb_L = 2 sum_{n>=2} Lambda_L(n) n^{-1/2} A_ij(log n)
  Q_L := Arch_L - Comb_L  (pole removed).
Rows / L-functions:
  Z0   = trivial Brandt row = zeta_K * (1 + 2 4^-s)(1 - 3^-s + 3 9^-s), K = Q(omega); conductor 108, Gamma_C(s); pole at 1.
         Arch = arch108, Lambda = lambda_<p>.json row '0'.
  zeta = Riemann zeta; Arch = archzeta (k = Re psi(1/4 + i tau/2) - log pi), Lambda = von Mangoldt.
  eta, etabar = L(eta) = zeta_{Q(2^{1/3})}/zeta (conductor 108, Gamma_C(s), no pole); rows '1', '2'.
  H    = Q_Z0 + Q_eta + Q_etabar  (= the form of zeta_H * P * R, H = Q(omega, 2^{1/3}), one pole).
Eigenvalues are generalized against Nm (Rayleigh quotients Q(g)/||g||^2); inertia is basis-free (Sylvester).
Noise floor: every form is assembled at two quadrature resolutions (NW = 4001, Gauss-Legendre 600 in t) and
(NW = 8001, GL 1200); tol = max(100 * max_k |lambda_k(hi) - lambda_k(lo)|, 1e-15 * cond(Nm) * max|lambda|).
Inertia (n+, n0, n-) counts lambda > tol, |lambda| <= tol, lambda < -tol (eigenvalues of the hi-resolution form).
Item D:
  D1 standard windows: comb truncated at n < N (level) vs true Lambda to n <= 20000: identical by support (A = 0 for
     n >= N); checked numerically.
  D1' doubled windows (Lean's WindowPositive convention: g supported in |w| < log N, the comb reaches n < N^2):
     comb (a) truncated at n < N, (b) true Lambda to n <= 20000, (c) true Lambda to n < N^2 (complete).
  D2 nested cosine basis: kappa of the leading k x k block, k = 1..16.
Usage: python3 pontryagin_windows.py   -> pontryagin_windows.json (and the log on stdout)
"""
import os, sys, json, math, time, importlib.util
import numpy as np
from scipy.linalg import eigh

HERE = os.path.dirname(os.path.abspath(__file__))
JW = os.path.join(HERE, '..', 'joint_weil')
spec = importlib.util.spec_from_file_location('joint_weil', os.path.join(JW, 'joint_weil.py'))
jw = importlib.util.module_from_spec(spec); spec.loader.exec_module(jw)
LEVELS = (5003, 20021, 50021)
RES = {'lo': (4001, 600), 'hi': (8001, 1200)}
T0 = time.time()


def say(*a):
    print('[%7.1fs]' % (time.time() - T0), *a, flush=True)


# ------------------------------------------------------------------ true Lambda (direct, from the Euler products)
def true_lambdas(nmax):
    sieve = np.ones(nmax + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]: sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0]
    vm = np.zeros(nmax + 1); eta = np.zeros(nmax + 1); z0 = np.zeros(nmax + 1)
    for q in primes:
        q = int(q); lq = math.log(q)
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            vm[n] = lq
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            eta[n] = te * lq
            chi = 0 if q == 3 else (1 if q % 3 == 1 else (-1) ** k)
            z0[n] = (1 + chi) * lq
            k += 1; n *= q
    j, n = 1, 4                    # P = 1 + 2 4^-s
    while n <= nmax:
        z0[n] += (-1) ** (j - 1) * 2 ** j * math.log(4); j += 1; n *= 4
    c = [0.0, -1.0]                # R: -R'/R = log3 * u(6u-1)/(1-u+3u^2) = log3 * sum c_j u^j, u = 3^-s
    Nn = {1: -1.0, 2: 6.0}
    j, n = 1, 3
    while n <= nmax:
        if j >= 2:
            c.append(Nn.get(j, 0.0) + c[j - 1] - 3 * c[j - 2])
        z0[n] += c[j] * math.log(3); j += 1; n *= 3
    return {'zeta': vm, 'eta': eta, 'Z0': z0}


# ------------------------------------------------------------------ forms on a window
def combs(win, lamd, nmax_by_key):
    """lamd: key -> full Lambda array (index n); comb for each key with n <= nmax_by_key[key] and log n < win.L."""
    out = {k: np.zeros((win.M, win.M)) for k in lamd}
    top = min(max(nmax_by_key.values()), int(math.ceil(math.exp(win.L))))
    for n in range(2, top + 1):
        if math.log(n) >= win.L: break
        ls = {k: (lamd[k][n] if n <= nmax_by_key[k] and n < len(lamd[k]) else 0.0) for k in lamd}
        if all(v == 0.0 for v in ls.values()): continue
        A = win.A(math.log(n))
        for k, v in ls.items():
            if v != 0.0: out[k] += v / math.sqrt(n) * A
    return {k: 2 * v for k, v in out.items()}


def make_window(L, kind, res):
    nw, ntgl = RES[res]
    jw.NT_GL = ntgl
    return jw.Window(L, kind, nw=nw)


def inertia(ev, tol):
    return [int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol))]


def analyse_forms(Fl, Fh, winh, label):
    """Fl, Fh: dict name -> matrix at lo / hi resolution. Returns per-form spectra, inertia, lowest eigvec data."""
    Nm = winh.Nm
    condN = float(np.linalg.cond(Nm))
    out = {'cond_Nm': condN}
    mnorm2 = winh.L / 2 + math.sinh(winh.L / 2)           # ||cosh(w/2) 1_[-L/2,L/2]||^2
    pole_span = float(winh.M0 @ np.linalg.solve(Nm, winh.M0))   # M0^T Nm^-1 M0 = ||proj_span cosh||^2
    for k in Fh:
        evh, V = jw.geig(Fh[k], Nm)
        evl = jw.geig(Fl[k], winh_lo_Nm[label])[0]
        dev = float(np.max(np.abs(evh - evl)))
        tol = max(100 * dev, 1e-15 * condN * float(np.max(np.abs(evh))))
        v = V[:, 0]                                           # Nm-normalised: ||f_v|| = 1
        m0v = float(winh.M0 @ v)
        out[k] = {'eig': evh.tolist(), 'eig_lo': evl.tolist(), 'res_dev': dev, 'tol': tol,
                  'inertia': inertia(evh, tol),
                  'lowest': float(evh[0]),
                  'lowest_cos_mirror_window': abs(m0v) / math.sqrt(mnorm2),     # <f_v, cosh 1_win>/(|f_v||cosh 1_win|)
                  'lowest_cos_mirror_span': abs(m0v) / math.sqrt(pole_span),    # vs the span projection of cosh
                  'lowest_pole_rayleigh': 2 * m0v ** 2}
    out['pole_span_max_rayleigh'] = 2 * pole_span
    out['mirror_in_span_fraction'] = pole_span / mnorm2
    return out


winh_lo_Nm = {}


def standard(p, kind):
    N, ns, lam, _ = jw.load_lambda(p)
    L = math.log(N)
    TL = true_lambdas(20000)
    # gate: the Brandt rows equal the true Lambda on the window
    gate = {'Z0 row vs true max|diff| n<N': float(np.max(np.abs(lam['0'] - TL['Z0'][2:N]))),
            'eta row vs true': float(np.max(np.abs(lam['1'] - TL['eta'][2:N]))),
            'etabar row vs true': float(np.max(np.abs(lam['2'] - TL['eta'][2:N])))}
    F = {}
    wins = {}
    for res in ('lo', 'hi'):
        win = make_window(L, kind, res); wins[res] = win
        K108 = win.arch108(); Kz = win.archzeta()
        rowlam = {'Z0': np.concatenate([[0, 0], lam['0']]), 'eta': np.concatenate([[0, 0], lam['1']]),
                  'etabar': np.concatenate([[0, 0], lam['2']]), 'zeta': TL['zeta']}
        C = combs(win, rowlam, {k: N - 1 for k in rowlam})
        Q = {'Z0': K108 - C['Z0'], 'zeta': Kz - C['zeta'], 'eta': K108 - C['eta'], 'etabar': K108 - C['etabar']}
        Q['eta+etabar'] = Q['eta'] + Q['etabar']
        Q['H = Z0+eta+etabar'] = Q['Z0'] + Q['eta'] + Q['etabar']
        Q['W_Z0 (pole in)'] = Q['Z0'] + win.pole
        Q['W_zeta (pole in)'] = Q['zeta'] + win.pole
        Q['W_H (pole in)'] = Q['H = Z0+eta+etabar'] + win.pole
        if res == 'hi':
            # D1: true Lambda to 20000 (A(log n) = 0 for n >= N, so identical); computed, not assumed
            Ct = combs(win, {'Z0': TL['Z0'], 'eta': TL['eta'], 'zeta': TL['zeta']}, {'Z0': 20000, 'eta': 20000, 'zeta': 20000})
            gate['D1 standard: max|comb_true20000 - comb_window| Z0'] = float(np.max(np.abs(Ct['Z0'] - C['Z0'])))
            gate['D1 standard: ... eta'] = float(np.max(np.abs(Ct['eta'] - C['eta'])))
            gate['D1 standard: ... zeta'] = float(np.max(np.abs(Ct['zeta'] - C['zeta'])))
        F[res] = Q
    label = 'std_%s_%d' % (kind, p)
    win = wins['hi']
    winh_lo_Nm[label] = wins['lo'].Nm          # lo-resolution eigenvalues are taken against the lo-resolution Nm
    out = analyse_forms(F['lo'], F['hi'], win, label)
    out['gate'] = gate
    out['N'] = N; out['L'] = L; out['M'] = win.M
    # joint_weil reproduction: W_0 = pole + arch108 - comb_0 ; compare with joint_weil.json
    ref = json.load(open(os.path.join(JW, 'joint_weil.json')))['levels']['%s_%d' % (kind, p)]['eig']
    out['gate']['W_Z0 lowest vs joint_weil.json'] = [out['W_Z0 (pole in)']['eig'][0], ref['W_0'][0]]
    out['gate']['W_H lowest vs joint_weil.json'] = [out['W_H (pole in)']['eig'][0], ref['W_joint'][0]]
    # D2 nested cosine basis
    if kind == 'cosine':
        nest = {}
        for k in ['Z0', 'zeta', 'eta', 'eta+etabar', 'H = Z0+eta+etabar']:
            rows = []
            for m in range(1, win.M + 1):
                evh = jw.geig(F['hi'][k][:m, :m], win.Nm[:m, :m])[0]
                evl = jw.geig(F['lo'][k][:m, :m], wins['lo'].Nm[:m, :m])[0]
                tol = max(100 * float(np.max(np.abs(evh - evl))), 1e-15 * float(np.linalg.cond(win.Nm[:m, :m])) * float(np.max(np.abs(evh))))
                rows.append({'m': m, 'inertia': inertia(evh, tol), 'lowest': float(evh[0]),
                             'second': float(evh[1]) if m > 1 else None, 'tol': tol})
            nest[k] = rows
        out['nested'] = nest
    return out


def doubled(p, kind):
    """D1': g supported in |w| < log N (Window(2 log N)); comb sees n < N^2."""
    N, ns, lam, _ = jw.load_lambda(p)
    L2 = 2 * math.log(N)
    nmax = N * N
    TL = true_lambdas(nmax)
    F = {}
    wins = {}
    for res in ('lo', 'hi'):
        win = make_window(L2, kind, res); wins[res] = win
        K108 = win.arch108(); Kz = win.archzeta()
        lamd = {'Z0': TL['Z0'], 'eta': TL['eta'], 'zeta': TL['zeta']}
        variants = {'truncN': N - 1, 'true20000': 20000, 'trueN2': nmax}
        Q = {}
        # one pass over n up to N^2: accumulate the three truncations at once
        acc = {(v, k): np.zeros((win.M, win.M)) for v in variants for k in lamd}
        for n in range(2, nmax + 1):
            if math.log(n) >= win.L: break
            if lamd['Z0'][n] == 0 and lamd['eta'][n] == 0 and lamd['zeta'][n] == 0: continue
            A = win.A(math.log(n)) / math.sqrt(n)
            for v, top in variants.items():
                if n <= top:
                    for k in lamd:
                        if lamd[k][n] != 0: acc[(v, k)] += lamd[k][n] * A
        for v in variants:
            Q['Z0 ' + v] = K108 - 2 * acc[(v, 'Z0')]
            Q['zeta ' + v] = Kz - 2 * acc[(v, 'zeta')]
            Q['eta ' + v] = K108 - 2 * acc[(v, 'eta')]
            Q['H ' + v] = Q['Z0 ' + v] + 2 * Q['eta ' + v]       # etabar = eta (true Lambda identical)
            Q['W_Z0 (pole in) ' + v] = Q['Z0 ' + v] + win.pole
            Q['W_zeta (pole in) ' + v] = Q['zeta ' + v] + win.pole
        F[res] = Q
        say('  doubled p=%d %s res=%s done' % (p, kind, res))
    label = 'dbl_%s_%d' % (kind, p)
    winh_lo_Nm[label] = wins['lo'].Nm
    out = analyse_forms(F['lo'], F['hi'], wins['hi'], label)
    out['N'] = N; out['L_window_length'] = L2; out['comb_reach'] = nmax; out['M'] = wins['hi'].M
    if kind == 'cosine':
        nest = {}
        for k in ['Z0 trueN2', 'zeta trueN2', 'eta trueN2', 'H trueN2', 'Z0 truncN', 'zeta truncN', 'eta truncN', 'H truncN']:
            rows = []
            for m in range(1, wins['hi'].M + 1):
                evh = jw.geig(F['hi'][k][:m, :m], wins['hi'].Nm[:m, :m])[0]
                evl = jw.geig(F['lo'][k][:m, :m], wins['lo'].Nm[:m, :m])[0]
                tol = max(100 * float(np.max(np.abs(evh - evl))), 1e-15 * float(np.linalg.cond(wins['hi'].Nm[:m, :m])) * float(np.max(np.abs(evh))))
                rows.append({'m': m, 'inertia': inertia(evh, tol), 'lowest': float(evh[0]), 'tol': tol})
            nest[k] = rows
        out['nested'] = nest
    return out


def check_true_lambda():
    TL = true_lambdas(2000)
    d = json.load(open(os.path.join(JW, 'lambda_50021.json')))
    e = np.array(d['direct_eta_float_to_nmax']); z = np.array(d['direct_0_float_to_nmax'])
    n = min(len(e), 2001)
    return {'max|eta_true - direct_eta| n<=%d' % (n - 1): float(np.max(np.abs(TL['eta'][2:n] - e[2:n]))),
            'max|Z0_true - direct_0| n<=%d' % (n - 1): float(np.max(np.abs(TL['Z0'][2:n] - z[2:n])))}


if __name__ == '__main__':
    out = {'conventions': __doc__}
    out['true_lambda_check'] = check_true_lambda()
    say('true Lambda vs joint_weil direct lists:', out['true_lambda_check'])
    out['standard'] = {}
    for kind in ('thesis', 'cosine'):
        for p in LEVELS:
            r = standard(p, kind)
            out['standard']['%s_%d' % (kind, p)] = r
            say('=== standard p=%d N=%d L=%.4f %s M=%d cond(Nm)=%.2e' % (p, r['N'], r['L'], kind, r['M'], r['cond_Nm']))
            say('   gate', r['gate'])
            for k in r:
                if isinstance(r[k], dict) and 'inertia' in r[k]:
                    e = r[k]
                    say('   %-22s inertia(+,0,-)=%s tol=%.1e  low=%+.6e  2nd=%+.6e  cos(mirror,win)=%.4f cos(mirror,span)=%.4f' %
                        (k, e['inertia'], e['tol'], e['eig'][0], e['eig'][1], e['lowest_cos_mirror_window'], e['lowest_cos_mirror_span']))
            if 'nested' in r:
                for k, rows in r['nested'].items():
                    say('   nested %-20s kappa(m)= %s' % (k, [x['inertia'][2] for x in rows]))
    json.dump(out, open(os.path.join(HERE, 'pontryagin_windows.json'), 'w'), indent=1, default=float)
    out['doubled'] = {}
    for kind in ('thesis', 'cosine'):
        for p in LEVELS:
            r = doubled(p, kind)
            out['doubled']['%s_%d' % (kind, p)] = r
            say('=== doubled p=%d N=%d window length %.4f %s comb reach n<%d cond(Nm)=%.2e' % (p, r['N'], r['L_window_length'], kind, r['comb_reach'], r['cond_Nm']))
            for k in r:
                if isinstance(r[k], dict) and 'inertia' in r[k]:
                    e = r[k]
                    say('   %-26s inertia(+,0,-)=%s tol=%.1e  low=%+.6e  2nd=%+.6e' % (k, e['inertia'], e['tol'], e['eig'][0], e['eig'][1]))
            if 'nested' in r:
                for k, rows in r['nested'].items():
                    say('   nested %-14s kappa(m)= %s' % (k, [x['inertia'][2] for x in rows]))
            json.dump(out, open(os.path.join(HERE, 'pontryagin_windows.json'), 'w'), indent=1, default=float)
    say('saved pontryagin_windows.json')
