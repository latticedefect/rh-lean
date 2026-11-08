# magic_transport_untapered
# PROPOSAL (registered before any computation; full text in
# compute/receipts/2026-11-08_magic_transport_untapered/proposal.md)
# QUESTION: with script 160's taper removed, is the transported dim-8 magic function's image orthogonal to the
# certified minimiser v at x = 5 and x = 13?  HYPOTHESIS S: overlap < 0.01 at both levels.  REFUTED: overlap >= 0.1 at
# either level.  Gates G1-G4 as in the proposal.
#
# Window machinery (q-series, FGD_safe, A_kernel, gRadial, EVEN6, M01, corr6, A6sym, teeth_for, arch_entry,
# build_blocks, unit, ray) is copied from intake/raw/thesis_rh/sage/160_profile_transport.sage (read in full).
# New: g on 0 < u < 2 from the port's AnotherIntegral formulas (see proposal for file:line).
import sys, os, json, time, platform, subprocess
import mpmath as mp
from numpy.polynomial.legendre import leggauss
from sympy import divisor_sigma, primefactors

mp.mp.dps = 25
PI = mp.pi
T0 = time.time()
NTERMS = 24
THETA_N = 16
_SIG1 = [int(divisor_sigma(n, 1)) if n > 0 else 0 for n in range(NTERMS + 1)]
_SIG3 = [int(divisor_sigma(n, 3)) if n > 0 else 0 for n in range(NTERMS + 1)]
_SIG5 = [int(divisor_sigma(n, 5)) if n > 0 else 0 for n in range(NTERMS + 1)]


def _eis(t, sig, c0, c):
    q = mp.e ** (-2 * mp.pi * t); s = mp.mpf(0); qn = q
    for n in range(1, NTERMS + 1):
        s += sig[n] * qn; qn *= q
    return c0 + c * s


def E2(t): return _eis(t, _SIG1, 1, -24)
def E4(t): return _eis(t, _SIG3, 1, 240)
def E6(t): return _eis(t, _SIG5, 1, -504)


def Th2(t): return sum(mp.e ** (-mp.pi * t * (n + mp.mpf(1) / 2) ** 2) for n in range(-THETA_N, THETA_N + 1))
def Th3(t): return sum(mp.e ** (-mp.pi * t * n ** 2) for n in range(-THETA_N, THETA_N + 1))
def Th4(t): return sum((-1) ** n * mp.e ** (-mp.pi * t * n ** 2) for n in range(-THETA_N, THETA_N + 1))


def Delta(t):
    q = mp.e ** (-2 * mp.pi * t); p = mp.mpf(1); qn = q
    for n in range(1, NTERMS + 1):
        p *= (1 - qn) ** 24; qn *= q
    return q * p


def AE(t): return E2(t) * E4(t) - E6(t)


c_const = 18 / PI ** 2


def FGD_safe(s):
    """(F(is), G(is), Delta(is)) for any s > 0, series summed at argument >= 1 (160 verbatim)."""
    if s >= 1:
        H2, H4 = Th2(s) ** 4, Th4(s) ** 4
        return AE(s) ** 2, H2 ** 3 * (2 * H2 ** 2 + 5 * H2 * H4 + 5 * H4 ** 2), Delta(s)
    t = 1 / s
    AEt, E4t, H2t, H4t, Dt = AE(t), E4(t), Th2(t) ** 4, Th4(t) ** 4, Delta(t)
    F_s = t ** 12 * AEt ** 2 - (12 / mp.pi) * t ** 11 * AEt * E4t + (36 / mp.pi ** 2) * t ** 10 * E4t ** 2
    G_s = t ** 10 * H4t ** 3 * (2 * H4t ** 2 + 5 * H4t * H2t + 5 * H2t ** 2)
    return F_s, G_s, t ** 12 * Dt


def A_kernel(t):
    F_s, G_s, D_s = FGD_safe(1 / t)
    return -(t ** 2) * (F_s + (18 / mp.pi ** 2) * G_s) / D_s


def gRadial(u):
    """160's Laplace route, u > 2."""
    f = lambda t: A_kernel(t) * mp.e ** (-mp.pi * u * t)
    I = mp.quad(f, [mp.mpf('1e-8'), mp.mpf('0.1'), 1, 3, 8, 20, 50, 120, mp.inf])
    return (mp.pi / 2160) * mp.sin(mp.pi * u / 2) ** 2 * I


# ---------- the continuation (new) ----------
def H234(t):
    """(H2, H3, H4) at z = it for any t > 0 (Jacobi: Th2(it)=t^-1/2 Th4(i/t), Th3 self, Th4(it)=t^-1/2 Th2(i/t))."""
    if t >= 1:
        return Th2(t) ** 4, Th3(t) ** 4, Th4(t) ** 4
    s = 1 / t
    return s ** 2 * Th4(s) ** 4, s ** 2 * Th3(s) ** 4, s ** 2 * Th2(s) ** 4


def phi0_at_i_over_t(t):
    F_s, _, D_s = FGD_safe(1 / t)
    return F_s / D_s


def psiI_at_it(t):
    H2, H3, H4 = H234(t)
    return 128 * ((H3 + H4) / H2 ** 2 + (H4 - H2) / H3 ** 2)


TCUT = [mp.mpf(0), mp.mpf('0.1'), 1, 3, 8, 14]


def a_prime_over_4i(u):
    f = lambda t: (t ** 2 * phi0_at_i_over_t(t) - 36 / mp.pi ** 2 * mp.e ** (2 * mp.pi * t)
                   + 8640 / mp.pi * t - 18144 / mp.pi ** 2) * mp.e ** (-mp.pi * u * t)
    I = mp.quad(f, TCUT)
    return mp.sin(mp.pi * u / 2) ** 2 * (36 / (mp.pi ** 3 * (u - 2)) - 8640 / (mp.pi ** 3 * u ** 2)
                                          + 18144 / (mp.pi ** 3 * u) + I)


def b_prime_over_m4i(u):
    f = lambda t: (psiI_at_it(t) - 144 - mp.e ** (2 * mp.pi * t)) * mp.e ** (-mp.pi * u * t)
    I = mp.quad(f, TCUT)
    return mp.sin(mp.pi * u / 2) ** 2 * (144 / (mp.pi * u) + 1 / (mp.pi * (u - 2)) + I)


def g_cont(u):
    """g = (pi i/8640) a' - (i/(240 pi)) b', a' = 4i * a_prime_over_4i, b' = -4i * b_prime_over_m4i (real)."""
    with mp.workdps(60):
        u = mp.mpf(u)
        a = 4 * mp.mpc(0, 1) * a_prime_over_4i(u)
        b = -4 * mp.mpc(0, 1) * b_prime_over_m4i(u)
        g = (mp.pi * mp.mpc(0, 1) / 8640) * a - (mp.mpc(0, 1) / (240 * mp.pi)) * b
        return +g.real, +g.imag


# ---------- window machinery (160 verbatim) ----------
EVEN6 = [1, 3, 5, 7, 9, 11]
NM = len(EVEN6)
HALF = mp.mpf(1) / 2
EPS_ARCH = mp.mpf('1e-10')
LOG2 = mp.log(2)
MARGIN = mp.mpf('0.02')


def a_k_of(k, L): return mp.pi * k / L
def phi_k(k, w, L): return mp.sqrt(2 / L) * mp.sin(a_k_of(k, L) * (w + L / 2))


def M01(k, c, L):
    a = a_k_of(k, L)
    return mp.sqrt(2 / L) * mp.e ** (-c * L / 2) * a * (1 - (-1) ** k * mp.e ** (c * L)) / (a * a + c * c)


def corr6(i, j, t, L):
    ai, aj = a_k_of(i, L), a_k_of(j, L)
    U = L - t; d, ssum = ai - aj, ai + aj; ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A6sym(i, j, u, L): return (corr6(i, j, u, L) + corr6(j, i, u, L)) / 2


def is_prime_power(n):
    return n >= 2 and len(primefactors(n)) == 1


def teeth_for(X, L):
    return [(n, mp.log(n), mp.log(primefactors(n)[0])) for n in range(2, X + 1)
            if is_prime_power(n) and mp.log(n) < L]


def arch_entry(i, j, sigma_, L):
    A0 = A6sym(i, j, mp.mpf(0), L); s1, s2 = sigma_, 1 - sigma_

    def f(u):
        K = (mp.e ** (-s1 * u) + mp.e ** (-s2 * u)) / 2
        return (mp.e ** (-2 * u) * A0 - K * A6sym(i, j, u, L)) / (1 - mp.e ** (-2 * u))
    core = mp.quad(f, [EPS_ARCH, L])
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + f(EPS_ARCH) * EPS_ARCH) - A0 * mp.log(1 - mp.e ** (-2 * L))


def build_blocks(sigma_, X, L, teeth):
    legA = {k: M01(k, sigma_ - 1, L) for k in EVEN6}; legB = {k: M01(k, sigma_, L) for k in EVEN6}
    P, C, A = mp.zeros(NM, NM), mp.zeros(NM, NM), mp.zeros(NM, NM)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            P[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in teeth:
        wgt = lam * (mp.mpf(n) ** (-sigma_) + mp.mpf(n) ** (sigma_ - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, NM):
                cc = A6sym(ki, EVEN6[J], ln, L); C[I, J] += wgt * cc
                if I != J:
                    C[J, I] += wgt * cc
    for I, ki in enumerate(EVEN6):
        for J in range(I, NM):
            val = arch_entry(ki, EVEN6[J], sigma_, L); A[I, J] += val
            if I != J:
                A[J, I] += val
    return P, C, A


def unit(v):
    n = mp.sqrt(sum(x * x for x in v)); return [x / n for x in v]


def ray(v, M): return float(sum(v[i] * sum(M[i, j] * v[j] for j in range(NM)) for i in range(NM)))


GL_N = 48
_gn, _gw = leggauss(GL_N)


def gl_on(a, b):
    return ([mp.mpf(float(x)) * (b - a) / 2 + (a + b) / 2 for x in _gn],
            [mp.mpf(float(w)) * (b - a) / 2 for w in _gw])


def project(nodes, weights, hv, L, M, v_cert, m0v):
    cvec = [2 * sum(wt * h * phi_k(k, w, L) for w, h, wt in zip(nodes, hv, weights)) for k in EVEN6]
    n2 = 2 * sum(wt * h * h for h, wt in zip(hv, weights))
    cn = mp.sqrt(sum(x * x for x in cvec)); vp = unit(cvec)
    modes = {int(k): float(abs(vp[i])) for i, k in enumerate(EVEN6)}
    return {'W': ray(vp, M), 'capture': float(cn * cn / n2),
            'overlap_v': float(abs(sum(a * b for a, b in zip(vp, v_cert)))),
            'overlap_m0': float(abs(sum(a * b for a, b in zip(vp, m0v)))),
            'overlap_modes': modes, 'max_single_mode_overlap': max(modes.values()),
            'c_k': {str(k): float(c) for k, c in zip(EVEN6, cvec)}}


def main():
    out = sys.argv[1]; os.makedirs(os.path.join(out, 'data'), exist_ok=True)
    res = {'gates': {}, 'levels': {}}
    print('== gates'); sys.stdout.flush()
    g2 = {}
    for u in ['2.5', '3', '4.84', '6']:
        gc, gi = g_cont(u); gl = gRadial(mp.mpf(u))
        g2[u] = {'g_cont': float(gc), 'g_imag': float(gi), 'gRadial': float(gl), 'diff': float(abs(gc - gl))}
        print('  G2 u=%s cont=%s laplace=%s diff=%s imag=%s' % (u, mp.nstr(gc, 15), mp.nstr(gl, 15),
                                                            mp.nstr(abs(gc - gl), 3), mp.nstr(gi, 3))); sys.stdout.flush()
    res['gates']['G2'] = {'pass': all(v['diff'] < 1e-10 for v in g2.values()), 'data': g2}
    g0, _ = g_cont('1e-4'); print('  G3 g(1e-4) =', mp.nstr(g0, 12))
    res['gates']['G3'] = {'pass': bool(abs(g0 - 1) < 1e-3), 'g_1e-4': float(g0)}
    z4, _ = g_cont(4); z6, _ = g_cont(6)
    gm, _ = g_cont(mp.mpf(2) - mp.mpf('1e-6')); gp, _ = g_cont(mp.mpf(2) + mp.mpf('1e-6'))
    print('  G4 g(4)=%s g(6)=%s g(2-)=%s g(2+)=%s' % tuple(mp.nstr(x, 6) for x in (z4, z6, gm, gp)))
    res['gates']['G4'] = {'pass': bool(abs(z4) < 1e-10 and abs(z6) < 1e-10 and abs(gm - gp) < 1e-4),
                          'g4': float(z4), 'g6': float(z6), 'g2m': float(gm), 'g2p': float(gp)}
    prof = {}
    for X, ref in [(5, {'W': 0.639, 'overlap_v': 7.4e-5}), (13, {'W': 0.185, 'overlap_v': 2.7e-3})]:
        print('== level x=%d' % X); sys.stdout.flush()
        L = mp.log(X)
        P, C, A = build_blocks(HALF, X, L, teeth_for(X, L)); M = P - C + A
        E0, V0 = mp.eigsy(M); o = sorted(range(NM), key=lambda i: E0[i])
        v_cert = unit([V0[r, o[0]] for r in range(NM)]); m0v = unit([M01(k, -HALF, L) for k in EVEN6])
        # control: 160's tapered transport, 160's Laplace route
        a, b = LOG2 + MARGIN, L / 2
        nd, wt = gl_on(a, b)
        hv = [mp.sin(mp.pi * (w - a) / (b - a)) ** 2 * gRadial(mp.e ** w) * mp.e ** (w / 4) for w in nd]
        ctl = project(nd, wt, hv, L, M, v_cert, m0v)
        ok = (abs(ctl['W'] - ref['W']) / ref['W'] < 0.05 and abs(ctl['overlap_v'] - ref['overlap_v']) / ref['overlap_v'] < 0.05)
        print('  control W=%.6g overlap_v=%.4g capture=%.4g  (160: W=%g overlap=%g) %s'
              % (ctl['W'], ctl['overlap_v'], ctl['capture'], ref['W'], ref['overlap_v'], 'ok' if ok else 'MISMATCH'))
        sys.stdout.flush()
        # untapered: g on all of |w| <= L/2 (u = e^|w| in [1, sqrt x])
        nd, wt = gl_on(mp.mpf(0), L / 2)
        gvals = [g_cont(mp.e ** w)[0] for w in nd]
        hv = [g * mp.e ** (w / 4) for g, w in zip(gvals, nd)]
        unt = project(nd, wt, hv, L, M, v_cert, m0v)
        print('  UNTAPERED W=%.6g overlap_v=%.6g overlap_m0=%.4g capture=%.4g max_mode=%.4g'
              % (unt['W'], unt['overlap_v'], unt['overlap_m0'], unt['capture'], unt['max_single_mode_overlap']))
        print('  modes: ' + ' '.join('k=%d:%.4f' % (k, v) for k, v in unt['overlap_modes'].items())); sys.stdout.flush()
        res['levels'][str(X)] = {'control': ctl, 'control_ok': ok, 'untapered': unt,
                                 'lambda_min': float(E0[o[0]]), 'v_cert': [float(x) for x in v_cert]}
        prof[str(X)] = [[float(w), float(g)] for w, g in zip(nd, gvals)]
    gates = all(res['gates'][k]['pass'] for k in ['G2', 'G3', 'G4']) and all(
        res['levels'][x]['control_ok'] for x in ['5', '13'])
    ov = [res['levels'][x]['untapered']['overlap_v'] for x in ['5', '13']]
    if not gates:
        verdict, why = 'inconclusive', 'a gate failed; the run is void by the registered rule'
    elif max(ov) >= 0.1:
        verdict, why = 'negative', 'overlap >= 0.1 at a level: the taper confound, no selection rule (S refuted)'
    elif max(ov) < 0.01:
        verdict, why = 'positive', 'overlap < 0.01 at both levels: the selection-rule reading S holds at these levels'
    else:
        verdict, why = 'inconclusive', 'overlap in [0.01, 0.1)'
    res['verdict'] = verdict; res['runtime_s'] = time.time() - T0
    json.dump(res, open(os.path.join(out, 'data', 'results.json'), 'w'), indent=1)
    json.dump(prof, open(os.path.join(out, 'data', 'g_profile.json'), 'w'))
    L5, L13 = res['levels']['5'], res['levels']['13']
    lines = ['# magic_transport_untapered — results', '', 'VERDICT: ' + verdict, '', why + '.', '',
             '| gate | pass |', '|---|---|'] + ['| %s | %s |' % (k, res['gates'][k]['pass']) for k in ['G2', 'G3', 'G4']] + [
             '| G1 control x=5 | %s |' % L5['control_ok'], '| G1 control x=13 | %s |' % L13['control_ok'], '',
             '| x | transport | W | overlap with v | overlap with m0 | capture | max single mode |', '|---|---|---|---|---|---|---|']
    for X, Lx in [('5', L5), ('13', L13)]:
        for name in ['control', 'untapered']:
            d = Lx[name]
            lines.append('| %s | %s | %.6g | %.6g | %.4g | %.4g | %.4g |' % (X, name, d['W'], d['overlap_v'], d['overlap_m0'],
                                                                         d['capture'], d['max_single_mode_overlap']))
    lines += ['', 'G2 (continuation vs Laplace route, u > 2): max diff %.3g; G3 g(1e-4) = %.10g; G4 g(4) = %.3g, g(6) = %.3g, '
              'g(2 - 1e-6) = %.8g, g(2 + 1e-6) = %.8g.' % (max(v['diff'] for v in res['gates']['G2']['data'].values()),
                                                           res['gates']['G3']['g_1e-4'], res['gates']['G4']['g4'],
                                                           res['gates']['G4']['g6'], res['gates']['G4']['g2m'], res['gates']['G4']['g2p'])]
    open(os.path.join(out, 'RESULTS.md'), 'w').write('\n'.join(lines) + '\n')
    commit = subprocess.run(['git', 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True).stdout.strip()
    run = ['# magic_transport_untapered — run', '', '## Proposal',
           '- QUESTION: with script 160\'s taper removed, is the transported dim-8 magic function\'s image orthogonal to the certified minimiser at x = 5, 13?',
           '- HYPOTHESIS: registered in `proposal.md` before any computation: S, overlap < 0.01 at both levels; refuted by overlap >= 0.1 at either.',
           '- NODES: RH_Hammer_WeilCohnElkies_riemannHypothesis_of_magicP (context only; no statement edited)', '',
           '## Environment',
           'Command: `sage -python compute/sage/magic_transport/magic_transport.py %s`' % out,
           'Python %s, mpmath %s (mp.dps 25 blocks, 60 profile)' % (platform.python_version(), mp.__version__),
           'Machine: %s' % platform.platform(), 'Repository commit at the run: %s' % commit,
           'Wall time: %.0f s' % res['runtime_s']]
    open(os.path.join(out, 'RUN.md'), 'w').write('\n'.join(run) + '\n')
    print('VERDICT:', verdict)


if __name__ == '__main__':
    main()
