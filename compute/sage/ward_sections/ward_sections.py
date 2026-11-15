# ward_sections.py -- exp ward_sections (registered 2026-11-14, compute/receipts/2026-11-14_ward_sections/proposal.md).
# The Ward-corrected Grassmann product R_P(s) = prod_{p<=P}(1 - p^-s) * exp(-E1((s-1) log P)) in the norm of the sections
# door (intake RH.Sections).  The counterterm is the entire function that equals exp(li(P^{1-s})) on Re s > 1 (there
# li(P^{1-s}) = Ei((1-s) log P) = -E1((s-1) log P)); on Re s < 1 it is MINUS exp of the principal Ei((1-s) log P), which
# is what makes R_P -> 1/zeta (zeta < 0 on (0, 1)).  The proposal's formula does not say which branch; a smoke run at
# unregistered P with the principal branch gave zeta R_P -> -1 and was corrected before this script was committed.
# Computed: J_sigma(P) = (1/2pi) int |K GammaR(s) (zeta(s) R_P(s) - 1)|^2 dt on Re s = sigma, the raw
# product likewise, the door's certificate height, and the controls C1-C4 of the proposal.
#
# Usage (repository root):  sage -python compute/sage/ward_sections/ward_sections.py OUTDIR [smoke]
# Writes OUTDIR/results.json and prints a log.  `smoke` runs P = 50, 500 on a coarse grid (not registered values) to test
# the code only.
import os, sys, json, math, time
import numpy as np
import mpmath as mp
from scipy.special import loggamma, exp1, expi
from scipy.integrate import quad
from multiprocessing import Pool

mp.mp.dps = 20
K = 2.0 ** 0.25 / 2.0
GAMMA1 = 14.134725141734693
SIGMAS = [0.5, 0.55, 0.6, 0.7, 0.75, 0.8, 0.85, 0.9, 0.95]
PS = [10 ** 2, 10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6]
STRIPS = [(0.6, 0.9), (0.55, 0.95), (0.7, 0.9), (0.75, 0.85)]
T_MAIN, H_MAIN = 50.0, 0.002
T_POINTS = [0.0, 2.0, 5.0, 10.0, GAMMA1, 20.0]


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0].astype(np.float64)


def gammaR(s):
    """pi^{-s/2} Gamma(s/2) for a complex array."""
    return np.exp(-(s / 2.0) * math.log(math.pi) + loggamma(s / 2.0))


def exp_ei(z):
    """exp(Ei(z)) for a complex array with Re z > 0 (entire in z): -exp(-E1(-z)) off the real axis, exp(Ei(x)) on it."""
    z = np.asarray(z, dtype=np.complex128)
    out = np.empty_like(z)
    real = (z.imag == 0.0)
    out[real] = np.exp(expi(z.real[real]))
    out[~real] = -np.exp(-exp1(-z[~real]))
    return out


def exp_ei_mp(z):
    return complex(mp.exp(mp.ei(mp.mpc(z))))


def ward_counter(s, L):
    """exp(-E1((s-1) L)) for a complex array s with Re s < 1: minus exp of the principal Ei((1-s) L)."""
    return -exp_ei((1.0 - s) * L)


def ward_counter_mp(s, L):
    """The same by mpmath's E1 (principal branch; on its cut, at real s < 1, either side gives the same exponential)."""
    return complex(mp.exp(-mp.e1(mp.mpc((s - 1.0) * L))))


def trap(y, h):
    return h * (y.sum() - 0.5 * (y[0] + y[-1]))


def line_job(args):
    """J on the line Re s = sigma for each P of Ps (ascending): Ward, and raw if asked.  t in [0, T], step h; the
    integrand is even in t, so J = (1/2pi) * 2 * int_0^T = trap/pi."""
    sigma, T, h, Ps, want_raw, chunk = args
    t0 = time.time()
    t = np.arange(0.0, T + h / 2, h)
    s = sigma + 1j * t
    zeta = np.array([complex(mp.zeta(mp.mpc(sigma, float(tt)))) for tt in t])
    G2 = (K * np.abs(gammaR(s))) ** 2
    primes = primes_upto(max(Ps))
    logprod = np.zeros(len(t), dtype=np.complex128)
    out = {}
    i0 = 0
    for P in sorted(Ps):
        i1 = int(np.searchsorted(primes, P, side='right'))
        for j in range(i0, i1, chunk):
            ps = primes[j:min(j + chunk, i1)]
            E = np.exp(-1j * np.outer(t, np.log(ps)))
            E *= -(ps ** (-sigma))
            logprod += np.log1p(E).sum(axis=1)
        i0 = i1
        prod = np.exp(logprod)
        res = {}
        Fw = zeta * prod * ward_counter(s, math.log(P)) - 1.0
        res['J_ward'] = float(trap(G2 * np.abs(Fw) ** 2, h) / math.pi)
        if want_raw:
            Fr = zeta * prod - 1.0
            res['J_raw'] = float(trap(G2 * np.abs(Fr) ** 2, h) / math.pi)
        out[str(P)] = res
    return {'sigma': sigma, 'T': T, 'h': h, 'J': out, 'seconds': time.time() - t0}


def c4_job(args):
    """The earlier run's quantity (grassmann_ward item 3): mean of |R_P(sigma + iy)|^2 in the weight e^{-y^2} on [-6, 6]."""
    sigma, P, step = args
    y = np.arange(-6.0, 6.0 + step / 2, step)
    w = np.exp(-y ** 2)
    s = sigma + 1j * y
    primes = primes_upto(P)
    logprod = np.zeros(len(y), dtype=np.complex128)
    for j in range(0, len(primes), 1000):
        ps = primes[j:j + 1000]
        E = np.exp(-1j * np.outer(y, np.log(ps)))
        E *= -(ps ** (-sigma))
        logprod += np.log1p(E).sum(axis=1)
    R = np.exp(logprod) * ward_counter(s, math.log(P))
    return float((np.abs(R) ** 2 * w).sum() / w.sum())


def point_values(sigma, t, P, primes):
    """(|K GammaR(s)|^2, zeta(s) R_P(s) - 1, zeta(s) prod - 1) at s = sigma + it, by mpmath for zeta, Gamma and Ei."""
    s = complex(sigma, t)
    ps = primes[primes <= P]
    prod = complex(np.exp(np.log1p(-ps ** (-s)).sum()))
    z = complex(mp.zeta(mp.mpc(s)))
    g = complex(mp.power(mp.pi, -mp.mpc(s) / 2) * mp.gamma(mp.mpc(s) / 2))
    ee = ward_counter_mp(s, math.log(P))
    return (K * abs(g)) ** 2, z * prod * ee - 1.0, z * prod - 1.0


def mass(a, b, sg):
    return 1.0 / (2.0 * (sg - a)) + 1.0 / (2.0 * (b - sg))


def g2_at(sg, t):
    return (K * abs(complex(mp.power(mp.pi, -mp.mpc(sg, t) / 2) * mp.gamma(mp.mpc(sg, t) / 2)))) ** 2


def cert_height(a, b, sg, D2):
    """sup{t >= 0 : mass * D2 < |K GammaR(sg + it')|^2 for 0 <= t' <= t}; |GammaR(sg + it)| decreases in t >= 0."""
    thr = mass(a, b, sg) * D2
    if g2_at(sg, 0.0) <= thr:
        return 0.0
    lo, hi = 0.0, 1.0
    while g2_at(sg, hi) > thr:
        lo, hi = hi, 2.0 * hi
        if hi > 4096.0: return float('inf')
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if g2_at(sg, mid) > thr: lo = mid
        else: hi = mid
    return lo


# ---- C2: the raw section in the scale variable (the left side of RH.Sections.grass_periodizedReg) ----
def Preg(v):
    """P(v) = sum_{n>=1} xi(n v) - 2^{1/4}/(2v), xi(u) = 2^{1/4} exp(-pi u^2); theta inversion for v < 1."""
    if v >= 1.0:
        tot, n = 0.0, 1
        while True:
            term = math.exp(-math.pi * (n * v) ** 2)
            tot += term
            if term < 1e-40: break
            n += 1
        return 2.0 ** 0.25 * tot - K / v
    tot, n = 0.0, 1
    while True:
        term = math.exp(-math.pi * (n / v) ** 2)
        tot += term
        if term < 1e-40: break
        n += 1
    return 2.0 ** 0.25 * (tot / v - 0.5)


def squarefree_divisors(ps):
    divs = [(1, 1)]
    for p in ps:
        divs = divs + [(d * p, -m) for d, m in divs]
    return divs


def u_integral(ps, sigma):
    """int_0^inf (grass S P - xi)(u)^2 u^{2 sigma - 1} du, S = ps, in x = log u on [-30, 30] with the two tails added:
    f -> -2^{1/4} as u -> 0 and f = -K W / u up to Gaussian terms as u -> infinity, W = prod (1 - 1/p)."""
    divs = squarefree_divisors(ps)
    W = 1.0
    for p in ps: W *= (1.0 - 1.0 / p)

    def f(u):
        return sum(m * Preg(d * u) for d, m in divs) - 2.0 ** 0.25 * math.exp(-math.pi * u * u)

    def g(x):
        u = math.exp(x)
        return f(u) ** 2 * math.exp(2.0 * sigma * x)

    xlo, xhi = -30.0, 30.0
    tot = 0.0
    edges = [xlo] + [float(k) for k in range(-12, 13)] + [xhi]
    for lo, hi in zip(edges[:-1], edges[1:]):
        val, _ = quad(g, lo, hi, epsabs=0.0, epsrel=1e-11, limit=400)
        tot += val
    tail0 = 2.0 ** 0.5 * math.exp(2.0 * sigma * xlo) / (2.0 * sigma)
    tail1 = (K * W) ** 2 * math.exp((2.0 * sigma - 2.0) * xhi) / (2.0 - 2.0 * sigma)
    return tot + tail0 + tail1


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    Ps = [50, 500] if smoke else PS          # the smoke values are not registered levels
    T, H = (30.0, 0.01) if smoke else (T_MAIN, H_MAIN)
    res = {'smoke': smoke, 'K': K, 'T': T, 'h': H, 'Ps': Ps, 'sigmas': SIGMAS, 'strips': STRIPS}
    t_start = time.time()

    # C0: exp(Ei) by scipy's E1 against mpmath, on and off the real axis
    zs = [complex(x, y) for x in (0.3, 1.7, 6.9) for y in (0.0, -1e-9, -0.4, -13.0, -690.0)]
    c0 = max(abs(complex(exp_ei(np.array([z]))[0]) - exp_ei_mp(z)) / max(abs(exp_ei_mp(z)), 1e-300) for z in zs)
    res['C0_expEi_max_rel_diff'] = c0
    print('C0 exp(Ei): max relative difference scipy vs mpmath over %d points: %.3e' % (len(zs), c0), flush=True)
    assert c0 < 1e-9, 'exp(Ei) branch or accuracy problem'
    ss = [complex(sg, t) for sg in (0.55, 0.75, 0.95) for t in (0.0, 1e-9, 0.4, 13.0, 49.0)]
    c0b = max(abs(complex(ward_counter(np.array([z]), 9.2)[0]) - ward_counter_mp(z, 9.2)) / abs(ward_counter_mp(z, 9.2)) for z in ss)
    c0c = abs(ward_counter_mp(complex(1.0 + 1e-7, 0.0), 9.2) - ward_counter_mp(complex(1.0 - 1e-7, 0.0), 9.2))
    res['C0_counter_max_rel_diff'] = c0b; res['C0_counter_jump_across_s_eq_1'] = c0c
    print('C0 counterterm exp(-E1((s-1)L)): scipy vs mpmath max relative difference %.3e; jump across s = 1: %.3e' % (c0b, c0c), flush=True)
    assert c0b < 1e-9 and c0c < 1e-5, 'counterterm branch problem'

    jobs = [(sg, T, H, Ps, True, 200) for sg in SIGMAS]
    if not smoke:
        jobs += [(sg, 70.0, H_MAIN / 2, Ps, False, 100) for sg in (0.6, 0.9)]      # C3
    jobs_c2 = [(sg, T, H, [2, 3, 5, 7], True, 200) for sg in (0.6, 0.8)]            # C2, t side
    with Pool(processes=min(len(jobs) + len(jobs_c2) + 1, os.cpu_count() or 4)) as pool:
        r_main = pool.map_async(line_job, jobs)
        r_c2 = pool.map_async(line_job, jobs_c2)
        r_c4 = pool.map_async(c4_job, [(0.75, 10 ** 5 if smoke else 10 ** 7, 0.005)])
        main_out = r_main.get(); c2_out = r_c2.get(); c4_val = r_c4.get()[0]

    J = {}
    for o in main_out[:len(SIGMAS)]:
        J[o['sigma']] = o['J']
        print('line sigma=%.2f (%.0f s): ' % (o['sigma'], o['seconds']) +
              '  '.join('P=%s ward %.6e raw %.6e' % (P, v['J_ward'], v['J_raw']) for P, v in o['J'].items()), flush=True)
    res['J'] = {str(sg): J[sg] for sg in SIGMAS}

    # H1, H3, slopes
    h1 = {}
    for sg in SIGMAS:
        seq = [J[sg][str(P)]['J_ward'] for P in Ps]
        raw = [J[sg][str(P)]['J_raw'] for P in Ps]
        h1[str(sg)] = {'ward_decreasing': all(x > y for x, y in zip(seq[:-1], seq[1:])),
                       'raw_increasing': all(x < y for x, y in zip(raw[:-1], raw[1:])),
                       'ward_slope_logJ_logP': (math.log(seq[-1]) - math.log(seq[0])) / (math.log(Ps[-1]) - math.log(Ps[0])),
                       'rh_slope_1_minus_2sigma': 1.0 - 2.0 * sg,
                       'raw_ratio_last_over_first': raw[-1] / raw[0]}
    res['H1_H3'] = h1
    res['H1'] = 'POS' if all(h1[str(sg)]['ward_decreasing'] for sg in SIGMAS if sg > 0.5) else 'NEG'
    res['H3'] = 'BLOWUP' if (all(h1[str(sg)]['raw_increasing'] for sg in SIGMAS if sg <= 0.9)
                              and h1['0.6']['raw_ratio_last_over_first'] > 1e6) else 'NOT'
    print('H1 %s   H3 %s' % (res['H1'], res['H3']), flush=True)

    # certificate heights and C1
    primes = primes_upto(10 ** 5 if smoke else 10 ** 7)
    cert, c1_rows, c1_ok = {}, [], True
    for (a, b) in STRIPS:
        key = '%.2f-%.2f' % (a, b)
        cert[key] = {}
        for P in Ps:
            D2 = J[a][str(P)]['J_ward'] + J[b][str(P)]['J_ward']
            D2r = J[a][str(P)]['J_raw'] + J[b][str(P)]['J_raw']
            grid = [a + k * (b - a) / 10.0 for k in range(1, 10)]
            hs = [cert_height(a, b, sg, D2) for sg in grid]
            k = int(np.argmax(hs))
            cert[key][str(P)] = {'D2_ward': D2, 'D2_raw': D2r, 'reach': hs[k], 'at_sigma': grid[k],
                                 'reach_midpoint': cert_height(a, b, 0.5 * (a + b), D2)}
            sg = 0.5 * (a + b)
            for t in T_POINTS:
                g2, Ew, Er = point_values(sg, t, P, primes)
                lw, rw = g2 * abs(Ew) ** 2, mass(a, b, sg) * D2
                lr, rr = g2 * abs(Er) ** 2, mass(a, b, sg) * D2r
                ok = (lw <= rw) and (lr <= rr)
                c1_ok = c1_ok and ok
                c1_rows.append({'strip': key, 'P': P, 't': t, 'lhs_ward': lw, 'rhs_ward': rw, 'lhs_raw': lr, 'rhs_raw': rr, 'ok': ok})
        print('strip %s: ' % key + '  '.join('P=%d reach %.3f (sigma %.3f)' % (P, cert[key][str(P)]['reach'],
              cert[key][str(P)]['at_sigma']) for P in Ps), flush=True)
    res['certificate'] = cert
    res['C1'] = {'pass': c1_ok, 'rows': c1_rows}
    reach_max = max(cert[k][str(P)]['reach'] for k in cert for P in Ps)
    res['H2'] = 'SHORT' if reach_max < GAMMA1 else 'REACH'
    res['reach_max'] = reach_max
    print('C1 %s   H2 %s (largest reach %.4f)' % ('PASS' if c1_ok else 'FAIL', res['H2'], reach_max), flush=True)

    # C2
    c2, c2_ok = [], True
    for o in c2_out:
        for i, P in enumerate([2, 3, 5, 7]):
            ps = [2, 3, 5, 7][:i + 1]
            jt = o['J'][str(P)]['J_raw']
            ju = u_integral(ps, o['sigma'])
            rel = abs(jt - ju) / ju
            c2_ok = c2_ok and rel < 1e-6
            c2.append({'sigma': o['sigma'], 'P': P, 'J_raw_t': jt, 'J_raw_u': ju, 'rel_diff': rel})
            print('C2 sigma=%.1f P=%d: t-integral %.10e  u-integral %.10e  rel %.2e' % (o['sigma'], P, jt, ju, rel), flush=True)
    res['C2'] = {'pass': c2_ok, 'rows': c2}

    # C3
    if not smoke:
        c3, c3_ok = [], True
        for o in main_out[len(SIGMAS):]:
            for P in Ps:
                ref, fine = J[o['sigma']][str(P)]['J_ward'], o['J'][str(P)]['J_ward']
                rel = abs(ref - fine) / abs(fine)
                if P == Ps[-1]: c3_ok = c3_ok and rel < 1e-6
                c3.append({'sigma': o['sigma'], 'P': P, 'J_main': ref, 'J_fine': fine, 'rel_diff': rel})
            print('C3 sigma=%.1f: ' % o['sigma'] + '  '.join('P=%d rel %.2e' % (r['P'], r['rel_diff']) for r in c3 if r['sigma'] == o['sigma']), flush=True)
        res['C3'] = {'pass': c3_ok, 'rows': c3}

    # C4
    res['C4'] = {'value': c4_val, 'expected': 0.59160, 'pass': (abs(c4_val - 0.59160) <= 2e-5) if not smoke else None}
    print('C4 mean |R_P(0.75+iy)|^2 e^{-y^2}: %.6f (earlier run 0.59160 at P = 10^7)' % c4_val, flush=True)

    # pointwise table at sigma = 0.75
    tab = []
    for P in (Ps if smoke else PS + [10 ** 7]):
        row = {'P': P}
        for t in T_POINTS:
            _, Ew, _ = point_values(0.75, t, P, primes)
            row['t=%.4f' % t] = abs(Ew)
        tab.append(row)
        print('pointwise |zeta R_P - 1| at 0.75+it, P=%d: ' % P + '  '.join('%.3e' % row['t=%.4f' % t] for t in T_POINTS), flush=True)
    res['pointwise_0.75'] = tab

    controls = c1_ok and c2_ok and (smoke or (res['C3']['pass'] and res['C4']['pass']))
    res['controls_pass'] = controls
    res['verdict'] = ('NEG' if res['H1'] == 'NEG' else ('POS' if controls else 'INCONCLUSIVE'))
    res['seconds'] = time.time() - t_start
    print('controls %s   VERDICT %s   (%.0f s)' % ('PASS' if controls else 'FAIL', res['verdict'], res['seconds']), flush=True)
    with open(os.path.join(outdir, 'results.json'), 'w') as fh:
        json.dump(res, fh, indent=1)


if __name__ == '__main__':
    main()
