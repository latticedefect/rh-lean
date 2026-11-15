# kerr_ecc_111.py -- exp kerr_ecc_111 (compute/receipts/2026-11-15_kerr_ecc_111/proposal.md).
# Elliptical and tilted orbits of a four-dimensional Kerr black hole (M = 1): where are the three orbital frequencies
# (Omega_r, Omega_theta, Omega_phi) of a bound geodesic proportional to (log 2, log 3, log 5), with the orbit's tilt fixed
# at the [111] angle arccos(1/sqrt 3) (and, for comparison, at other tilts and in the equatorial plane)?
#   orbit: spin a, semi-latus rectum p, eccentricity e (r between p/(1+e) and p/(1-e)), tilt = the largest latitude reached
#          (z_m = cos theta_min = sin tilt); both signs of L_z are searched and the direction is read from the sign
#          of Omega_phi (an orbit can turn with the hole while L_z < 0, close to a hole without a horizon).
#   constants E, L, Q: R(r_p) = R(r_a) = 0, Theta(theta_min) = 0 solved as a quadratic in E^2 (derived in the proposal);
#   frequencies: Mino-time quadratures of R(r) = [E(r^2+a^2) - aL]^2 - Delta [r^2 + (L - aE)^2 + Q] and
#          Theta = Q - cos^2 theta [a^2 (1 - E^2) + L^2 / sin^2 theta], trapezoid rule on the periodic angles psi, chi.
# Controls compare with the metric-derived small-oscillation frequencies of mp_orbital_235.py and with geodesics of the
# Kerr metric integrated directly.
# Usage (repository root):
#   sage -python compute/sage/kerr_ecc_111/kerr_ecc_111.py OUTDIR          the registered run
#   sage -python compute/sage/kerr_ecc_111/kerr_ecc_111.py OUTDIR smoke    unregistered points only
import os, sys, json, math, time, itertools
import numpy as np
import sympy as sp
from scipy.optimize import fsolve
from scipy.integrate import solve_ivp

np.seterr(all='ignore')
L2, L3, L5 = math.log(2.0), math.log(3.0), math.log(5.0)
TILT111 = math.acos(1.0 / math.sqrt(3.0))
NAMES = ['r', 'th', 'ph']
PERMS = list(itertools.permutations(NAMES, 3))          # (n2, n3, n5): which frequency is log 2, log 3, log 5


def constants(a, p, e, zm, sgn):
    """E, L, Q of the bound orbit and S = r3 + r4, Pp = r3 r4; numpy broadcasting; mask of validity."""
    a, p, e, zm = np.broadcast_arrays(*[np.asarray(v, dtype=float) for v in (a, p, e, zm)])
    zm2 = zm * zm
    r1, r2 = p / (1.0 - e), p / (1.0 + e)

    def fghd(r):
        D = r * r - 2.0 * r + a * a
        return (r ** 4 + a * a * (r * (r + 2.0) + zm2 * D), 2.0 * a * r,
                r * (r - 2.0) + zm2 * D / (1.0 - zm2), (r * r + a * a * zm2) * D)
    f1, g1, h1, d1 = fghd(r1)
    f2, g2, h2, d2 = fghd(r2)
    kap, rho, sig = d1 * h2 - h1 * d2, f1 * h2 - h1 * f2, g1 * h2 - h1 * g2
    A = 4.0 * sig ** 2 * f1 - 4.0 * sig * g1 * rho - h1 * rho ** 2
    B = 4.0 * sig * g1 * kap + 2.0 * h1 * rho * kap - 4.0 * sig ** 2 * d1
    C = -h1 * kap ** 2
    disc = B * B - 4.0 * A * C
    sq = np.sqrt(np.where(disc >= 0, disc, np.nan))
    E = np.full(a.shape, np.nan)
    L = np.full(a.shape, np.nan)
    for s in (1.0, -1.0):
        y = (-B + s * sq) / (2.0 * A)
        Ey = np.sqrt(np.where((y > 0) & (y < 1), y, np.nan))
        Ly = (rho * y - kap) / (2.0 * sig * Ey)
        ok = np.isfinite(Ly) & (np.sign(Ly) == sgn) & ~np.isfinite(E)
        E, L = np.where(ok, Ey, E), np.where(ok, Ly, L)
    Q = zm2 * (a * a * (1.0 - E * E) + L * L / (1.0 - zm2))
    S = 2.0 / (1.0 - E * E) - r1 - r2
    Pp = a * a * Q / ((1.0 - E * E) * r1 * r2)
    return E, L, Q, S, Pp, r1, r2


def freqs(a, p, e, zm, sgn, N=64):
    """(Omega_r, Omega_theta, |Omega_phi|) per unit t, and the validity mask; numpy broadcasting."""
    E, L, Q, S, Pp, r1, r2 = constants(a, p, e, zm, sgn)
    a, p, e, zm = np.broadcast_arrays(*[np.asarray(v, dtype=float) for v in (a, p, e, zm)])
    ang = 2.0 * math.pi * np.arange(N) / N
    cs = np.cos(ang)
    a_, p_, e_, zm_, E_, L_ = [v[..., None] for v in (a, p, e, zm, E, L)]
    r = p_ / (1.0 + e_ * cs)
    quad = r * r - S[..., None] * r + Pp[..., None]
    dl = np.sqrt(1.0 - e_ * e_) / ((1.0 + e_ * cs) * np.sqrt(np.where(quad > 0, (1.0 - E_ * E_) * quad, np.nan)))
    Del = r * r - 2.0 * r + a_ * a_
    Pf = E_ * (r * r + a_ * a_) - a_ * L_
    Tr = (r * r + a_ * a_) * Pf / Del + a_ * L_
    Fr = a_ * Pf / Del - a_ * E_
    mdl = dl.mean(axis=-1)
    Lam_r = 2.0 * math.pi * mdl
    aTr, aFr = (Tr * dl).mean(axis=-1) / mdl, (Fr * dl).mean(axis=-1) / mdl
    z2 = (zm_ * cs) ** 2
    beta = a_ * a_ * (1.0 - E_ * E_) + L_ * L_ / (1.0 - zm_ * zm_) - a_ * a_ * (1.0 - E_ * E_) * z2
    dlt = 1.0 / np.sqrt(np.where(beta > 0, beta, np.nan))
    mdt = dlt.mean(axis=-1)
    Lam_t = 2.0 * math.pi * mdt
    aTt = (-a_ * a_ * E_ * (1.0 - z2) * dlt).mean(axis=-1) / mdt
    aFt = (L_ / (1.0 - z2) * dlt).mean(axis=-1) / mdt
    Gam = aTr + aTt
    Yph = aFr + aFt
    out = {'r': 2.0 * math.pi / (Lam_r * Gam), 'th': 2.0 * math.pi / (Lam_t * Gam), 'ph': np.abs(Yph / Gam)}
    hor = np.where(a <= 1.0, 1.0 + np.sqrt(np.where(a <= 1.0, 1.0 - a * a, 0.0)), 0.0)
    valid = (np.isfinite(out['r']) & np.isfinite(out['th']) & np.isfinite(out['ph']) & (Gam > 0) & (r2 > hor)
             & np.all(Del > 0, axis=-1))
    for k in out:
        out[k] = np.where(valid, out[k], np.nan)
    out.update({'E': E, 'L': L, 'Q': Q, 'Lam_r': Lam_r, 'Lam_th': Lam_t, 'Gamma': Gam, 'Ups_ph': Yph,
                'ph_signed': np.where(valid, Yph / Gam, np.nan)})
    return out, valid


def rel_errors(F, tr, targets=(L2, L3, L5)):
    asg = dict(zip(tr, targets))
    return [F[n] / F['ph'] / (asg[n] / asg['ph']) - 1.0 for n in ('r', 'th')]


def find(fn, X, Y, targets=(L2, L3, L5), tol=1e-10, perms=PERMS):
    """all solutions of the two ratio equations on the grid X x Y; fn(x, y, N) -> (F, valid), x and y broadcastable."""
    XX, YY = np.meshgrid(X, Y, indexing='ij')
    F, valid = fn(XX, YY, 48)
    sols = []
    for tr in perms:
        e = rel_errors(F, tr, targets)
        ok = np.isfinite(e[0]) & np.isfinite(e[1])
        c = ok[:-1, :-1] & ok[1:, :-1] & ok[:-1, 1:] & ok[1:, 1:]
        if not c.any():
            continue

        def span(v):
            s = np.stack([v[:-1, :-1], v[1:, :-1], v[:-1, 1:], v[1:, 1:]])
            return (s.min(axis=0) < 0) & (s.max(axis=0) > 0)
        cand = np.argwhere(c & span(np.where(ok, e[0], 0.0)) & span(np.where(ok, e[1], 0.0)))
        seen = set()
        for (j, k) in cand[:200]:
            def fun(v):
                Fv, val = fn(v[0], v[1], 256)
                ev = rel_errors(Fv, tr, targets)
                return [float(ev[0]), float(ev[1])]
            v0 = [0.5 * (X[j] + X[j + 1]), 0.5 * (Y[k] + Y[k + 1])]
            try:
                v, info, ier, msg = fsolve(fun, v0, full_output=True, xtol=1e-13)
            except Exception:                                             # noqa
                continue
            res = fun(v)
            if ier != 1 or not np.all(np.isfinite(res)) or max(abs(res[0]), abs(res[1])) > tol:
                continue
            if not (X[0] <= v[0] <= X[-1] and Y[0] <= v[1] <= Y[-1]):
                continue
            key = (round(v[0], 6), round(v[1], 6))
            if key in seen:
                continue
            seen.add(key)
            sols.append({'log2_log3_log5': list(tr), 'x': float(v[0]), 'y': float(v[1])})
    return sols


def orbit_record(a, p, e, tilt, sgn):
    F, val = freqs(a, p, e, math.sin(tilt), sgn, 512)
    E, L, Q = float(F['E']), float(F['L']), float(F['Q'])
    o = {'a': a, 'p': p, 'e': e, 'tilt_deg': math.degrees(tilt), 'direction': 'pro' if float(F['ph_signed']) > 0 else 'retro',
         'L_sign': sgn,
         'horizon': bool(a <= 1.0), 'r_peri': p / (1 + e), 'r_apo': p / (1 - e), 'E': E, 'L': L, 'Q': Q,
         'iota_from_L_and_Q_deg': math.degrees(math.acos(L / math.sqrt(L * L + Q))) if L * L + Q > 0 else None,
         'Omega_r_over_Omega_phi': float(F['r'] / F['ph']), 'Omega_theta_over_Omega_phi': float(F['th'] / F['ph']),
         'Omega_phi': float(F['ph'])}
    if a <= 1.0:
        o['r_plus'] = 1.0 + math.sqrt(1.0 - a * a)
    return o


# ------------------------------------------------------------------ the Kerr metric and its geodesic flow (controls)
def build_flow():
    r, z, pr, pz, a, E, L = sp.symbols('r z pr pz a E L', real=True)
    Sig, Del = r ** 2 + a ** 2 * z ** 2, r ** 2 - 2 * r + a ** 2
    gtt = -1 + 2 * r / Sig
    gtp = -2 * r * a * (1 - z ** 2) / Sig
    gpp = (r ** 2 + a ** 2) * (1 - z ** 2) + 2 * r * a ** 2 * (1 - z ** 2) ** 2 / Sig
    det = gtt * gpp - gtp ** 2
    itt, itp, ipp = gpp / det, -gtp / det, gtt / det
    H = (itt * E ** 2 - 2 * itp * E * L + ipp * L ** 2) / 2 + Del / Sig * pr ** 2 / 2 + (1 - z ** 2) / Sig * pz ** 2 / 2
    rhs = [Sig * sp.diff(H, pr), Sig * sp.diff(H, pz), -Sig * sp.diff(H, r), -Sig * sp.diff(H, z),
           -Sig * sp.diff(H, E), Sig * sp.diff(H, L)]                          # d/d(Mino time) of r, z, p_r, p_z, t, phi
    args = (r, z, pr, pz, a, E, L)
    return (sp.lambdify(args, rhs, 'numpy', cse=True), sp.lambdify(args, H, 'numpy', cse=True),
            sp.lambdify((r, z, a), [gtt, gtp, gpp, Sig / Del, Sig / (1 - z ** 2)], 'numpy'))


def direct_freqs(flow, a, p, e, tilt, sgn, periods=120):
    """the three frequencies from a geodesic of the Kerr metric integrated in Mino time."""
    rhs, Hf, Gf = flow
    F, val = freqs(a, p, e, math.sin(tilt), sgn, 512)
    E, L = float(F['E']), float(F['L'])
    rp = p / (1 + e)
    h0 = float(Hf(rp, 0.0, 0.0, 0.0, a, E, L))                            # the (t, phi) part at the pericentre, z = 0
    pz0 = math.sqrt(max(0.0, (-1.0 - 2.0 * h0) * rp * rp))                # H = -1/2, Sigma = r^2 at z = 0
    T = periods * max(float(F['Lam_r']), float(F['Lam_th']))
    n = int(periods * 60)
    lam = np.linspace(0.0, T, n + 1)

    def f(l, s):
        d = rhs(s[0], s[1], s[2], s[3], a, E, L)
        return [float(v) for v in d]

    def ev_peri(l, s):
        return s[2]
    ev_peri.direction = 1.0

    def ev_apo(l, s):
        return s[2]
    ev_apo.direction = -1.0

    def ev_node(l, s):
        return s[1]
    ev_node.direction = 1.0

    def ev_top(l, s):
        return s[3]
    ev_top.direction = -1.0
    sol = solve_ivp(f, (0.0, T), [rp, 0.0, 0.0, pz0, 0.0, 0.0], method='DOP853', rtol=1e-12, atol=1e-14,
                    events=[ev_peri, ev_apo, ev_node, ev_top], dense_output=True)
    Y = sol.sol(lam)
    d = np.array(rhs(Y[0], Y[1], Y[2], Y[3], a, E, L))
    s = lam[1:-1] / T
    w = np.exp(-1.0 / (s * (1.0 - s)))
    Gam = float((w * d[4][1:-1]).sum() / w.sum())
    Yph = float((w * d[5][1:-1]).sum() / w.sum())
    keep = [te > 1e-6 * T for te in sol.t_events]
    tr_, tz_ = sol.t_events[0][keep[0]], sol.t_events[2][keep[2]]
    Lr = (tr_[-1] - tr_[0]) / (len(tr_) - 1)
    Lt = (tz_[-1] - tz_[0]) / (len(tz_) - 1)
    r_lo, r_hi = sol.y_events[0][keep[0]][:, 0], sol.y_events[1][keep[1]][:, 0]
    z_hi = sol.y_events[3][keep[3]][:, 1]
    turn = max(float(np.abs(r_lo / rp - 1).max()), float(np.abs(r_hi / (p / (1 - e)) - 1).max()),
               float(np.abs(z_hi / math.sin(tilt) - 1).max()))
    meas = {'r': 2 * math.pi / (Lr * Gam), 'th': 2 * math.pi / (Lt * Gam), 'ph': abs(Yph / Gam)}
    return {'a': a, 'p': p, 'e': e, 'tilt_deg': math.degrees(tilt), 'direction': sgn,
            'pericentres': int(len(tr_)), 'r_peri_apo': [rp, p / (1 - e)], 'z_m': math.sin(tilt),
            'quadrature': {k: float(F[k]) for k in NAMES}, 'direct': meas,
            'rel_diff': {k: abs(meas[k] / float(F[k]) - 1.0) for k in NAMES}, 'turning_rel_diff': turn}


def epicyclic_check(points):
    """e -> 0, tilt 0 against the metric-derived frequencies of mp_orbital_235 (units mu = 1: a/2, r/2)."""
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'mp_orbital_235'))
    import mp_orbital_235 as v1
    M = v1.Model(4, 'A')
    rows, worst = [], 0.0
    for aM, x in points:
        sgn = 1 if aM >= 0 else -1
        F, val = freqs(abs(aM), x, 1e-4, 0.0, sgn, 256)
        G, valg, sq = M.freqs(abs(aM) / 2.0, x / 2.0, sgn)
        d = max(abs(float(F['r'] / F['ph']) - float(G['r'] / G['Om'])), abs(float(F['th'] / F['ph']) - float(G['al'] / G['Om'])))
        worst = max(worst, d)
        rows.append({'a_over_M': aM, 'r_over_M': x, 'max_abs_diff_of_ratios': d})
    # the metric of the flow against the Myers-Perry metric of mp_orbital_235 at d = 4 (lengths doubled)
    rhs, Hf, Gf = build_flow()
    gm = 0.0
    for (rr, zz, aa) in ((3.1, 0.3, 0.7), (1.9, -0.6, 0.95), (7.3, 0.1, 0.2)):
        g = Gf(rr, zz, aa)
        G1 = np.array(M.G_full(rr / 2.0, 0.0, 0.0, zz, aa / 2.0), dtype=float)
        ix = M.ix
        ref = [G1[ix['t'], ix['t']], 2 * G1[ix['t'], ix['ph']], 4 * G1[ix['ph'], ix['ph']], G1[ix['r'], ix['r']], 4 * G1[ix['al'], ix['al']]]
        gm = max(gm, max(abs(float(u) - float(v)) / max(1.0, abs(float(v))) for u, v in zip(g, ref)))
    return rows, worst, gm


def main():
    outdir = sys.argv[1]
    smoke = len(sys.argv) > 2 and sys.argv[2] == 'smoke'
    os.makedirs(outdir, exist_ok=True)
    logf = open(os.path.join(outdir, 'log.txt'), 'w')

    def log(s):
        line = '%s  %s' % (time.strftime('%H:%M:%S'), s)
        print(line, flush=True)
        logf.write(line + '\n')
        logf.flush()
    pg = np.geomspace(0.3, 40.0, 300)
    eg = np.concatenate([[1e-4], np.linspace(0.01, 0.95, 95)])
    flow = build_flow()
    if smoke:
        rows, worst, gm = epicyclic_check([(0.3, 7.0)])
        log('smoke circular limit at (0.3, 7): %.3e ; metric against mp_orbital_235: %.3e' % (worst, gm))
        for (a, p, e, td, sg) in ((0.7, 8.0, 0.3, 40.0, 1), (0.6, 12.0, 0.5, 70.0, -1)):
            t0 = time.time()
            d = direct_freqs(flow, a, p, e, math.radians(td), sg)
            log('smoke direct a=%.2f p=%.1f e=%.2f tilt=%.0f dir=%d: rel diff %s turning %.2e  (%.1f s)' % (
                a, p, e, td, sg, {k: '%.2e' % v for k, v in d['rel_diff'].items()}, d['turning_rel_diff'], time.time() - t0))
        for N in (48, 96, 256):
            F, val = freqs(0.7, 8.0, 0.3, math.sin(math.radians(40.0)), 1, N)
            log('smoke nodes N=%d: %s' % (N, {k: '%.14f' % float(F[k]) for k in NAMES}))
        ag = np.linspace(0.02, 3.0, 597)
        for sg in (1, -1):
            s = find(lambda x, y, N: freqs(x, np.exp(y), 1e-4, 0.0, sg, N), ag, np.log(pg), targets=(L2, L3, math.log(7.0)))
            log('smoke circular equatorial, target (2,3,7), L sign %+d: %s' % (
                sg, [(z['log2_log3_log5'], round(z['x'], 6), round(math.exp(z['y']), 6)) for z in s]))
        log('smoke: the metric-derived run listed (1.043249, 1.925193) and (1.081116, 0.859956) for this target')
        zm = math.sin(math.radians(20.0))
        for sg in (1, -1):
            s = find(lambda x, y, N: freqs(1.07, np.exp(x), y, zm, sg, N), np.log(pg), eg, targets=(L2, L3, math.log(7.0)))
            log('smoke scan a=1.07 tilt=20 target (2,3,7), L sign %+d: %s' % (
                sg, [(z['log2_log3_log5'], round(math.exp(z['x']), 5), round(z['y'], 5)) for z in s]))
        logf.close()
        return
    t00 = time.time()
    res = {}
    # ---------------- controls
    rows, worst, gm = epicyclic_check([(0.5, 8.0), (0.9, 4.0), (0.998, 2.5), (-0.5, 10.0)])
    K1 = {'points': rows, 'worst': worst, 'metric_against_mp_orbital_235': gm, 'pass': bool(worst < 1e-6 and gm < 1e-12)}
    log('K1 %s' % json.dumps(K1))
    K2 = []
    for (a, p, e, tilt, sg) in ((0.9, 6.0, 0.4, TILT111, 1), (0.5, 10.0, 0.2, math.radians(30.0), 1),
                                (0.99, 9.0, 0.3, TILT111, -1), (1.05, 5.0, 0.25, TILT111, 1)):
        d = direct_freqs(flow, a, p, e, tilt, sg)
        K2.append(d)
        log('K2 a=%.2f p=%.1f e=%.2f tilt=%.2f dir=%d rel diff %s turning %.2e' % (
            a, p, e, math.degrees(tilt), sg, {k: '%.2e' % v for k, v in d['rel_diff'].items()}, d['turning_rel_diff']))
    K2pass = bool(all(max(d['rel_diff'].values()) < 1e-6 and d['turning_rel_diff'] < 1e-8 for d in K2))
    res['controls'] = {'K1': K1, 'K2': {'orbits': K2, 'pass': K2pass}}
    # ---------------- the map
    rung = {'D=2': 1.0, 'D=3': 2 * math.sqrt(2) / 3, 'D=4': math.sqrt(3) / 2, 'D=5': 0.8, 'D=8': 2 * math.sqrt(7) / 8,
            'D=16': 2 * math.sqrt(15) / 16, 'D=24': 2 * math.sqrt(23) / 24, 'D=32': 2 * math.sqrt(31) / 32,
            'golden': 2 / math.sqrt(5)}
    ag = np.linspace(0.02, 3.0, 597)
    ecoarse = [1e-4] + [round(0.05 * k, 2) for k in range(1, 20)]
    efine = [1e-4] + [round(0.01 * k, 2) for k in range(1, 96)]
    tilts = [(float(dg), math.radians(dg)) for dg in range(0, 90, 5)] + [(math.degrees(TILT111), TILT111)]

    def surface(tilt, elist):
        out = []
        zm = math.sin(tilt)
        for e in elist:
            for sg in (1, -1):
                for s_ in find(lambda x, y, N: freqs(x, np.exp(y), e, zm, sg, N), ag, np.log(pg)):
                    o = orbit_record(s_['x'], math.exp(s_['y']), e, tilt, sg)
                    o['log2_log3_log5'] = s_['log2_log3_log5']
                    out.append(o)
        return out

    def summarise(sols):
        summ = {}
        for tr in PERMS:
            for dn in ('pro', 'retro'):
                ss = [z for z in sols if tuple(z['log2_log3_log5']) == tr and z['direction'] == dn]
                if ss:
                    lo, hi = min(ss, key=lambda z: z['a']), max(ss, key=lambda z: z['a'])
                    summ['_'.join(tr) + '_' + dn] = {
                        'solutions': len(ss), 'with_horizon': sum(1 for z in ss if z['horizon']),
                        'spin_min': lo['a'], 'e_at_spin_min': lo['e'], 'p_at_spin_min': lo['p'],
                        'spin_max': hi['a'], 'e_at_spin_max': hi['e'], 'p_at_spin_max': hi['p']}
        return summ
    # (A) every tilt, coarse eccentricities: the spin and size at which the orbit matches
    A_out = {}
    for dg, tilt in tilts:
        sols = surface(tilt, ecoarse)
        A_out['%.4f' % dg] = {'solutions': sols, 'summary': summarise(sols)}
        log('tilt %.4f: %d matches, %d with a horizon; %s' % (dg, len(sols), sum(1 for z in sols if z['horizon']), json.dumps(
            {k: [round(v['spin_min'], 5), round(v['spin_max'], 5)] for k, v in A_out['%.4f' % dg]['summary'].items()})))
    res['every_tilt'] = A_out
    # (B) the 111 tilt, fine eccentricities
    sols111 = surface(TILT111, efine)
    res['tilt111'] = {'solutions': sols111, 'summary': summarise(sols111)}
    log('111 tilt (fine): %d matches, %d with a horizon; %s' % (len(sols111), sum(1 for z in sols111 if z['horizon']),
                                                              json.dumps(res['tilt111']['summary'])))
    # (C) the named spins: the tilt and size at which an orbit of each eccentricity matches
    tg = np.radians(np.linspace(0.0, 89.0, 357))
    named = []
    for nm, a in rung.items():
        for e in ecoarse:
            for sg in (1, -1):
                for s_ in find(lambda x, y, N: freqs(a, np.exp(x), e, np.sin(y), sg, N), np.log(pg), tg):
                    o = orbit_record(a, math.exp(s_['x']), e, s_['y'], sg)
                    o['log2_log3_log5'], o['named_spin'] = s_['log2_log3_log5'], nm
                    named.append(o)
        hits = [z for z in named if z['named_spin'] == nm]
        log('named spin %s (a = %.6f): %d matches %s' % (nm, a, len(hits), [
            (z['log2_log3_log5'], z['direction'], round(z['e'], 4), round(z['tilt_deg'], 4), round(z['p'], 5)) for z in hits[:12]]))
    res['named_spins'] = {'spins': rung, 'solutions': named}
    # ---------------- controls on the map
    worstN = 0.0
    for z in sols111:
        Fa, _ = freqs(z['a'], z['p'], z['e'], math.sin(TILT111), z['L_sign'], 256)
        Fb, _ = freqs(z['a'], z['p'], z['e'], math.sin(TILT111), z['L_sign'], 1024)
        worstN = max(worstN, max(abs(float(Fa[k] / Fb[k]) - 1.0) for k in NAMES))
    res['controls']['K3'] = {'solutions_checked': len(sols111), 'worst_rel_change_256_to_1024_nodes': worstN, 'pass': bool(worstN < 1e-9)}
    log('K3 %s' % json.dumps(res['controls']['K3']))
    circ0 = [z for z in A_out['0.0000']['solutions'] if z['e'] == 1e-4]
    want = [(('r', 'th', 'ph'), 1.04025, 2.49627), (('r', 'th', 'ph'), 1.12917, 0.88110), (('r', 'ph', 'th'), 2.64655, 2.17247)]
    k4 = []
    for tr, aM, rM in want:
        hit = [z for z in circ0 if z['direction'] == 'pro' and tuple(z['log2_log3_log5']) == tr
               and abs(z['a'] - aM) < 1.5e-5 and abs(z['p'] - rM) < 1.5e-5]
        k4.append({'log2_log3_log5': list(tr), 'a': aM, 'r': rM, 'found': bool(hit)})
    res['controls']['K4'] = {'earlier_solutions': k4, 'pass': bool(all(z['found'] for z in k4))}
    log('K4 %s' % json.dumps(res['controls']['K4']))
    f1 = [z for z in sols111 if z['horizon']] + [z for z in named if abs(z['tilt_deg'] - math.degrees(TILT111)) < 1e-3]
    anyh = [z for v in A_out.values() for z in v['solutions'] if z['horizon']] + named
    controls = bool(K1['pass'] and K2pass and res['controls']['K3']['pass'] and res['controls']['K4']['pass'])
    verdict = 'INCONCLUSIVE' if not controls else ('POS' if f1 else ('MIXED' if (sols111 or anyh) else 'NEG'))
    res.update({'F1_count_111_with_horizon': len(f1), 'F2_count_any_tilt_with_horizon': len(anyh),
                'count_111_any_spin': len(sols111), 'controls_pass': controls, 'verdict': verdict, 'wall_s': time.time() - t00})
    json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1, default=float)
    log('111 tilt: %d matches, %d on a hole with a horizon; any tilt with a horizon: %d' % (len(sols111), len(f1), len(anyh)))
    log('controls K1 %s K2 %s K3 %s K4 %s   VERDICT %s   wall %.0f s' % (
        K1['pass'], K2pass, res['controls']['K3']['pass'], res['controls']['K4']['pass'], verdict, time.time() - t00))
    logf.close()


if __name__ == '__main__':
    main()
