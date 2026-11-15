# slot_rule.py -- exp slot_rule (compute/receipts/2026-11-15_slot_rule/proposal.md).
# One slot per prime: at an extremal Myers-Perry cell of even dimension N (planes (N-1)/2: whole planes and a half), with
# the planes allowed to spin at different rates, are the slot frequencies of a circular orbit
#     half (omega_alpha),  each other plane (omega_p^(j)),  the orbit's own plane (Omega)
# proportional to the logs of the first primes: (log 2, log 3, log 5) at N = 6, (log 2, log 3, log 5, log 7) at N = 8?
# Metric and Hessian blocks as in mp_orbital_235.py (Emparan-Reall (43)-(44), mu = 1), with independent spins a1 (the
# orbit's plane), a2, a3.  Extremal cells are parametrised in closed form: with u_i = r_e^2 + a_i^2,
#     prod u_i = r_e,   sum 1/u_i = 1/(2 r_e^2)      (double root of Pi(r) = r at r_e).
# Usage (repository root):
#   sage -python compute/sage/slot_rule/slot_rule.py OUTDIR          the registered run
#   sage -python compute/sage/slot_rule/slot_rule.py OUTDIR smoke    unregistered targets and points only
import os, sys, json, math, time, itertools
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.optimize import fsolve
from scipy.integrate import solve_ivp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'mp_orbital_235'))
import mp_orbital_235 as v1

np.seterr(all='ignore')
LG = {2: math.log(2.0), 3: math.log(3.0), 5: math.log(5.0), 7: math.log(7.0), 11: math.log(11.0)}
SEED = 20261115


class GModel:
    """even N, orbit in plane 1 (spin a1); plane 2 (spin a2) carries the coordinates x, y; the other planes have spin a3."""

    def __init__(self, d):
        assert d % 2 == 0 and d >= 6
        self.d, self.N = d, (d - 1) // 2
        N = self.N
        r, a1, a2, a3 = sp.symbols('r a1 a2 a3', positive=True)
        Om, x, y, al = sp.symbols('Om x y al', real=True)
        s = x ** 2 + y ** 2
        m1sq = 1 - s - al ** 2
        Pi = (r ** 2 + a1 ** 2) * (r ** 2 + a2 ** 2) * (r ** 2 + a3 ** 2) ** (N - 2)
        F = 1 - a1 ** 2 * m1sq / (r ** 2 + a1 ** 2) - a2 ** 2 * s / (r ** 2 + a2 ** 2)
        U = r / (Pi * F)
        coords = ['t', 'ph', 'r', 'x', 'y', 'al']
        sym = {'r': r, 'x': x, 'y': y, 'al': al}
        ix = {c: i for i, c in enumerate(coords)}
        n = len(coords)
        th = [0] * n
        th[ix['t']], th[ix['ph']], th[ix['x']], th[ix['y']] = 1, -a1 * m1sq, a2 * y, -a2 * x
        dm = [0] * n
        dm[ix['x']], dm[ix['y']], dm[ix['al']] = x, y, al
        G = sp.zeros(n, n)
        for i in range(n):
            for j in range(n):
                G[i, j] = U * th[i] * th[j] + (r ** 2 + a1 ** 2) * dm[i] * dm[j] / m1sq
        G[ix['t'], ix['t']] += -1
        G[ix['r'], ix['r']] += Pi * F / (Pi - r)
        G[ix['ph'], ix['ph']] += (r ** 2 + a1 ** 2) * m1sq
        G[ix['x'], ix['x']] += r ** 2 + a2 ** 2
        G[ix['y'], ix['y']] += r ** 2 + a2 ** 2
        G[ix['al'], ix['al']] += r ** 2
        self.coords, self.ix, self.n = coords, ix, n
        self.nc = ['r', 'x', 'y', 'al']
        self._G, self._sym = G, (r, x, y, al, a1, a2, a3)
        base = {x: 0, y: 0, al: 0}
        G0 = G.subs(base)
        dG = {q: G.diff(sym[q]).subs(base) for q in self.nc}
        need = [('r', 'r'), ('x', 'x'), ('al', 'al')]
        d2G = {pq: G.diff(sym[pq[0]], sym[pq[1]]).subs(base) for pq in need}
        Gi = sp.zeros(n, n)
        t, ph = ix['t'], ix['ph']
        det = G0[t, t] * G0[ph, ph] - G0[t, ph] ** 2
        Gi[t, t], Gi[ph, ph], Gi[t, ph], Gi[ph, t] = G0[ph, ph] / det, G0[t, t] / det, -G0[t, ph] / det, -G0[t, ph] / det
        for c in self.nc:
            Gi[ix[c], ix[c]] = 1 / G0[ix[c], ix[c]]
        u = sp.zeros(n, 1)
        u[t], u[ph] = 1, Om
        Hqq = {pq: (u.T * dG[pq[0]] * Gi * dG[pq[1]] * u)[0] - sp.Rational(1, 2) * (u.T * d2G[pq] * u)[0] for pq in need}
        ex = {'A0': dG['r'][t, t], 'A1': dG['r'][t, ph], 'A2': dG['r'][ph, ph],
              'gtt': G0[t, t], 'gtp': G0[t, ph], 'gpp': G0[ph, ph],
              'wr2': Gi[ix['r'], ix['r']] * Hqq[('r', 'r')], 'wal2': Gi[ix['al'], ix['al']] * Hqq[('al', 'al')],
              'alc': Gi[ix['x'], ix['x']], 'gam': Hqq[('x', 'x')], 'bet': -(Gi * dG['x'] * u)[ix['y']]}
        args = (r, a1, a2, a3, Om)
        self.f = {k: sp.lambdify(args, v, 'numpy', cse=True) for k, v in ex.items()}

    def freqs(self, a1, a2, a3, r, root):
        a1, a2, a3, r = [np.asarray(v, dtype=float) for v in (a1, a2, a3, r)]
        z = np.zeros(np.broadcast(a1, a2, a3, r).shape)
        f = self.f
        A0, A1, A2 = f['A0'](r, a1, a2, a3, 0.0) + z, f['A1'](r, a1, a2, a3, 0.0) + z, f['A2'](r, a1, a2, a3, 0.0) + z
        disc = A1 * A1 - A0 * A2
        Om = (-A1 + root * np.sqrt(np.where(disc >= 0, disc, np.nan))) / A2
        norm = -((f['gtt'](r, a1, a2, a3, 0.0) + z) + 2 * (f['gtp'](r, a1, a2, a3, 0.0) + z) * Om
                 + (f['gpp'](r, a1, a2, a3, 0.0) + z) * Om * Om)
        valid = (disc >= 0) & (norm > 0) & np.isfinite(Om)
        aOm = np.abs(Om)
        wr2 = f['wr2'](r, a1, a2, a3, Om) + z
        wal2 = f['wal2'](r, a1, a2, a3, Om) + z
        out = {'Om': aOm, 'r': np.sqrt(np.where(wr2 > 0, wr2, np.nan)), 'al': np.sqrt(np.where(wal2 > 0, wal2, np.nan))}
        stable = valid & (wr2 > 0) & (wal2 > 0)

        def plane(b2, b3):
            k2 = (f['alc'](r, a1, b2, b3, Om) + z) * (f['gam'](r, a1, b2, b3, Om) + z)
            bet = f['bet'](r, a1, b2, b3, Om) + z
            kap = np.sqrt(np.where(k2 >= 0, k2, np.nan))
            wp, wm = np.abs(kap + bet), np.abs(kap - bet)
            far = np.abs(wp / aOm - 1.0) >= np.abs(wm / aOm - 1.0)
            return np.where(far, wp, wm), np.where(far, wm, wp), k2
        out['p2'], out['o2'], k2 = plane(a2, a3)
        stable &= (k2 >= 0)
        if self.N >= 3:
            out['p3'], out['o3'], k3 = plane(a3, a2)
            stable &= (k3 >= 0)
        for k in out:
            out[k] = np.where(valid, out[k], np.nan)
        out['Oms'] = np.where(valid, Om, np.nan)
        return out, valid, stable


def ext6(re, branch):
    """extremal cell at N = 6: spins (a1, a2) for the horizon radius re; branch +1 puts the larger spin in the orbit's plane."""
    re = np.asarray(re, dtype=float)
    disc = 1.0 / (4.0 * re * re) - 4.0 * re
    sq = np.sqrt(np.where(disc >= 0, disc, np.nan))
    A = (1.0 / (2.0 * re) + branch * sq) / 2.0
    B = re / A
    return np.sqrt(np.where(A > re * re, A - re * re, np.nan)), np.sqrt(np.where(B > re * re, B - re * re, np.nan))


def ext8(re, u1):
    """extremal cell at N = 8: spins (a1, a2, a3) with a2 >= a3, from the horizon radius re and u1 = re^2 + a1^2."""
    re, u1 = np.asarray(re, dtype=float), np.asarray(u1, dtype=float)
    P = re / u1
    Sg = 1.0 / (2.0 * re * re) - 1.0 / u1
    sm = P * Sg
    disc = sm * sm - 4.0 * P
    sq = np.sqrt(np.where((disc >= 0) & (Sg > 0), disc, np.nan))
    u2, u3 = (sm + sq) / 2.0, (sm - sq) / 2.0
    g = lambda u: np.sqrt(np.where(u > re * re, u - re * re, np.nan))
    return g(u1), g(u2), g(u3)


RE6 = (1.0 / 16.0) ** (1.0 / 3.0)
RE8 = 216.0 ** (-0.2)


def errs(F, slots, targets):
    """relative errors of the slot ratios to Omega: slots a list of frequency names ending in 'Om', targets their numbers."""
    return [F[s] / F['Om'] / (t / targets[-1]) - 1.0 for s, t in zip(slots[:-1], targets[:-1])]


def span_cells(vals):
    """cells of a grid on which every array of vals takes both signs (all corners finite)."""
    nd = vals[0].ndim
    sl = list(itertools.product(*[(slice(None, -1), slice(1, None))] * nd))
    ok = None
    res = None
    for v in vals:
        fin = np.isfinite(v)
        lo = hi = None
        for s in sl:
            c = v[s]
            ok = fin[s] if ok is None else (ok & fin[s])
            lo = c if lo is None else np.minimum(lo, c)
            hi = c if hi is None else np.maximum(hi, c)
        m = (lo < 0) & (hi > 0)
        res = m if res is None else (res & m)
    return np.argwhere(res & ok)


def solve6(M, slots, targets, nre=400, nt=500, cap=300, stable_only=False):
    """all extremal exact solutions at N = 6 for one assignment: unknowns (re, r/re), both branches, both roots."""
    re = np.linspace(0.02, RE6 * (1 - 1e-9), nre)
    lt = np.linspace(math.log(1 + 1e-6), math.log(40.0), nt)
    RE, LT = np.meshgrid(re, lt, indexing='ij')
    sols = []
    for branch in (1, -1):
        a1, a2 = ext6(RE, branch)
        for root in (1, -1):
            F, valid, stable = M.freqs(a1, a2, 0.0, RE * np.exp(LT), root)
            E = errs(F, slots, targets)
            seen = set()
            for (j, k) in span_cells(E)[:cap]:
                def fun(v):
                    b1, b2 = ext6(v[0], branch)
                    Fv, val, st = M.freqs(b1, b2, 0.0, v[0] * math.exp(v[1]), root)
                    return [float(e) for e in errs(Fv, slots, targets)]
                try:
                    v, info, ier, msg = fsolve(fun, [0.5 * (re[j] + re[j + 1]), 0.5 * (lt[k] + lt[k + 1])], full_output=True, xtol=1e-13)
                except Exception:                                         # noqa
                    continue
                res = fun(v)
                if ier != 1 or not np.all(np.isfinite(res)) or max(abs(q) for q in res) > 1e-10:
                    continue
                if not (0.02 <= v[0] <= RE6 and lt[0] <= v[1] <= lt[-1]):
                    continue
                key = (round(v[0], 7), round(v[1], 7))
                if key in seen:
                    continue
                seen.add(key)
                b1, b2 = ext6(v[0], branch)
                Fv, val, st = M.freqs(b1, b2, 0.0, v[0] * math.exp(v[1]), root)
                if stable_only and not bool(st):
                    continue
                sols.append({'N': 6, 'slots': list(slots), 'targets': list(targets), 'a1': float(b1), 'a2': float(b2),
                             'a2_over_a1': float(b2 / b1), 'r_e': float(v[0]), 'r': float(v[0] * math.exp(v[1])),
                             'r_over_r_e': float(math.exp(v[1])), 'stable_orbit': bool(st),
                             'direction': 'pro' if float(Fv['Oms']) > 0 else 'retro',
                             'over_Omega': {q: float(Fv[q] / Fv['Om']) for q in ('r', 'al', 'p2', 'o2')}})
    return sols


def grid8(M, nre, nu, nt):
    re = np.linspace(0.01, RE8 * (1 - 1e-9), nre)
    lu = np.linspace(1e-4, 6.0, nu)                      # u1 = 2 re^2 exp(lu)
    lt = np.linspace(math.log(1 + 1e-6), math.log(40.0), nt)
    RE, LU, LT = np.meshgrid(re, lu, lt, indexing='ij')
    a1, a2, a3 = ext8(RE, 2.0 * RE * RE * np.exp(LU))
    out = {}
    for root in (1, -1):
        F, valid, stable = M.freqs(a1, a2, a3, RE * np.exp(LT), root)
        out[root] = (F, stable)
    return re, lu, lt, out


def solve8(M, grid, slots, targets, cap=300, refine=True, stable_only=False):
    """all extremal exact solutions at N = 8 for one assignment: unknowns (re, u1, r/re), a2 >= a3, both roots."""
    re, lu, lt, G = grid
    sols = []
    for root in (1, -1):
        F, stable = G[root]
        E = errs(F, slots, targets)
        cand = span_cells(E)
        if not refine:
            sols += [{'cell': [int(q) for q in c], 'root': root} for c in cand[:cap]]
            continue
        seen = set()
        for (i, j, k) in cand[:cap]:
            def fun(v):
                b1, b2, b3 = ext8(v[0], 2.0 * v[0] * v[0] * math.exp(v[1]))
                Fv, val, st = M.freqs(b1, b2, b3, v[0] * math.exp(v[2]), root)
                return [float(e) for e in errs(Fv, slots, targets)]
            v0 = [0.5 * (re[i] + re[i + 1]), 0.5 * (lu[j] + lu[j + 1]), 0.5 * (lt[k] + lt[k + 1])]
            try:
                v, info, ier, msg = fsolve(fun, v0, full_output=True, xtol=1e-13)
            except Exception:                                             # noqa
                continue
            res = fun(v)
            if ier != 1 or not np.all(np.isfinite(res)) or max(abs(q) for q in res) > 1e-10:
                continue
            if not (0.01 <= v[0] <= RE8 and lu[0] <= v[1] <= lu[-1] and lt[0] <= v[2] <= lt[-1]):
                continue
            key = (round(v[0], 6), round(v[1], 6), round(v[2], 6))
            if key in seen:
                continue
            seen.add(key)
            b1, b2, b3 = ext8(v[0], 2.0 * v[0] * v[0] * math.exp(v[1]))
            Fv, val, st = M.freqs(b1, b2, b3, v[0] * math.exp(v[2]), root)
            if stable_only and not bool(st):
                continue
            sols.append({'N': 8, 'slots': list(slots), 'targets': list(targets), 'a1': float(b1), 'a2': float(b2), 'a3': float(b3),
                         'a2_over_a1': float(b2 / b1), 'a3_over_a1': float(b3 / b1), 'r_e': float(v[0]),
                         'r': float(v[0] * math.exp(v[2])), 'r_over_r_e': float(math.exp(v[2])), 'stable_orbit': bool(st),
                         'direction': 'pro' if float(Fv['Oms']) > 0 else 'retro',
                         'over_Omega': {q: float(Fv[q] / Fv['Om']) for q in ('r', 'al', 'p2', 'o2', 'p3', 'o3')}})
    return sols


def equal_spin_check(M, d, slots, targets):
    """least mismatch over stable orbits at the extremal equal-spin cell (the rows of mp_orbital_235_v2)."""
    ae, re_ = v1.a_ext(d)
    rr = np.geomspace(re_ * (1 + 1e-6), 100.0, 20001)
    best = (np.inf, None)
    for root in (1, -1):
        F, valid, stable = M.freqs(ae, ae, ae, rr, root)
        E = errs(F, slots, targets)
        dl = np.where(stable, np.maximum.reduce([np.abs(e) for e in E]), np.inf)
        k = int(np.argmin(dl))
        if dl[k] < best[0]:
            best = (float(dl[k]), float(rr[k]))
    return best


class Adapter:
    """a GModel at fixed spins, with the interface mp_orbital_235.integrate_freq expects (its spin argument is unused).
    The spins are substituted into the metric before it is compiled, which keeps the integration fast."""

    def __init__(self, M, a1, a2, a3):
        self.M, self.s = M, (a1, a2, a3)
        self.n, self.ix, self.nc = M.n, M.ix, M.nc
        r, x, y, al, s1, s2, s3 = M._sym
        Gn = M._G.subs({s1: a1, s2: a2, s3: a3})
        args = (r, x, y, al)
        gf = sp.lambdify(args, Gn, 'numpy', cse=True)
        sy = {'r': r, 'x': x, 'y': y, 'al': al}
        dgf = {q: sp.lambdify(args, Gn.diff(sy[q]), 'numpy', cse=True) for q in M.nc}
        self._gf = gf
        self.fnp = {k: (lambda r_, a, Om, k=k: M.f[k](r_, a1, a2, a3, Om)) for k in M.f}
        self.dG_full = {q: (lambda r_, x_, y_, al_, a, q=q: dgf[q](r_, x_, y_, al_)) for q in M.nc}

    def G_full(self, r, x, y, al, a):
        return self._gf(r, x, y, al)

    def orbit(self, a, r, sgn):
        f, (a1, a2, a3) = self.M.f, self.s
        A0, A1, A2 = float(f['A0'](r, a1, a2, a3, 0.0)), float(f['A1'](r, a1, a2, a3, 0.0)), float(f['A2'](r, a1, a2, a3, 0.0))
        Om = (-A1 + sgn * math.sqrt(A1 * A1 - A0 * A2)) / A2
        norm = -(float(f['gtt'](r, a1, a2, a3, 0.0)) + 2 * float(f['gtp'](r, a1, a2, a3, 0.0)) * Om
                 + float(f['gpp'](r, a1, a2, a3, 0.0)) * Om * Om)
        return Om, norm

    def freqs(self, a, r, sgn):
        F, valid, stable = self.M.freqs(self.s[0], self.s[1], self.s[2], r, sgn)
        return F, valid, {}


def integrate_mode(A, r0, sgn, mode, periods=8, amp=1e-5):
    """frequency per unit t of one small oscillation from the full geodesic flow of the adapter's metric.
    As mp_orbital_235.integrate_freq, with a displacement of 1e-5 and an absolute tolerance of 1e-15: with that routine's
    1e-6 and 1e-20 the step size collapses on rounding noise near these orbits.  The measured frequency differs from the
    small-oscillation one by a term in the square of the displacement (5e-6 at 1e-4 in the smoke run)."""
    Om, norm = A.orbit(None, r0, sgn)
    ut = 1.0 / math.sqrt(norm)
    n, ix, nc = A.n, A.ix, A.nc
    m = len(nc)
    G0 = np.array(A.G_full(r0, 0.0, 0.0, 0.0, None), dtype=float)
    u0 = np.zeros(n)
    u0[ix['t']], u0[ix['ph']] = ut, ut * Om
    p0 = G0 @ u0
    f = A.fnp
    q = np.array([r0, 0.0, 0.0, 0.0])
    pn = np.zeros(m)
    if mode == 'r':
        q[0] = r0 * (1 + amp)
        pred = math.sqrt(float(f['wr2'](r0, None, Om)))
        ev_i, ev_kind = nc.index('r'), 'p'
    elif mode == 'al':
        q[nc.index('al')] = amp
        pred = math.sqrt(float(f['wal2'](r0, None, Om)))
        ev_i, ev_kind = nc.index('al'), 'p'
    else:
        s_ = 1.0 if mode == '+' else -1.0
        alc, gam, bet = float(f['alc'](r0, None, Om)), float(f['gam'](r0, None, Om)), float(f['bet'](r0, None, Om))
        q[nc.index('x')] = amp
        pn[nc.index('y')] = s_ * amp * math.sqrt(gam / alc) * ut
        pred = abs(math.sqrt(alc * gam) * s_ + bet)
        ev_i, ev_kind = nc.index('y'), 'q'

    def rhs(tau, sv):
        qq, pp = sv[:m], sv[m:]
        Gm = np.array(A.G_full(qq[0], qq[1], qq[2], qq[3], None), dtype=float)
        p = p0.copy()
        for i_, c in enumerate(nc):
            p[ix[c]] = pp[i_]
        u = np.linalg.solve(Gm, p)
        dq = np.array([u[ix[c]] for c in nc])
        dp = np.array([0.5 * u @ np.array(A.dG_full[c](qq[0], qq[1], qq[2], qq[3], None), dtype=float) @ u for c in nc])
        return np.concatenate([dq, dp])

    def event(tau, sv):
        return sv[m + ev_i] if ev_kind == 'p' else sv[ev_i]
    event.direction = 1.0
    T = periods * 2 * math.pi / (pred * ut)
    sol = solve_ivp(rhs, (0.0, T), np.concatenate([q, pn]), method='DOP853', rtol=1e-11, atol=amp * 1e-10, events=event,
                    max_step=2 * math.pi / (pred * ut) / 100.0)
    te = sol.t_events[0]
    te = te[te > 1e-9 * T]
    meas = 2 * math.pi * (len(te) - 1) / (te[-1] - te[0]) / ut
    return {'mode': mode, 'predicted': pred, 'measured': meas, 'rel_diff': abs(meas / pred - 1.0), 'crossings': int(len(te)),
            'rhs_steps': int(sol.nfev)}


def integration_check(M, a1, a2, a3, root, log, periods=8):
    """direct geodesics against the formulas at a stable orbit of unequal spins: radial, half, and each plane's pair.
    The radius is the stable one at which the slowest of these frequencies is fastest (a slow one makes the run long)."""
    rr = np.geomspace(0.05, 20.0, 40001)
    F, valid, stable = M.freqs(a1, a2, a3, rr, root)
    if not stable.any():
        return None
    names = ['r', 'al', 'p2', 'o2'] + (['p3', 'o3'] if M.N >= 3 else [])
    slow = np.where(stable, np.minimum.reduce([F[k] / F['Om'] for k in names]), -np.inf)
    k0 = int(np.argmax(slow))
    r0 = float(rr[k0])
    kk = np.where(stable)[0]
    out = {'spins': [a1, a2, a3], 'r': r0, 'window': [float(rr[kk[0]]), float(rr[kk[-1]])],
           'slowest_over_Omega': float(slow[k0]), 'rows': []}
    A = Adapter(M, a1, a2, a3)
    for mode in ('r', 'al', '+', '-'):
        d = integrate_mode(A, r0, root, mode, periods=periods)
        d['plane'] = 2 if mode in '+-' else None
        out['rows'].append(d)
        log('integration %s' % json.dumps(d))
    if M.N >= 3:
        B = Adapter(M, a1, a3, a2)
        for mode in ('+', '-'):
            d = integrate_mode(B, r0, root, mode, periods=periods)
            d['plane'] = 3
            out['rows'].append(d)
            log('integration (plane 3) %s' % json.dumps(d))
    out['worst'] = max(d['rel_diff'] for d in out['rows'])
    return out


def full_metric8(sp_list, X, wrong=False):
    """the whole Myers-Perry metric at d = 8 (three spins), mpmath: coordinates t, r, th, ch, xi, ph1, ph2, ph3."""
    d, N = 8, 3
    eps = 2 if wrong else 1
    r = X[1]
    th, ch, xi = X[2], X[3], X[4]
    s, c = mp.sin, mp.cos
    mu = [s(th) * c(ch), s(th) * s(ch) * c(xi), s(th) * s(ch) * s(xi)]
    dmu = [[c(th) * c(ch), -s(th) * s(ch), mp.mpf(0)],
           [c(th) * s(ch) * c(xi), s(th) * c(ch) * c(xi), -s(th) * s(ch) * s(xi)],
           [c(th) * s(ch) * s(xi), s(th) * c(ch) * s(xi), s(th) * s(ch) * c(xi)]]
    dalp = [-s(th), mp.mpf(0), mp.mpf(0)]
    Pi, F = mp.mpf(1), mp.mpf(1)
    for i in range(N):
        Pi *= r * r + sp_list[i] ** 2
        F -= sp_list[i] ** 2 * mu[i] ** 2 / (r * r + sp_list[i] ** 2)
    U = r ** eps / (Pi * F)
    g = mp.zeros(d, d)
    one = [mp.mpf(0)] * d
    one[0] = mp.mpf(1)
    for i in range(N):
        one[5 + i] = -sp_list[i] * mu[i] ** 2
    for i in range(d):
        for j in range(d):
            g[i, j] = U * one[i] * one[j]
    g[0, 0] += -1
    g[1, 1] += Pi * F / (Pi - r ** eps)
    for i in range(N):
        cc = r * r + sp_list[i] ** 2
        g[5 + i, 5 + i] += cc * mu[i] ** 2
        for p in range(3):
            for q in range(3):
                g[2 + p, 2 + q] += cc * dmu[i][p] * dmu[i][q]
    for p in range(3):
        for q in range(3):
            g[2 + p, 2 + q] += r * r * dalp[p] * dalp[q]
    return g


def ricci8(sp_list, X, wrong=False):
    """max |R_bc| / max sum |Gamma Gamma| at d = 8, by the routine of mp_orbital_235 with the metric above."""
    saved = v1.full_metric
    v1.full_metric = lambda d, s_, Y, w=False: full_metric8(s_, Y, w)
    try:
        return v1.ricci_ratio(8, sp_list, X, wrong)
    finally:
        v1.full_metric = saved


def random_targets(n, k, rng):
    """n random targets of k numbers: ratios to the first drawn uniformly within +-50% of the primes' own."""
    base = [LG[p] for p in (2, 3, 5, 7)[:k]]
    out = []
    for _ in range(n):
        out.append([base[0]] + [base[0] * (b / base[0]) * (1 + rng.uniform(-0.5, 0.5)) for b in base[1:]])
    return out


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
    t00 = time.time()
    M6, M8 = GModel(6), GModel(8)
    log('models built (%.0f s)' % (time.time() - t00))
    if smoke:
        log('smoke equal-spin rows: N=6 %s  N=8 %s (the stored run has 0.005868 at 0.51532 and 0.07712 at 0.42412)' % (
            equal_spin_check(M6, 6, ['al', 'p2', 'Om'], [LG[2], LG[3], LG[5]]),
            equal_spin_check(M8, 8, ['al', 'p2', 'Om'], [LG[2], LG[3], LG[5]])))
        t0 = time.time()
        s6 = solve6(M6, ['al', 'p2', 'Om'], [LG[2], LG[3], LG[7]])
        log('smoke N=6 target (2,3,7): %d solutions (%.1f s) %s' % (len(s6), time.time() - t0, [
            (round(z['a1'], 5), round(z['a2'], 5), round(z['r_over_r_e'], 4), z['stable_orbit'], z['direction']) for z in s6]))
        t0 = time.time()
        g = grid8(M8, 40, 60, 80)
        log('smoke N=8 grid 40x60x80 (%.1f s); stable points %d / %d' % (time.time() - t0, int(g[3][1][1].sum()), g[3][1][1].size))
        t0 = time.time()
        s8 = solve8(M8, g, ['al', 'p2', 'p3', 'Om'], [LG[2], LG[3], LG[5], LG[11]])
        log('smoke N=8 target (2,3,5,11): %d solutions (%.1f s) %s' % (len(s8), time.time() - t0, [
            (round(z['a1'], 4), round(z['a2'], 4), round(z['a3'], 4), round(z['r_over_r_e'], 4), z['stable_orbit']) for z in s8[:6]]))
        ic = integration_check(M8, 0.93, 0.99, 0.87, 1, log)
        log('smoke integration N=8 spins (0.93, 0.99, 0.87): %s' % (json.dumps({k: ic[k] for k in ('r', 'window', 'worst')}) if ic else None))
        X = ['0.2', '2.1', '0.9', '0.7', '0.5', '0.3', '0.4', '0.6']
        sl = [mp.mpf('0.41'), mp.mpf('0.63'), mp.mpf('0.52')]
        log('smoke Ricci d=8: %.3e ; wrong power %.3e' % (ricci8(sl, X), ricci8(sl, X, wrong=True)))
        logf.close()
        return
    res = {'seed': SEED}

    def horizon_check(spins, re_):
        """the extremal conditions at re_, and that no larger root of Pi(r) = r exists."""
        u = [re_ * re_ + a * a for a in spins]
        pr = float(np.prod(u))
        rr_ = np.geomspace(re_ * (1 + 1e-9), 60.0, 20000)
        Pi = np.ones_like(rr_)
        for a in spins:
            Pi = Pi * (rr_ * rr_ + a * a)
        return {'Pi_minus_r': pr - re_, 'dPi_minus_1': pr * sum(2 * re_ / q for q in u) - 1.0, 'outermost': bool(np.all(Pi - rr_ > 0))}
    # ---------------- controls
    V2 = json.load(open('compute/receipts/2026-11-15_mp_orbital_235_v2/data/results.json'))
    P2 = json.load(open('compute/receipts/2026-11-15_mp_orbital_235_v2/data/posthoc.json'))
    e6 = equal_spin_check(M6, 6, ['al', 'p2', 'Om'], [LG[2], LG[3], LG[5]])
    e8 = equal_spin_check(M8, 8, ['al', 'p2', 'Om'], [LG[2], LG[3], LG[5]])
    st6 = P2['6']['observed_least_stable_orbits_grid']
    st8 = [z for z in V2['M3']['8']['rows'] if z['stable_orbit'] and z['log2_log3_log5'] == ['al', 'p', 'Om']][0]['delta']
    S1 = {'N6_here': e6[0], 'N6_stored_grid': st6, 'N8_here': e8[0], 'N8_stored_refined': st8,
          'pass': bool(abs(e6[0] - st6) < 1e-10 and -1e-12 < e8[0] - st8 < 2e-4)}
    log('S1 %s' % json.dumps(S1))
    S2 = {'rows': []}
    for M, cands in ((M8, [(0.90, 1.02, 0.84), (0.95, 1.05, 0.90), (1.00, 1.10, 0.90)]), (M6, [(0.80, 0.95, 0.0), (0.85, 1.00, 0.0), (0.90, 1.10, 0.0)])):
        got = None
        for sp_ in cands:
            got = integration_check(M, sp_[0], sp_[1], sp_[2], 1, log)
            if got:
                break
        S2['rows'].append({'N': M.d, 'result': got})
    S2['pass'] = bool(all(z['result'] is not None and z['result']['worst'] < 1e-6 for z in S2['rows']))
    log('S2 worst %s pass %s' % ([z['result']['worst'] if z['result'] else None for z in S2['rows']], S2['pass']))
    rng0 = np.random.default_rng(SEED)
    sl = [mp.mpf(float(rng0.uniform(0.2, 0.9))) for _ in range(3)]
    X = [float(rng0.uniform(-1, 1)), float(rng0.uniform(1.5, 3.0))] + [float(rng0.uniform(0.3, 1.2)) for _ in range(6)]
    S3 = {'spins': [float(v) for v in sl], 'ratio': ricci8(sl, X), 'ratio_wrong_power': ricci8(sl, X, wrong=True)}
    S3['pass'] = bool(S3['ratio'] < 1e-25 and S3['ratio_wrong_power'] > 1e-8)
    log('S3 %s' % json.dumps(S3))
    res['controls'] = {'S1': S1, 'S2': S2, 'S3': S3}
    # ---------------- N = 6: (half, plane, orbit) against (log 2, log 3, log 5), every order
    six = []
    for perm in itertools.permutations((2, 3, 5)):
        for z in solve6(M6, ['al', 'p2', 'Om'], [LG[q] for q in perm]):
            z['primes_on_half_plane_orbit'] = list(perm)
            z['horizon'] = horizon_check([z['a1'], z['a2']], z['r_e'])
            six.append(z)
    res['N6'] = six
    for z in six:
        log('N=6 %s: a1=%.6f a2=%.6f a2/a1=%.5f r_e=%.6f r/r_e=%.5f stable=%s %s' % (
            z['primes_on_half_plane_orbit'], z['a1'], z['a2'], z['a2_over_a1'], z['r_e'], z['r_over_r_e'], z['stable_orbit'], z['direction']))
    rng = np.random.default_rng(SEED)
    T6 = random_targets(1000, 3, rng)
    real6c = solve6(M6, ['al', 'p2', 'Om'], [LG[2], LG[3], LG[5]], nre=200, nt=250, stable_only=True)
    hits6 = sum(1 for t in T6 if solve6(M6, ['al', 'p2', 'Om'], t, nre=200, nt=250, stable_only=True))
    res['null6'] = {'targets': 1000, 'with_a_stable_extremal_solution': hits6, 'rate': hits6 / 1000.0,
                    'real_target_on_the_same_grid': len(real6c)}
    log('null N=6: %d of 1000 random targets have a stable extremal solution in the primary assignment; the primes: %d' % (hits6, len(real6c)))
    # ---------------- N = 8: (half, plane, plane, orbit) against (log 2, log 3, log 5, log 7), every order, a2 >= a3
    t0 = time.time()
    g8 = grid8(M8, 90, 140, 160)
    log('N=8 grid 90 x 140 x 160 (%.0f s); stable points %s' % (time.time() - t0, {r_: int(g8[3][r_][1].sum()) for r_ in (1, -1)}))
    eight = []
    for perm in itertools.permutations((2, 3, 5, 7)):
        for z in solve8(M8, g8, ['al', 'p2', 'p3', 'Om'], [LG[q] for q in perm]):
            z['primes_on_half_plane2_plane3_orbit'] = list(perm)
            z['horizon'] = horizon_check([z['a1'], z['a2'], z['a3']], z['r_e'])
            eight.append(z)
    res['N8'] = eight
    for z in eight:
        log('N=8 %s: a1=%.6f a2=%.6f a3=%.6f r_e=%.6f r/r_e=%.5f stable=%s %s' % (
            z['primes_on_half_plane2_plane3_orbit'], z['a1'], z['a2'], z['a3'], z['r_e'], z['r_over_r_e'], z['stable_orbit'], z['direction']))
    del g8
    gc = grid8(M8, 60, 90, 110)

    def primary8(t):
        out = []
        for pr in itertools.permutations(t[1:]):
            out += solve8(M8, gc, ['al', 'p2', 'p3', 'Om'], [t[0]] + list(pr), stable_only=True)
        return out
    real8c = primary8([LG[2], LG[3], LG[5], LG[7]])
    T8 = random_targets(200, 4, rng)
    hits8 = sum(1 for t in T8 if primary8(t))
    res['null8'] = {'targets': 200, 'with_a_stable_extremal_solution': hits8, 'rate': hits8 / 200.0,
                    'real_target_on_the_same_grid': len(real8c)}
    log('null N=8: %d of 200 random targets have a stable extremal solution with the half on the first number; the primes: %d' % (hits8, len(real8c)))
    # ---------------- verdict
    F6 = [z for z in six if z['primes_on_half_plane_orbit'] == [2, 3, 5] and z['stable_orbit'] and z['horizon']['outermost']]
    F8 = [z for z in eight if z['primes_on_half_plane2_plane3_orbit'][0] == 2 and z['stable_orbit'] and z['horizon']['outermost']]
    controls = bool(S1['pass'] and S2['pass'] and S3['pass'])
    if not controls:
        verdict = 'INCONCLUSIVE'
    elif F8 and res['null8']['rate'] <= 0.05:
        verdict = 'POS'
    elif F8 or F6:
        verdict = 'MIXED'
    else:
        verdict = 'NEG'
    res.update({'F6_count': len(F6), 'F8_count': len(F8), 'controls_pass': controls, 'verdict': verdict, 'wall_s': time.time() - t00})
    json.dump(res, open(os.path.join(outdir, 'results.json'), 'w'), indent=1, default=float)
    log('F6 %d  F8 %d  null6 %.3f  null8 %.3f' % (len(F6), len(F8), res['null6']['rate'], res['null8']['rate']))
    log('controls S1 %s S2 %s S3 %s   VERDICT %s   wall %.0f s' % (S1['pass'], S2['pass'], S3['pass'], verdict, time.time() - t00))
    logf.close()


if __name__ == '__main__':
    main()
