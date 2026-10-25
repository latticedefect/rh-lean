"""
143_rq_knife_tower.sage
The {R,Q} knife shadow ACROSS THE WINDOW TOWER. For every level x in
receipt 98 (_out/98_delta_cell_ghost_kappa.json): L = log x, tau_c(x)
from the receipt (each window's own cell frequency); basis
R(w) = cosh(w/2), Q(w) = cos(tau_c(x) w) on [-L/2, L/2] (hard cutoff,
95's convention); kappa(x) from m0(R) - kappa*m0(Q) = 0 (pole moment
killed exactly); weilForm entries via 95's u-form pipeline with
closed-form correlations. Per level, record: qmin at sigma = 1/2 and
sigma = 0.42 (edge probe), W(g_-), W(g_+) with g_-/+ = R -/+ kappa*Q,
L2 norms, per-norm Weil energies, winner sign, pole gate.
mpmath dps 25. Data only. Date 2026-07-03.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 25
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}

HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')

with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
LEVELS = [(int(r['x']), mp.mpf(repr(r['tau_c'])), float(r['cell_2WT']))
          for r in r98['data']['rows']]
data['levels_from_98'] = [{'x': x, 'tau_c': float(t), 'cell_2WT': c}
                          for x, t, c in LEVELS]


def I_exp(c, lo, hi):
    if abs(c) < mp.mpf('1e-30'):
        return hi - lo
    return (mp.e**(c * hi) - mp.e**(c * lo)) / c


def I_exp_cos(c, tau, phi, lo, hi):
    den = c * c + tau * tau

    def F(w):
        return mp.e**(c * w) * (c * mp.cos(tau * w + phi)
                                + tau * mp.sin(tau * w + phi)) / den
    return F(hi) - F(lo)


def level_machine(L, TAU):
    LO, HI0 = -L / 2, L / 2

    def m0(idx, c):
        if idx == 0:
            return (I_exp(c + HALF, LO, HI0) + I_exp(c - HALF, LO, HI0)) / 2
        return I_exp_cos(c, TAU, mp.mpf(0), LO, HI0)

    def corr(i, j, t):
        lo, hi = LO, HI0 - t
        if hi <= lo:
            return mp.mpf(0)
        if i == 0 and j == 0:
            return (mp.sinh(hi + t / 2) - mp.sinh(lo + t / 2)) / 2 \
                + mp.cosh(t / 2) * (hi - lo) / 2
        if i == 1 and j == 1:
            return (mp.sin(TAU * (2 * hi + t)) - mp.sin(TAU * (2 * lo + t))) \
                / (4 * TAU) + mp.cos(TAU * t) * (hi - lo) / 2
        if i == 0 and j == 1:
            return (I_exp_cos(HALF, TAU, TAU * t, lo, hi)
                    + I_exp_cos(-HALF, TAU, TAU * t, lo, hi)) / 2
        return (mp.e**(t / 2) * I_exp_cos(HALF, TAU, mp.mpf(0), lo, hi)
                + mp.e**(-t / 2) * I_exp_cos(-HALF, TAU, mp.mpf(0), lo, hi)) / 2

    def A_sym(i, j, u):
        return (corr(i, j, u) + corr(j, i, u)) / 2

    def arch(i, j, sigma):
        A0 = A_sym(i, j, mp.mpf(0))
        s1, s2 = sigma, 1 - sigma

        def f(u):
            K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
            return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) \
                / (1 - mp.e**(-2 * u))
        core = mp.quad(f, [EPS, L])
        patch = f(EPS) * EPS
        tail = -A0 * mp.log(1 - mp.e**(-2 * L))
        return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail

    return m0, A_sym, arch


def build_form(x, L, m0, A_sym, arch, sigma):
    legA = [m0(i, sigma - 1) for i in range(2)]
    legB = [m0(i, sigma) for i in range(2)]
    M = mp.zeros(int(2), int(2))
    P = mp.zeros(int(2), int(2))
    for I in range(2):
        for J in range(2):
            P[I, J] = legA[I] * legB[J] + legB[I] * legA[J]
            M[I, J] = P[I, J]
    for n in prime_powers(2, x + 1):
        n = int(n)
        if n < 2:
            continue
        ln = mp.log(n)
        if ln >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I in range(2):
            for J in range(I, 2):
                c = A_sym(I, J, ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I in range(2):
        for J in range(I, 2):
            v = arch(I, J, sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M, P


rows = []
for x, TAU, cell in LEVELS:
    L = mp.log(x)
    m0, A_sym, arch = level_machine(L, TAU)
    m0R, m0Q = m0(0, -HALF), m0(1, -HALF)
    if abs(m0Q) < mp.mpf('1e-8'):
        rows.append({'x': x, 'kappa_defined': False})
        continue
    kappa = m0R / m0Q
    vm = [mp.mpf(1), -kappa]
    vp = [mp.mpf(1), kappa]

    def qf(M, v):
        return sum(v[i] * M[i, j] * v[j] for i in range(2) for j in range(2))

    Mh, Ph = build_form(x, L, m0, A_sym, arch, HALF)
    Mo, _ = build_form(x, L, m0, A_sym, arch, mp.mpf('0.42'))
    evh = sorted([mp.mpf(e) for e in mp.eigsy(Mh, eigvals_only=True)])
    evo = sorted([mp.mpf(e) for e in mp.eigsy(Mo, eigvals_only=True)])
    nm = sum(vm[i] * vm[j] * A_sym(i, j, mp.mpf(0))
             for i in range(2) for j in range(2))
    npl = sum(vp[i] * vp[j] * A_sym(i, j, mp.mpf(0))
              for i in range(2) for j in range(2))
    Wm, Wp = qf(Mh, vm), qf(Mh, vp)
    rm, rp = Wm / nm, Wp / npl
    rows.append({'x': x, 'kappa_defined': True, 'tau_c': float(TAU),
                 'cell_2WT': cell, 'kappa': float(kappa),
                 'qmin_half': float(evh[0]), 'qmin_042': float(evo[0]),
                 'W_gminus': float(Wm), 'W_gplus': float(Wp),
                 'norm2_gminus': float(nm), 'norm2_gplus': float(npl),
                 'ratio_gminus': float(rm), 'ratio_gplus': float(rp),
                 'winner': 'g+' if rp < rm else 'g-',
                 'pole_gminus': float(qf(Ph, vm))})
    print("  x=%d tau=%.4f kappa=%.4f qmin(1/2)=%.3e qmin(.42)=%.3e "
          "r(g-)=%.3e r(g+)=%.3e winner=%s (%.0fs)"
          % (x, float(TAU), float(kappa), float(evh[0]), float(evo[0]),
             float(rm), float(rp), rows[-1]['winner'], time.time() - T0),
          flush=True)

data['rows'] = rows
ok = [r for r in rows if r.get('kappa_defined')]
checks['T1 kappa well-defined at every level'] = bool(
    len(ok) == len(rows) and len(ok) > 0)
checks['T2 pole gate: pole(g-) = 0 at every level (< 1e-18)'] = bool(
    all(abs(r['pole_gminus']) < 1e-18 for r in ok))
checks['T3 edge at every level: qmin(1/2) > qmin(0.42)'] = bool(
    all(r['qmin_half'] > r['qmin_042'] for r in ok))
checks['T4 one winner sign across the tower'] = bool(
    len(set(r['winner'] for r in ok)) == 1)
wr = [r['ratio_gplus'] if r['winner'] == 'g+' else r['ratio_gminus']
      for r in ok]
data['winner_ratios'] = wr
spread = max(wr) / min(wr) if min(wr) > 0 else float('inf')
data['winner_ratio_spread'] = float(spread)
checks['T5 winner per-norm energy level-independent (max/min < 5)'] = bool(
    0 < spread < 5)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  winner ratios:", ["%.3e" % r for r in wr], " spread: %.2f" % spread)
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "143_rq_knife_tower.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data}, f, indent=2, default=float)
print("saved -> _out/143_rq_knife_tower.json")
