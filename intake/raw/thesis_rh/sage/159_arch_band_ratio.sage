"""
159_arch_band_ratio.sage
The arch block in its tau-side representation, split at the digamma
crossing tau_0, against the pole payment (registration in proof.md,
2026-07-03, BEFORE this run). k(tau) = Re psi(1/4 + i tau/2) - log pi;
ghat_k(tau) closed form for the even EVEN6 basis on [-L/2, L/2].
Validation gate: the tau-side total must reproduce the u-side
arch_entry block (155/158 closed form). Levels x in {5, 13, 30};
windows: certified minimizer v, pole direction m0, mirror difference D
(sigma = 0.51 for D). Data only. 2026-07-03.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 30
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
EVEN6 = [1, 3, 5, 7, 9, 11]
NM = len(EVEN6)


def k_arch(tau):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + mp.mpf(tau) / 2 * 1j)) - mp.log(mp.pi)


# tau_0: the single crossing (k increasing; k(0) < 0)
lo, hi = mp.mpf('0.1'), mp.mpf('40')
assert k_arch(lo) < 0 and k_arch(hi) > 0
for _ in range(200):
    mid = (lo + hi) / 2
    if k_arch(mid) < 0:
        lo = mid
    else:
        hi = mid
TAU0 = (lo + hi) / 2
data['tau0'] = float(TAU0)
data['k_at_0'] = float(k_arch(mp.mpf('1e-8')))
print("  tau0 = %.12f   k(0+) = %.6f" % (TAU0, data['k_at_0']), flush=True)


def run_level(X):
    L = mp.log(X)

    def a_k(kk):
        return mp.pi * kk / L

    def M01(kk, c):
        a = a_k(kk)
        return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
            (1 - (-1)**kk * mp.e**(c * L)) / (a * a + c * c)

    def ghat(kk, tau):
        # basis phi_k(w) = sqrt(2/L) sin(a_k (w + L/2)) on [-L/2, L/2],
        # even for odd k; cos transform in closed form
        a = a_k(kk)
        tau = mp.mpf(tau)
        sgn = mp.mpf((-1)**((kk - 1) // 2))
        if abs(tau - a) < mp.mpf('1e-25'):
            main = L / 2 + mp.sin(a * L) / (2 * a)
            return sgn * mp.sqrt(2 / L) * main
        return sgn * mp.sqrt(2 / L) * (
            mp.sin((a - tau) * L / 2) / (a - tau) +
            mp.sin((a + tau) * L / 2) / (a + tau))

    def band(i, j, t_lo, t_hi):
        f = lambda t: ghat(EVEN6[i], t) * ghat(EVEN6[j], t) * k_arch(t)
        if t_hi is None:
            val = mp.quad(f, [t_lo, 60, 200, mp.inf])
        else:
            val = mp.quad(f, [t_lo, t_hi])
        return val / mp.pi

    # tau-side band matrices
    N = mp.zeros(NM, NM)
    F = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(i, NM):
            n_ij = band(i, j, EPS, TAU0)
            f_ij = band(i, j, TAU0, None)
            N[i, j] = n_ij
            F[i, j] = f_ij
            if i != j:
                N[j, i] = n_ij
                F[j, i] = f_ij

    # u-side arch block (155/158 closed form) — the validation gate
    def corr6(i, j, t):
        ai, aj = a_k(i), a_k(j)
        U = L - t
        d, ssum = ai - aj, ai + aj
        ph = aj * t

        def C(w, phase):
            if abs(w) < mp.mpf('1e-30'):
                return U * mp.cos(phase)
            return (mp.sin(w * U + phase) - mp.sin(phase)) / w
        return (1 / L) * (C(d, -ph) - C(ssum, ph))

    def A6sym(i, j, u):
        return (corr6(i, j, u) + corr6(j, i, u)) / 2

    def arch_entry(i, j, sigma):
        A0 = A6sym(i, j, mp.mpf(0))
        s1, s2 = sigma, 1 - sigma

        def f(u):
            K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
            return (mp.e**(-2 * u) * A0 - K * A6sym(i, j, u)) / (1 - mp.e**(-2 * u))
        core = mp.quad(f, [EPS, L])
        return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + f(EPS) * EPS) \
            - A0 * mp.log(1 - mp.e**(-2 * L))

    A_u = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(i, NM):
            val = arch_entry(EVEN6[i], EVEN6[j], HALF)
            A_u[i, j] = val
            if i != j:
                A_u[j, i] = val

    # pole and comb blocks at sigma = 1/2 (for v and the ratio)
    leg = [M01(kk, -HALF) for kk in EVEN6]
    P = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(NM):
            P[i, j] = 2 * leg[i] * leg[j]
    TEETH = []
    for n in prime_powers(2, X + 1):
        n = int(n)
        if n >= 2 and mp.log(n) < L:
            TEETH.append((n, mp.log(n),
                          mp.log(int(Integer(n).prime_factors()[0]))))
    C = mp.zeros(NM, NM)
    for (n, ln, lam) in TEETH:
        wgt = lam * 2 * mp.mpf(n)**(-HALF)
        for i in range(NM):
            for j in range(i, NM):
                c = A6sym(EVEN6[i], EVEN6[j], ln)
                C[i, j] += wgt * c
                if i != j:
                    C[j, i] += wgt * c

    M = mp.zeros(NM, NM)
    for i in range(NM):
        for j in range(NM):
            M[i, j] = P[i, j] - C[i, j] + A_u[i, j]
    E, V = mp.eigsy(M)
    evs = [mp.mpf(E[i]) for i in range(NM)]
    o = sorted(range(NM), key=lambda i: evs[i])

    def unit(v):
        nn = mp.sqrt(sum(x * x for x in v))
        return [x / nn for x in v]
    v = unit([V[r, o[0]] for r in range(NM)])
    m0 = unit(leg)
    sig = HALF + mp.mpf('0.01')
    legA = [M01(kk, sig - 1) for kk in EVEN6]
    legB = [M01(kk, sig) for kk in EVEN6]
    D = unit([legA[i] - legB[i] for i in range(NM)])

    def quad_form(g, Mat):
        return float(sum(g[i] * sum(Mat[i, j] * g[j] for j in range(NM))
                         for i in range(NM)))

    out = {'qmin': float(evs[o[0]]), 'teeth': len(TEETH)}
    # the gate: tau-side total vs u-side, entrywise max dev on the quads
    gate_dev = 0.0
    for g, nm in [(v, 'v'), (m0, 'm0'), (D, 'D')]:
        tau_tot = quad_form(g, N) + quad_form(g, F)
        u_tot = quad_form(g, A_u)
        gate_dev = max(gate_dev, abs(tau_tot - u_tot) / max(abs(u_tot), 1e-30))
        near = quad_form(g, N)
        far = quad_form(g, F)
        pay = quad_form(g, P)
        out[nm] = {'near': near, 'far': far, 'pay': pay,
                   'arch_u': u_tot,
                   'rho_near': abs(near) / pay if pay > 0 else None}
    out['gate_rel_dev'] = gate_dev
    return out


rows = {}
for X in [5, 13, 30]:
    rows[str(X)] = run_level(X)
    r = rows[str(X)]
    print("  x=%-3d gate=%.2e  qmin=%+.3e" % (X, r['gate_rel_dev'], r['qmin']),
          flush=True)
    for nm in ['v', 'm0', 'D']:
        w = r[nm]
        print("        %-2s near=%+.6f far=%+.6f pay=%.6f  rho_near=%.6f"
              % (nm, w['near'], w['far'], w['pay'], w['rho_near']), flush=True)
data['rows'] = rows

gates = [rows[k]['gate_rel_dev'] for k in rows]
checks["GATE tau-side arch reproduces u-side (rel dev < 1e-6, all levels)"] = \
    bool(all(g < 1e-6 for g in gates))
rhos_v = [rows[k]['v']['rho_near'] for k in rows]
rhos_m0 = [rows[k]['m0']['rho_near'] for k in rows]
checks["P-159a rho_near < 1 for v and m0 at every level"] = \
    bool(all(r < 1 for r in rhos_v + rhos_m0))
mono = all(rhos_m0[i] < rhos_m0[i + 1] for i in range(len(rhos_m0) - 1)) or \
    all(rhos_m0[i] > rhos_m0[i + 1] for i in range(len(rhos_m0) - 1))
checks["P-159b rho_near(m0, x) monotone across {5,13,30}"] = bool(mono)
data['rho_m0_sequence'] = [float(r) for r in rhos_m0]
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
nfail = 0
for kk, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", kk))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "159_arch_band_ratio.json"), "w") as f:
    json.dump({"checks": {c: bool(val) for c, val in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/159_arch_band_ratio.json")
