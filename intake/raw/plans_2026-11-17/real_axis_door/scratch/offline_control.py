"""Quick test (scratch, not an experiment; no proposal, no receipt). Run from the repository root:
  sage -python intake/raw/plans_2026-11-17/real_axis_door/scratch/offline_control.py gate
  sage -python intake/raw/plans_2026-11-17/real_axis_door/scratch/offline_control.py run <out.jsonl> <key> <x,x,...>
  sage -python intake/raw/plans_2026-11-17/real_axis_door/scratch/offline_control.py table <out.jsonl>

Question. By hand (session of 2026-11-17): if the bottom eigenfunctions of a Weil form on growing windows stay
exponentially localised (rate above 1/2), the bottom eigenvalue tends to 0, so it is >= 0 at every level. Contrapositive,
testable where off-line zeros exist: when the bottom eigenvalue goes negative and stays there, the ground state cannot
stay localised. If a ground state stays localised while its eigenvalue stays negative as the window grows, the argument
is wrong.

Functions (Gamma_C, conductor 20, pole at 1; from compute/sage/dh_control, used unchanged: coef_B, lambda_from_coef):
  zK    zeta_K, K = Q(sqrt -5) (c = 1): an Euler product, the baseline
  B0.5  (Z1 + Z2/2)/2 = 0.75 zeta_K + 0.25 L(chi_-4) L(chi_5): off-line pairs from 0.834 + 15.407 i
  B3    (Z1 + 3 Z2)/2 = 2 zeta_K - L(chi_-4) L(chi_5): off-line zeros from height 3.66
Davenport-Heilbronn itself is out of reach of these windows (its first off-line zero is at height 85.7; receipt
2026-10-25_dh_control).

Form: the door's form of door_ground_states on [-a, a], a = (1/2) log x, basis P_{2i+parity}(w/a), J = 64, 70 digits:
  arch = Ar (Gamma_R(s), as for zeta) + A1 (dedekind_gaussian.arch_chi_mats: Gamma_R(s+1), q = 4) + log 5 * Gram
  comb = -2 sum_{2 <= n < x} Lambda_F(n) n^(-1/2) * autocorrelation at log n   (every n, not only prime powers)
  pole = +2 c c^T (even), -2 s s^T (odd).
level_par's arch and pole blocks are copied from door_ground_states.level_par (its prime block left out).

gate: explicit formula on a smooth test function g = (1 - u^2)^6, u = w/a, at x = 20: the form's value against the sum
over the stored zeros (line zeros 2 ghat(i gamma)^2, off-line pairs 4 Re ghat(beta - 1/2 + i gamma)^2), for zK-free
checks on B0.5 and B3 (zero lists of 2026-10-25_dh_control to height 100).

Per level and parity: the lowest eigenvalue; for the lower of the two sectors the eigenfunction's edge ratio
|g(a)| / max |g|, the share of int g^2 in |w| > 0.8 a, the moment int g^2 e^(2 c |w|) / int g^2 at c = 0.6 (a flat
profile gives (e^(2ca) - 1)/(2ca)), the number of sign changes on (0, a).
"""
import sys, os, json, time, math
from multiprocessing import get_context

ROOT = os.getcwd()
for d in ("dh_control", "breathing_ladder", "dedekind_gaussian", "widen_budget", "door_ground_states"):
    sys.path.insert(0, os.path.join(ROOT, "compute", "sage", d))
import widen_budget as wb
import dedekind_gaussian as dg
import door_ground_states as dgs
import common as dhc

CE = ".lake/breathing/cache64.json"
CO = ".lake/door/cache_odd64.json"
J, DPS, NQ = 64, 70, 360
NMAX = 80
CEXP = 0.6
ZEROS = {"B0.5": "compute/receipts/2026-10-25_dh_control/zeros_B0.5.json",
         "B3": "compute/receipts/2026-10-25_dh_control/zeros_B3.json"}


def lam_list(mp, key):
    if key == "zK":
        coef = dhc.coef_zk
    elif key == "B0.5":
        coef = lambda n: dhc.coef_B(n, mp.mpf(1) / 2)
    elif key == "B3":
        coef = lambda n: dhc.coef_B(n, 3)
    else:
        raise ValueError(key)
    return dhc.lambda_from_coef(coef, NMAX)


def build(mp, data, nodes, xs, parity, lam):
    """The form's matrix F and the Gram G on the basis P_{2i+parity}(w/a)."""
    x = mp.mpf(xs); a = mp.log(x) / 2
    K = 4 * J + 2
    # --- copied from door_ground_states.level_par: zeta's arch block and the pole vector
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    # --- the comb, every n with 2 <= n < x: sum_n c_n (f0 + v_n sum_k leg_k P_k(v_n - 1))
    S0 = mp.mpf(0); Tk = [mp.mpf(0)] * K; used = []
    for n in range(2, int(mp.floor(x)) + 1):
        if not (n < x) or lam[n] == 0: continue
        cn = lam[n] / mp.sqrt(n); vn = mp.log(n) / a
        Pn = wb.legendre_vals(mp, vn - 1, K - 1)
        S0 += cn
        for k in range(K): Tk[k] += cn * vn * Pn[k]
        used.append(n)
    G = mp.matrix(J, J); Ar = mp.matrix(J, J); Cb = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
            cb = -2 * a * (f0 * S0 + mp.fsum(leg[k] * Tk[k] for k in range(len(leg))))
            Cb[i, j] = Cb[j, i] = cb
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J + 1)
        h = mp.cosh(a * u / 2) if parity == 0 else mp.sinh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i + parity] * h
    c = mp.matrix([a * t for t in c])
    A1, _ = dg.arch_chi_mats(mp, data, nodes, xs, J, G, Ar)
    F = Ar + A1 + mp.log(5) * G + Cb + (2 if parity == 0 else -2) * (c * c.T)
    return a, G, F, used


def profile(a, v, parity):
    import numpy as np
    from numpy.polynomial import legendre as Lg
    u = np.linspace(0.0, 1.0, 4001)
    co = np.zeros(2 * len(v) + 1)
    for i, t in enumerate(v): co[2 * i + parity] = t
    g = Lg.legval(u, co)
    g2 = g * g
    tot = np.trapezoid(g2, u)
    out = {"edge": float(abs(g[-1]) / np.max(np.abs(g))),
           "outer": float(np.trapezoid(g2[u >= 0.8], u[u >= 0.8]) / tot),
           "moment": float(np.trapezoid(g2 * np.exp(2 * CEXP * a * u), u) / tot),
           "flat": float(math.expm1(2 * CEXP * a) / (2 * CEXP * a)),
           "signs": int(np.sum(np.sign(g[:-1]) * np.sign(g[1:]) < 0)),
           "tail": float(max(abs(t) for t in v[-4:]) / max(abs(t) for t in v))}
    return out


def _task(task):
    import mpmath as mp
    key, xs = task
    mp.mp.dps = DPS
    t0 = time.time()
    nodes = wb.gl_nodes(mp, NQ)
    lam = lam_list(mp, key)
    row = {"key": key, "x": xs}
    for parity, cache in ((0, CE), (1, CO)):
        data = dgs.load(cache, mp, J)
        a, G, F, used = build(mp, data, nodes, xs, parity, lam)
        vals, vecs = dgs.eig_low(mp, F, G, 2)
        sec = "even" if parity == 0 else "odd"
        v = [float(t) for t in vecs[0]]
        row[sec] = {"mu": [mp.nstr(t, 30) for t in vals], "vec": v, "prof": profile(float(a), v, parity)}
        row["a"] = float(a); row["n_comb"] = len(used)
    row["wall_s"] = round(time.time() - t0, 1)
    return row


def stage_run(out, key, xs):
    t0 = time.time()
    with get_context("spawn").Pool(min(12, len(xs))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, [(key, x) for x in xs], chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"{key} x={r['x']}: even {float(r['even']['mu'][0]):+.4e} odd {float(r['odd']['mu'][0]):+.4e} "
                  f"({r['wall_s']}s; {k + 1}/{len(xs)}, {time.time() - t0:.0f}s)", flush=True)


def stage_gate():
    import mpmath as mp
    import numpy as np
    from numpy.polynomial import legendre as Lg
    mp.mp.dps = DPS
    nodes = wb.gl_nodes(mp, NQ)
    data = dgs.load(CE, mp, J)
    xs = "20"
    # g(u) = (1 - u^2)^6 in even Legendre coefficients (exact up to degree 12)
    xg, wg = Lg.leggauss(60)
    gv = (1 - xg ** 2) ** 6
    v = [float((4 * i + 1) / 2 * np.sum(wg * gv * Lg.legval(xg, [0] * (2 * i) + [1]))) if i <= 6 else 0.0 for i in range(J)]
    vm = mp.matrix([mp.mpf(t) for t in v])
    for key in ("B0.5", "B3"):
        lam = lam_list(mp, key)
        a, G, F, used = build(mp, data, nodes, xs, 0, lam)
        geo = float((vm.T * F * vm)[0])
        af = float(a)
        z = json.load(open(ZEROS[key]))
        xq, wq = Lg.leggauss(400)
        w = af * xq; wt = af * wq; g = (1 - xq ** 2) ** 6
        gh = lambda zz: np.sum(wt * g * np.exp(zz * w))
        line = sum(2 * gh(1j * t).real ** 2 for t in z["line_zeros"])
        off = sum(m * 4 * (gh(complex(b - 0.5, t)) ** 2).real for b, t, m in z["offline_right_halfplane"])
        print(f"gate {key} x = {xs}: form {geo:.10e}; zeros {line + off:.10e} (line {line:.6e}, off-line {off:.6e}); "
              f"rel diff {abs(geo - line - off) / abs(geo):.2e}; comb terms {len(used)}", flush=True)


def stage_table(path):
    rows = {}
    for l in open(path):
        r = json.loads(l); rows[(r["key"], float(r["x"]))] = r
    for key in ("zK", "B0.5", "B3"):
        ks = sorted(x for k, x in rows if k == key)
        if not ks: continue
        print(f"\n{key}")
        print("     x      a    bottom even    bottom odd    lower  edge      outer   moment  (flat)  signs  tail")
        for x in ks:
            r = rows[(key, x)]
            me, mo = float(r["even"]["mu"][0]), float(r["odd"]["mu"][0])
            sec = "even" if me <= mo else "odd"
            p = r[sec]["prof"]
            print(f"  {x:5.1f}  {r['a']:.3f}  {me:+.4e}  {mo:+.4e}   {sec:4}  {p['edge']:.2e}  {p['outer']:.4f}  "
                  f"{p['moment']:6.3f}  {p['flat']:6.3f}  {p['signs']:3d}   {p['tail']:.0e}")


if __name__ == "__main__":
    if sys.argv[1] == "gate":
        stage_gate()
    elif sys.argv[1] == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4].split(","))
    else:
        stage_table(sys.argv[2])
