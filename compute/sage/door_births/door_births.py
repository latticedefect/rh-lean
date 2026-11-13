"""door_births (registered: compute/receipts/2026-11-13_door_births/proposal.md, commit 8d851f77).
A copy of compute/sage/door_ground_states/door_ground_states.py (door_ground_states, commit 861d57d9) with only these changes:
NLOW = 10; transform zeros for the lowest eigenvector of each sector only; a field `rung 5`, Q(sqrt 5) = zeta * L(., chi5): archimedean
matrix Ar + (Ar + log 5 * G), prime weights 1 + chi5(m), the same pole vector; the births analysis and controls C1-C5 of the proposal.

Pole term of qWeil on a real function: 2 A+ A-, A+- = int g e^{+-w/2}: +2 (c^T v)^2 on the even sector, -2 (s^T v)^2 on the odd.

Usage (repository root, `sage -python`):
  door_births.py run <cache_even> <cache_odd> <out.jsonl> <J> <dps> <N> <rung> <x,..>   one row per x, parallel (rung 1, 2, 5)
  door_births.py analyze <ladder.jsonl> <conv.jsonl> <prec.jsonl> <repro.jsonl> <stored ladder.jsonl> <golden jsonl,..> <receipt dir>
"""
import sys, os, json, time
from fractions import Fraction
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
sys.path.insert(0, os.path.join(HERE, '..', 'dedekind_gaussian'))
sys.path.insert(0, os.path.join(HERE, '..', 'breathing_ladder'))
import widen_budget as wb
import dedekind_gaussian as dg
import breathing_ladder as bl

NPROC = 14
NLOW = 10
TAU_MAX, TAU_STEP = 40.0, 0.005
GAMMA1 = {1: 14.134725141734695, 2: 6.020948904697597}

# ---------------------------------------------------------------- odd autocorrelation cache (Sage), C7
_S = {}
def _pair_odd(task):
    jmax, i, j = task
    if not _S:
        wb._sage_init(jmax)
        _S.update(wb._S)
    U, V, T, s, P, PT = _S['U'], _S['V'], _S['T'], _S['s'], _S['P'], _S['PT']
    h = P[2 * i + 1](U) * P[2 * j + 1](U + V)
    H = h.integral(U)
    r = H.subs(U=1 - V) - H.subs(U=-1)
    F = r.univariate_polynomial()(s) if r != 0 else T(0)
    f0 = F(0)
    from sage.all import QQ
    assert f0 == (QQ(2) / (4 * i + 3) if i == j else 0)           # C7: int P_{2i+1} P_{2j+1} = delta 2/(4i+3)
    assert F(2) == 0                                              # C7: the autocorrelation vanishes at 2a
    q = (F - f0) // s
    assert q * s + f0 == F
    qc = q(s + 1)
    leg = [0] * (qc.degree() + 1) if qc != 0 else [0]
    rem = qc
    while rem != 0:
        d = rem.degree(); c = rem.leading_coefficient() / PT[d].leading_coefficient()
        leg[d] = c; rem = rem - c * PT[d]
    assert sum(c * PT[k] for k, c in enumerate(leg)) == qc
    return (i, j, str(f0), [str(c) for c in leg])

def stage_polys_odd(jmax, cache):
    tasks = [(jmax, i, j) for i in range(jmax) for j in range(i, jmax)]
    tasks.sort(key=lambda t: -(t[1] + t[2]))
    out = {}; t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool:
        for k, (i, j, f0, leg) in enumerate(pool.imap_unordered(_pair_odd, tasks, chunksize=1)):
            out[f"{i},{j}"] = [f0, leg]
            if k % 200 == 0: print(f"polys_odd {k}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    json.dump({"jmax": jmax, "basis": "legendre_odd", "repr": "f0 + v * sum leg_k P_k(v-1)", "pairs": out},
              open(cache, "w"))
    print(f"polys_odd done: {len(out)} pairs, {time.time() - t0:.0f}s (C7 asserted on every pair)", flush=True)

# ---------------------------------------------------------------- matrices
_C = {}
def load(cache, mp, J):
    key = (cache, mp.mp.dps, J)
    if key not in _C:
        raw = json.load(open(cache))['pairs']
        _C[key] = {(i, j): (mp.mpf(Fraction(raw[f"{i},{j}"][0])), [mp.mpf(Fraction(c)) for c in raw[f"{i},{j}"][1]])
                   for i in range(J) for j in range(i, J)}
    return _C[key]

def level_par(mp, data, nodes, xs, J, parity):
    """breathing_ladder.level_real on the basis P_{2i+parity}(w/a); pole vector cosh (even) or sinh (odd)."""
    x = mp.mpf(xs); a = mp.log(x) / 2
    K = 4 * J + 2
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = wb.legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    ms = [m for m in range(2, int(mp.floor(x)) + 1) if wb.mangoldt(m) and m < x]
    pv = {}
    for m in ms:
        vm = mp.log(m) / a
        pv[m] = (mp.log(wb.mangoldt(m)) / mp.sqrt(m), vm, wb.legendre_vals(mp, vm - 1, K - 1))
    G = mp.matrix(J, J); Ar = mp.matrix(J, J); Pr = {m: mp.matrix(J, J) for m in ms}
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
            for m in ms:
                cm, vm, Pm = pv[m]
                Fv = f0 + vm * mp.fsum(leg[k] * Pm[k] for k in range(len(leg)))
                Pr[m][i, j] = Pr[m][j, i] = -2 * a * cm * Fv
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J + 1)
        h = mp.cosh(a * u / 2) if parity == 0 else mp.sinh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i + parity] * h
    c = mp.matrix([a * t for t in c])
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "c": c}

def chi5(m):
    """the Legendre symbol (m/5), completely multiplicative, 0 at multiples of 5."""
    return {0: 0, 1: 1, 2: -1, 3: -1, 4: 1}[m % 5]

def form_M(mp, data, nodes, xs, J, L, rung):
    G, Ar, Pr = L["G"], L["Ar"], L["Pr"]
    M = Ar.copy(); two = None
    if rung == 1:
        for m, P in Pr.items(): M += P
    elif rung == 5:
        M += Ar + mp.log(5) * G
        for m, P in Pr.items():
            w = 1 + chi5(m)
            if w: M += w * P
    else:
        A1, A2 = dg.arch_chi_mats(mp, data, nodes, xs, J, G, Ar)
        scale = max(abs(A1[i, j]) for i in range(J) for j in range(J))
        two = float(max(abs(A1[i, j] - A2[i, j]) for i in range(J) for j in range(J)) / scale)
        M += A1
        for m, P in Pr.items():
            w = 1 + dg.chi4(m)
            if w: M += w * P
    return M, two

def eig_low(mp, F, G, nlow):
    """lowest nlow eigenvalues of F with respect to G and their G-normalised eigenvectors."""
    J = F.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * F * Li.T; B = (B + B.T) / 2
    E, Q = mp.eigsy(B)
    order = sorted(range(J), key=lambda k: E[k])[:nlow]
    vals, vecs = [], []
    for k in order:
        y = mp.matrix(J, 1)
        for i in range(J): y[i] = Q[i, k]
        v = Li.T * y
        vals.append(E[k]); vecs.append([v[i] for i in range(J)])
    return vals, vecs

def ghat(a, v, parity, t):
    """sum_i v_i 2a (-1)^i j_{2i+parity}(a t) (float64): the cosine transform (even), the sine transform (odd)."""
    import numpy as np
    from scipy.special import spherical_jn
    J = len(v)
    vv = np.array(v, dtype=float) * np.array([(-1) ** i for i in range(J)], dtype=float) * 2 * a
    t = np.atleast_1d(t)
    return np.array([spherical_jn(2 * i + parity, a * t) for i in range(J)]).T @ vv

def transform_zeros(a, v, parity):
    import numpy as np
    ts = np.arange(TAU_STEP, TAU_MAX + TAU_STEP / 2, TAU_STEP)
    f = ghat(a, v, parity, ts)
    zs = []
    for k in np.nonzero(np.sign(f[:-1]) * np.sign(f[1:]) < 0)[0]:
        lo, hi, flo = ts[k], ts[k + 1], f[k]
        for _ in range(40):
            mid = (lo + hi) / 2; fm = ghat(a, v, parity, mid)[0]
            if flo * fm <= 0: hi = mid
            else: lo, flo = mid, fm
        zs.append(float((lo + hi) / 2))
    return zs

def c6_check(a, v, parity):
    """C6: Bessel formula against Gauss-Legendre quadrature of int g(w) cos/sin(tau w) dw at tau = 1, 7, 14, 21."""
    import numpy as np
    from numpy.polynomial import legendre as Lg
    xg, wg = Lg.leggauss(400)
    w = a * xg; wt = a * wg
    J = len(v)
    g = sum(v[i] * Lg.legval(xg, [0] * (2 * i + parity) + [1]) for i in range(J))
    taus = np.array([1.0, 7.0, 14.0, 21.0])
    trig = np.cos if parity == 0 else np.sin
    quad = np.array([np.sum(wt * g * trig(t * w)) for t in taus])
    bes = ghat(a, v, parity, taus)
    return float(np.max(np.abs(quad - bes)) / max(np.max(np.abs(quad)), 1e-300))

def _task(task):
    import mpmath as mp
    ce, co, xs, J, dps, N, rung = task
    mp.mp.dps = dps
    t0 = time.time()
    nodes = wb.gl_nodes(mp, N)
    row = {"rung": rung, "x": xs, "J": J, "dps": dps, "N": N}
    for parity, cache in ((0, ce), (1, co)):
        data = load(cache, mp, J)
        L = level_par(mp, data, nodes, xs, J, parity)
        M, two = form_M(mp, data, nodes, xs, J, L, rung)
        c = L["c"]
        sign = 2 if parity == 0 else -2
        F = M + sign * (c * c.T)
        vals, vecs = eig_low(mp, F, L["G"], NLOW)
        af = float(L["a"])
        fv = [[float(t) for t in v] for v in vecs]
        sec = "even" if parity == 0 else "odd"
        row[sec] = {"mu": [mp.nstr(t, 40) for t in vals], "vec": fv,
                    "zeros": [transform_zeros(af, fv[0], parity)], "archchi_twoways_rel": two}
        if parity == 0:
            pf, _ = bl.cmin_all(mp, M, L["G"], c, NLOW)
            row["pf_even"] = [mp.nstr(t, 40) for t in pf]
            row["a"] = af
            row["primes"] = sorted(L["Pr"].keys())
        if (rung == 1 and abs(float(xs) - 3) < 1e-9) or (rung == 2 and abs(float(xs) - 10) < 1e-9):
            row.setdefault("c6", {})[sec] = c6_check(af, fv[0], parity)
    row["wall_s"] = round(time.time() - t0, 1)
    return row

def stage_run(ce, co, out, J, dps, N, rung, xs):
    tasks = [(ce, co, x, J, dps, N, rung) for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 20 == 0:
                print(f"rung {rung} x={r['x']} J={J}: mu1 even {float(r['even']['mu'][0]):.4e} odd {float(r['odd']['mu'][0]):.4e} "
                      f"pf {float(r['pf_even'][0]):.4e} ({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- analysis (door_births)
SPACING = {1: 0.5, 2: 0.5, 5: 5 ** 0.5 / 4}
UVAR = {1: lambda x: x, 2: lambda x: x ** 0.5, 5: lambda x: x ** 0.5}
POINTS = {1: [(4.80, "e"), (5.80, "e"), (6.80, "e"), (7.80, "e"), (4.29, "o"), (5.29, "o"), (6.29, "o"), (7.29, "o")],
          2: [(4.975, "e"), (5.975, "e"), (6.975, "e"), (5.471, "o"), (6.471, "o")]}

def logs(row, sec):
    import math
    return [math.log10(float(m)) for m in row[sec]["mu"]]

def births(rows, rung, thr):
    """(u, parity, k): the u where log10 mu_k of a sector first falls below thr, linear interpolation in u."""
    out = []
    U = [UVAR[rung](float(r["x"])) for r in rows]
    for sec in ("even", "odd"):
        L = [logs(r, sec) for r in rows]
        for k in range(NLOW):
            for i in range(len(rows) - 1):
                l0, l1 = L[i][k], L[i + 1][k]
                if l0 > thr >= l1:
                    out.append((U[i] + (thr - l0) * (U[i + 1] - U[i]) / (l1 - l0), sec[0], k + 1)); break
    return sorted(out)

def slope(bs):
    n = len(bs)
    if n < 2: return None
    xs = list(range(n)); ys = [b[0] for b in bs]
    mx, my = sum(xs) / n, sum(ys) / n
    return sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)

def copy_dev(rows, rung):
    import math
    s = SPACING[rung]
    U = [UVAR[rung](float(r["x"])) for r in rows]
    S = [sorted(logs(r, "even") + logs(r, "odd")) for r in rows]
    def at(n, u):
        for i in range(len(U) - 1):
            if U[i] <= u <= U[i + 1]:
                t = (u - U[i]) / (U[i + 1] - U[i]); return S[i][n] * (1 - t) + S[i + 1][n] * t
        return None
    devs = []
    for i, u in enumerate(U):
        for n in range(2 * NLOW - 1):
            if S[i][n + 1] < -2:
                v = at(n, u - s)
                if v is not None: devs.append(S[i][n + 1] - v)
    return devs

def lzeros_chi5(tmax=20.0, step=0.05):
    """zeros of (5/pi)^{s/2} Gamma(s/2) L(s, chi5) on s = 1/2 + it, 0 < t < tmax (real there: chi5 even, root number 1)."""
    import mpmath as mp
    mp.mp.dps = 30
    chi = [0, 1, -1, -1, 1]
    def Z(t):
        s = mp.mpf(1) / 2 + 1j * mp.mpf(t)
        v = (mp.mpf(5) / mp.pi) ** (s / 2) * mp.gamma(s / 2) * mp.dirichlet(s, chi)
        return v
    zs, imag = [], 0.0
    t0 = step; f0 = Z(t0)
    t = t0
    while t < tmax:
        t1 = t + step; f1 = Z(t1)
        imag = max(imag, float(abs(mp.im(f1)) / max(abs(f1), mp.mpf(10) ** -25)))
        if mp.re(f0) * mp.re(f1) < 0:
            zs.append(float(mp.findroot(lambda y: mp.re(Z(y)), (t, t1), solver="bisect", tol=1e-20)))
        t, f0 = t1, f1
    return zs, imag

def lambda_K(m):
    """Lambda_K(m) = sum over prime ideals P, k >= 1 with N(P)^k = m of log N(P), for K = Q(sqrt 5), by the splitting law."""
    import math
    p = next((q for q in range(2, m + 1) if m % q == 0), None)
    if p is None: return 0.0
    k = 0; mm = m
    while mm % p == 0: mm //= p; k += 1
    if mm != 1: return 0.0
    if p == 5: return math.log(5)
    if p % 5 in (1, 4): return 2 * math.log(p)
    return 2 * math.log(p) if k % 2 == 0 else 0.0

def stage_analyze(out, conv, prec, repro, stored, golden, rdir):
    import math
    R = [json.loads(l) for l in open(out) if l.strip()]
    C = [json.loads(l) for l in open(conv) if l.strip()]
    Pp = [json.loads(l) for l in open(prec) if l.strip()]
    Rp = [json.loads(l) for l in open(repro) if l.strip()]
    St = [json.loads(l) for l in open(stored) if l.strip()]
    Gd = [json.loads(l) for f in golden.split(",") for l in open(f) if l.strip()]
    find = lambda S, rung, x: next((r for r in S if r["rung"] == rung and abs(float(r["x"]) - float(x)) < 1e-9), None)
    ctl, fail = {}, {1: [], 2: [], 5: []}
    allf = lambda msg: [fail[k].append(msg) for k in fail]
    # C1 no drift
    c1 = 0.0
    for r in Rp:
        b = find(St, r["rung"], r["x"])
        if b is None: allf(f"C1 missing stored {r['rung']} {r['x']}"); continue
        for sec in ("even", "odd"):
            for k in range(4):
                c1 = max(c1, abs(float(r[sec]["mu"][k]) - float(b[sec]["mu"][k])) / abs(float(b[sec]["mu"][k])))
    ctl["C1_rel"] = c1; ctl["C1_rows"] = len(Rp)
    if c1 > 1e-8 or len(Rp) < 4: allf(f"C1 {c1:.1e}")
    # C2 truncation and precision
    c2j = {}; c2p = {}
    for c in C:
        b = find(R, c["rung"], c["x"])
        if b is None: fail[c["rung"]].append(f"C2 missing {c['x']}"); continue
        d = 0.0
        for sec in ("even", "odd"):
            for lc, lb in zip(logs(c, sec), logs(b, sec)):
                if min(lc, lb) < -1: d = max(d, abs(lc - lb))
        c2j[f"{c['rung']}@{c['x']}"] = d
        if d > 0.05: fail[c["rung"]].append(f"C2 J=80 {c['x']}: {d:.3f}")
    for c in Pp:
        b = find(R, c["rung"], c["x"])
        if b is None: fail[c["rung"]].append(f"C2 missing prec {c['x']}"); continue
        d = max(abs(float(c[sec]["mu"][k]) - float(b[sec]["mu"][k])) / abs(float(b[sec]["mu"][k]))
                for sec in ("even", "odd") for k in range(NLOW))
        c2p[f"{c['rung']}@{c['x']} N={c['N']} dps={c['dps']}"] = d
        if d > 1e-6: fail[c["rung"]].append(f"C2 prec {c['x']} N={c['N']} dps={c['dps']}: {d:.1e}")
    ctl["C2_J80_maxlog"] = c2j; ctl["C2_prec_rel"] = c2p
    if len([k for k in c2j]) < 6 or len(c2p) < 6: allf("C2 incomplete")
    # C3 Q(sqrt 5)'s prime side
    c3 = max(abs((math.log(wb.mangoldt(m)) if wb.mangoldt(m) else 0.0) * (1 + chi5(m)) - lambda_K(m)) for m in range(2, 61))
    ctl["C3_max"] = c3
    if c3 > 1e-12: fail[5].append(f"C3 {c3:.1e}")
    # C4 Q(sqrt 5)'s form: the even ground state's lowest transform zero at x = 30
    lz, imag = lzeros_chi5()
    zK = sorted(lz + [14.134725141734695])
    r30 = find(R, 5, "30.00") or find(R, 5, "30.0") or find(R, 5, "30")
    z0 = r30["even"]["zeros"][0][0] if r30 and r30["even"]["zeros"][0] else None
    ctl["C4"] = {"L_chi5_zeros_below_20": lz, "imag_rel_max": imag, "zetaK_lowest": zK[0], "ground_zero_x30": z0,
                 "rel": (abs(z0 - zK[0]) / zK[0]) if z0 else None}
    if z0 is None or abs(z0 - zK[0]) / zK[0] > 0.01: fail[5].append(f"C4 {z0} vs {zK[0]:.6f}")
    # C5 against the golden runs
    c5 = {}
    for lev in (5, 10, 15, 20):
        g = [r for r in Gd if r.get("n") == lev and r.get("golden_n") is not None]
        if not g: fail[5].append(f"C5 no golden value at {lev}"); continue
        gv = float(max(g, key=lambda r: r["J"])["golden_n"])
        r = next((q for q in R if q["rung"] == 5 and abs(float(q["x"]) - lev) < 1e-9), None)
        if r is None: fail[5].append(f"C5 missing level {lev}"); continue
        mine = float(r["pf_even"][0])
        c5[lev] = {"golden": gv, "J_golden": max(g, key=lambda r: r["J"])["J"], "door_births": mine, "rel": abs(mine - gv) / abs(gv)}
        if abs(mine - gv) / abs(gv) > 0.01: fail[5].append(f"C5 level {lev}: {mine:.6e} vs {gv:.6e}")
    ctl["C5"] = c5
    # the parts
    res = {}
    for rung in (1, 2, 5):
        rows = sorted([r for r in R if r["rung"] == rung], key=lambda r: float(r["x"]))
        s = SPACING[rung]
        B = {thr: births(rows, rung, thr) for thr in (-1, -2, -3)}
        b2 = B[-2]
        same = sum(1 for i in range(len(b2) - 1) if b2[i][1] == b2[i + 1][1])
        sl = slope(b2)
        if fail[rung] or len(b2) < 4: vb = "inconclusive"
        elif same == 0 and abs(sl - s) <= 0.06 * s: vb = "positive"
        elif same >= 2 or abs(sl - s) > 0.15 * s: vb = "negative"
        else: vb = "inconclusive"
        part = {"births": {str(t): [[round(u, 4), p, k] for u, p, k in B[t]] for t in B},
                "slopes": {str(t): slope(B[t]) for t in B}, "same_parity_pairs": same, "predicted_spacing": s, "B": vb}
        if rung in POINTS:
            used, worst, missing = set(), 0.0, []
            for u, p in POINTS[rung]:
                cand = [(abs(b[0] - u), i) for i, b in enumerate(b2) if b[1] == p and i not in used]
                if not cand: missing.append((u, p)); continue
                d, i = min(cand); used.add(i); worst = max(worst, d)
            lo, hi = min(u for u, _ in POINTS[rung]) - 0.5, max(u for u, _ in POINTS[rung]) + 0.5
            extra = [b for i, b in enumerate(b2) if i not in used and lo <= b[0] <= hi]
            if fail[rung]: vp = "inconclusive"
            elif not missing and not extra and worst <= 0.25: vp = "positive"
            elif missing or extra or worst > 0.5: vp = "negative"
            else: vp = "inconclusive"
            part.update({"P_worst": worst, "P_missing": missing, "P_extra": [list(b) for b in extra], "P": vp})
        dv = copy_dev(rows, rung)
        med = sorted(abs(d) for d in dv)[len(dv) // 2] if dv else None
        mx = max(abs(d) for d in dv) if dv else None
        if fail[rung] or not dv: vc = "inconclusive"
        elif med <= 0.35 and mx <= 1.0: vc = "positive"
        elif med > 0.7: vc = "negative"
        else: vc = "inconclusive"
        part.update({"copy_n": len(dv), "copy_median": med, "copy_max": mx,
                     "copy_mean": (sum(dv) / len(dv)) if dv else None, "C": vc, "failed_controls": fail[rung],
                     "levels": len(rows)})
        res[rung] = part
    def overall(key, rungs):
        v = [res[r][key] for r in rungs]
        return "negative" if "negative" in v else ("positive" if all(t == "positive" for t in v) else "inconclusive")
    verdict = {"B": overall("B", (1, 2, 5)), "P": overall("P", (1, 2)), "C": overall("C", (1, 2, 5))}
    json.dump({"controls": ctl, "rungs": res, "verdict": verdict}, open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1)
    name = {1: "ζ (u = x)", 2: "ℚ(i) (u = √x)", 5: "ℚ(√5) (u = √x)"}
    Lines = ["# door_births — results (written by the analyze stage)", "",
             f"VERDICT (registered rule, proposal 8d851f77): B {verdict['B']}; P {verdict['P']}; C {verdict['C']}.", "",
             "## Controls", "",
             f"- C1 (no drift): max relative difference to the stored door_ground_states eigenvalues {ctl['C1_rel']:.2e} over {ctl['C1_rows']} rows.",
             f"- C2 (J = 80 against 64, max |Δ log₁₀ μ| over μ < 10⁻¹): " + ", ".join(f"{k} {v:.3g}" for k, v in c2j.items()) + ".",
             f"- C2 (N = 480, dps = 110, max relative): " + ", ".join(f"{k} {v:.1e}" for k, v in c2p.items()) + ".",
             f"- C3 (ℚ(√5) prime weights against the splitting law, m ≤ 60): max {c3:.1e}.",
             f"- C4 (ℚ(√5) form): zeros of L(·, χ₅) below 20: {', '.join(f'{z:.6f}' for z in lz)} (imaginary part relative ≤ {imag:.1e}); "
             f"ζ_K's lowest {zK[0]:.6f}; the even ground state's lowest transform zero at x = 30: {z0}.",
             f"- C5 (ℚ(√5) photon-free minimum against the golden runs): " +
             ", ".join(f"x = {k}: {v['door_births']:.6e} vs {v['golden']:.6e} (J {v['J_golden']}), rel {v['rel']:.1e}" for k, v in c5.items()) + ".",
             f"- Failed: { {k: v for k, v in fail.items() if v} or 'none'}.", ""]
    for rung in (1, 2, 5):
        p = res[rung]
        Lines += [f"## {name[rung]}: {p['levels']} levels; predicted spacing {p['predicted_spacing']:.4f}", "",
                  f"- B {p['B']}: births at 10⁻²: " + ", ".join(f"{u}{q}{k}" for u, q, k in p['births']['-2']) +
                  f"; least-squares slope {p['slopes']['-2']}; same-parity neighbours {p['same_parity_pairs']}.",
                  f"- at 10⁻¹: slope {p['slopes']['-1']}, births " + ", ".join(f"{u}{q}" for u, q, k in p['births']['-1']) + ".",
                  f"- at 10⁻³: slope {p['slopes']['-3']}, births " + ", ".join(f"{u}{q}" for u, q, k in p['births']['-3']) + "."]
        if "P" in p:
            Lines.append(f"- P {p['P']}: worst offset {p['P_worst']:.3f}, missing {p['P_missing']}, extra {p['P_extra']}.")
        Lines += [f"- C {p['C']}: copy deviation over {p['copy_n']} points: median |dev| {p['copy_median']}, max {p['copy_max']}, "
                  f"mean {p['copy_mean']}.", ""]
        rows = sorted([r for r in R if r["rung"] == rung], key=lambda r: float(r["x"]))
        Lines += ["| x | log₁₀ of the lowest ten (sector) |", "|---|---|"]
        for r in rows[::max(1, len(rows) // 12)] + [rows[-1]]:
            sp = sorted([(math.log10(float(m)), "e") for m in r["even"]["mu"]] + [(math.log10(float(m)), "o") for m in r["odd"]["mu"]])[:10]
            Lines.append(f"| {r['x']} | " + " ".join(f"{v:.2f}{q}" for v, q in sp) + " |")
        Lines.append("")
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(Lines) + "\n")
    print(f"VERDICT: B {verdict['B']}; P {verdict['P']}; C {verdict['C']}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]),
                  sys.argv[9].split(","))
    elif cmd == "analyze": stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6], sys.argv[7], sys.argv[8])
