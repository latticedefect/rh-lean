"""letter_trial_distance (registered: compute/receipts/2026-11-16_letter_trial_distance/proposal.md, commit ab4dda0a1;
amendment 1, quadrature node counts, committed with this script before any computation).

The L2 distance from the trial function of Connes's letter (arXiv:2602.04022, (17)): K_x(w) = e^{w/2} sum_{n <= e^{a-w}}
h_lam(n e^w), h_lam the vanishing-integral combination of the first and third even prolate functions of [-lam, lam],
lam = sqrt(x), a = log(x)/2, to the stored ground state of the door's form (2026-11-12_door_ground_states, rung 1, even
sector, first vector), the centred transforms off the line, and Fact 6.4 on 93 points.

Nothing of the form is recomputed: the ground states and mu_1, mu_2 are read from the earlier receipt's ladder.jsonl.

Usage (repository root, `sage -python`):
  letter_trial_distance.py run <out.jsonl> <all | x,x,...>      one row per level, parallel
  letter_trial_distance.py controls <out.json>                  C1 ... C6
  letter_trial_distance.py analyze <levels.jsonl> <controls.json> <receipt dir>
"""
import sys, os, json, time, math
from multiprocessing import get_context

LADDER = "compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl"
DPS = 50          # mpmath digits
NP = 120          # Legendre basis size for the prolate functions (even indices 0, 2, ..., NP - 2)
NQ = 100          # Gauss-Legendre nodes on each interval between breakpoints (amendment 1)
NQ_THETA = 200    # nodes on [-a, a] for the transform of the stored ground state (amendment 1)
NPROC = 12
SIGMAS = ["0.6", "0.75", "0.9"]
TAUS = list(range(0, 31))
GAMMA1 = 14.134725141734695


# ------------------------------------------------------------------ numerics (mpmath)
def gl_nodes(mp, n):
    """Gauss-Legendre nodes and weights on [-1, 1] at the working precision (Newton on P_n)."""
    out = []
    for i in range(1, n + 1):
        s = mp.cos(mp.pi * (i - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(200):
            p0, p1 = mp.mpf(1), s
            for k in range(1, n):
                p0, p1 = p1, ((2 * k + 1) * s * p1 - k * p0) / (k + 1)
            dp = n * (s * p1 - p0) / (s * s - 1)
            ds = p1 / dp
            s -= ds
            if abs(ds) < mp.mpf(10) ** (-(mp.mp.dps - 5)):
                break
        p0, p1 = mp.mpf(1), s
        for k in range(1, n):
            p0, p1 = p1, ((2 * k + 1) * s * p1 - k * p0) / (k + 1)
        dp = n * (s * p1 - p0) / (s * s - 1)
        out.append((s, 2 / ((1 - s * s) * dp * dp)))
    return out


def legendre_all(mp, s, kmax):
    """[P_0(s), ..., P_kmax(s)]."""
    P = [mp.mpf(1), s]
    for k in range(1, kmax):
        P.append(((2 * k + 1) * s * P[k] - k * P[k - 1]) / (k + 1))
    return P[:kmax + 1]


def prolate_even(mp, c, npsize):
    """The first and third even eigenfunctions on [-1, 1] of -d/ds((1 - s^2) d/ds) + c^2 s^2, as coefficient lists in
    the normalised Legendre functions sqrt(k + 1/2) P_k, k = 0, 2, ..., npsize - 2. Returns (beta0, beta4, eig0, eig4)."""
    ks = list(range(0, npsize, 2))
    n = len(ks)
    A = mp.zeros(n, n)
    c2 = c * c
    for i, k in enumerate(ks):
        A[i, i] = k * (k + 1) + c2 * mp.mpf(2 * k * (k + 1) - 1) / ((2 * k + 3) * (2 * k - 1))
        if i + 1 < n:
            off = c2 * mp.mpf((k + 2) * (k + 1)) / ((2 * k + 3) * mp.sqrt(mp.mpf((2 * k + 1) * (2 * k + 5))))
            A[i, i + 1] = off
            A[i + 1, i] = off
    E, Q = mp.eigsy(A)
    order = sorted(range(n), key=lambda j: E[j])
    j0, j4 = order[0], order[2]
    b0 = [Q[i, j0] for i in range(n)]
    b4 = [Q[i, j4] for i in range(n)]
    return b0, b4, E[j0], E[j4]


def series_even(mp, beta, s):
    """sum_i beta_i sqrt(2i + 1/2) P_{2i}(s)."""
    P = legendre_all(mp, s, 2 * len(beta) - 2)
    return mp.fsum(beta[i] * mp.sqrt(mp.mpf(2 * i) + mp.mpf(1) / 2) * P[2 * i] for i in range(len(beta)))


class Trial:
    """h_lam and K_x at one level."""
    def __init__(self, mp, xs, npsize):
        self.mp = mp
        self.x = mp.mpf(xs)
        self.a = mp.log(self.x) / 2
        self.lam = mp.sqrt(self.x)
        self.c = 2 * mp.pi * self.x
        self.b0, self.b4, self.e0, self.e4 = prolate_even(mp, self.c, npsize)
        self.kappa = self.b0[0] / self.b4[0]          # int psi_0 / int psi_4 (both are beta_0 * sqrt 2)

    def h(self, t):
        mp = self.mp
        s = t / self.lam
        if abs(s) > 1:
            return mp.mpf(0)
        return series_even(mp, self.b0, s) - self.kappa * series_even(mp, self.b4, s)

    def nterms(self, w):
        mp = self.mp
        return int(mp.floor(mp.exp(self.a - w)))

    def K(self, w, n=None):
        mp = self.mp
        if n is None:
            n = self.nterms(w)
        ew = mp.exp(w)
        return mp.exp(w / 2) * mp.fsum(self.h(m * ew) for m in range(1, n + 1))

    def breaks(self, mirror=False):
        """Sorted breakpoints in [-a, a]: -a, a and a - log n (and their mirrors if asked)."""
        mp = self.mp
        pts = {0: -self.a, 1: self.a}
        vals = [-self.a, self.a]
        n = 2
        while True:
            w = self.a - mp.log(n)
            if w <= -self.a:
                break
            vals.append(w)
            if mirror:
                vals.append(-w)
            n += 1
        vals = sorted(vals)
        out = [vals[0]]
        for v in vals[1:]:
            if v - out[-1] > mp.mpf(10) ** (-30):
                out.append(v)
        return out


def theta_fn(mp, vec, a):
    """The stored ground state g(w) = sum_i v_i P_{2i}(w / a), and its squared L2 norm on [-a, a]."""
    v = [mp.mpf(t) for t in vec]
    n2 = mp.fsum(v[i] * v[i] * 2 * a / (4 * i + 1) for i in range(len(v)))

    def g(w):
        P = legendre_all(mp, w / a, 2 * len(v) - 2)
        return mp.fsum(v[i] * P[2 * i] for i in range(len(v)))
    return g, n2


def load_rows():
    rows = {}
    for line in open(LADDER):
        r = json.loads(line)
        if r["rung"] == 1:
            rows[r["x"]] = r
    return rows


def level(xs, npsize=NP, nq=NQ, with_transforms=True):
    import mpmath as mp
    mp.mp.dps = DPS
    t0 = time.time()
    row = load_rows()[xs]
    T = Trial(mp, xs, npsize)
    a = T.a
    g, th2 = theta_fn(mp, row["even"]["vec"][0], a)
    nodes = gl_nodes(mp, nq)
    # K on the pieces between its own breakpoints
    br = T.breaks()
    pts = []                                   # (w, weight, K(w))
    for lo, hi in zip(br[:-1], br[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        n = T.nterms(mid)
        for s, wt in nodes:
            w = mid + half * s
            pts.append((w, half * wt, T.K(w, n)))
    normK2 = mp.fsum(wt * k * k for (w, wt, k) in pts)
    ip = mp.fsum(wt * k * g(w) for (w, wt, k) in pts)
    # <K, K(-.)> on the pieces between the breakpoints and their mirrors
    brm = T.breaks(mirror=True)
    refl = mp.mpf(0)
    for lo, hi in zip(brm[:-1], brm[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        n1, n2 = T.nterms(mid), T.nterms(-mid)
        refl += mp.fsum(half * wt * T.K(mid + half * s, n1) * T.K(-(mid + half * s), n2) for s, wt in nodes)
    normKe2 = (normK2 + refl) / 2
    th = mp.sqrt(th2)
    cos2 = ip * ip / (normK2 * th2)
    d = mp.sqrt(1 - cos2)
    d_even = mp.sqrt(1 - ip * ip / (normKe2 * th2))
    o = mp.sqrt(1 - normKe2 / normK2)
    mus = sorted([mp.mpf(t) for t in row["even"]["mu"]] + [mp.mpf(t) for t in row["odd"]["mu"]])
    mu1, mu2 = mus[0], mus[1]
    delta = mu2 - mu1
    D = d * mp.sqrt(mp.sqrt(T.x) * mp.log(T.x))
    out = {"x": xs, "a": mp.nstr(a, 20), "c": mp.nstr(T.c, 20), "kappa": mp.nstr(T.kappa, 20),
           "normK2": mp.nstr(normK2, 30), "ip": mp.nstr(ip, 30), "theta_gram_norm2": mp.nstr(th2, 20),
           "d": mp.nstr(d, 20), "d_even": mp.nstr(d_even, 20), "o": mp.nstr(o, 20), "D": mp.nstr(D, 20),
           "mu1": mp.nstr(mu1, 20), "mu2": mp.nstr(mu2, 20), "eta_min": mp.nstr(delta * d * d, 20),
           "eta_min_over_mu1": mp.nstr(delta * d * d / mu1, 20),
           "ground_even": bool(mp.mpf(row["even"]["mu"][0]) <= mp.mpf(row["odd"]["mu"][0])),
           "npsize": npsize, "nq": nq}
    if with_transforms:
        tnodes = gl_nodes(mp, NQ_THETA)
        tpts = [(a * s, a * wt, g(a * s)) for s, wt in tnodes]
        coef = ip / (mp.sqrt(normK2) * th)                # <K^, theta^>, both unit
        num, den = mp.mpf(0), mp.mpf(0)
        TK = {}
        for sg in SIGMAS:
            for tau in TAUS:
                s = mp.mpc(mp.mpf(sg), tau) - mp.mpf(1) / 2
                tk = mp.fsum(wt * k * mp.exp(s * w) for (w, wt, k) in pts)
                tt = mp.fsum(wt * gv * mp.exp(s * w) for (w, wt, gv) in tpts)
                TK[(sg, tau)] = tk
                num = max(num, abs(coef * tt / th - tk / mp.sqrt(normK2)))
                den = max(den, abs(tk / mp.sqrt(normK2)))
        out["E"] = mp.nstr(num / den, 20)
        ref = TK[("0.75", 0)]
        xi = xi_table(mp)
        rnum, rden = mp.mpf(0), mp.mpf(0)
        for key, tk in TK.items():
            target = xi[key] / xi[("0.75", 0)]
            rnum = max(rnum, abs(tk / ref - target))
            rden = max(rden, abs(target))
        out["R"] = mp.nstr(rnum / rden, 20)
    out["wall_s"] = round(time.time() - t0, 1)
    return out


_XI = {}
def xi_table(mp):
    if not _XI:
        for sg in SIGMAS:
            for tau in TAUS:
                s = mp.mpc(mp.mpf(sg), tau)
                _XI[(sg, tau)] = s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    return _XI


def _level_task(xs):
    return level(xs)


def stage_run(out, which):
    rows = load_rows()
    xs = sorted(rows, key=float) if which == "all" else which.split(",")
    t0 = time.time()
    with get_context("spawn").Pool(NPROC) as pool, open(out, "w") as f:
        for k, r in enumerate(pool.imap_unordered(_level_task, xs, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            if k % 20 == 0:
                print(f"run {k + 1}/{len(xs)} x={r['x']} d={r['d'][:10]} {time.time() - t0:.0f}s", flush=True)
    print(f"run done: {len(xs)} levels, {time.time() - t0:.0f}s", flush=True)


# ------------------------------------------------------------------ controls
def stage_controls(out):
    import mpmath as mp
    mp.mp.dps = DPS
    res = {}
    rows = load_rows()
    # C1: the prolate eigen-equation int psi(s) e^{i c s t} ds = chi psi(t)
    worst = mp.mpf(0); chis = {}
    for xs in ("2.0000", "3.0000", "4.0000"):
        T = Trial(mp, xs, NP)
        for name, beta in (("0", T.b0), ("4", T.b4)):
            ts = [mp.mpf(0), mp.mpf("0.3"), mp.mpf("0.7"), mp.mpf(1)]
            lhs, psi = [], []
            for t in ts:
                z = T.c * t
                tot = mp.mpf(0)
                for i, b in enumerate(beta):
                    k = 2 * i
                    jk = (mp.mpf(1) if k == 0 else mp.mpf(0)) if z == 0 else mp.sqrt(mp.pi / (2 * z)) * mp.besselj(k + mp.mpf(1) / 2, z)
                    tot += b * mp.sqrt(mp.mpf(k) + mp.mpf(1) / 2) * 2 * (-1) ** i * jk
                lhs.append(tot); psi.append(series_even(mp, beta, t))
            chi = mp.fsum(l * p for l, p in zip(lhs, psi)) / mp.fsum(p * p for p in psi)
            resid = max(abs(l - chi * p) for l, p in zip(lhs, psi)) / max(abs(chi * p) for p in psi)
            worst = max(worst, resid); chis[f"{xs}:{name}"] = mp.nstr(chi, 15)
    res["C1_resid"] = mp.nstr(worst, 5); res["C1_chi"] = chis
    res["C1_pass"] = bool(worst < mp.mpf(10) ** (-25) and all(mp.mpf(v) > 0 for v in chis.values()))
    # C2, C3: basis size and quadrature
    c2, c3 = mp.mpf(0), mp.mpf(0)
    for xs in ("2.0000", "3.0000", "4.0000"):
        base = level(xs, NP, NQ, with_transforms=False)
        big = level(xs, 160, NQ, with_transforms=False)
        fine = level(xs, NP, 140, with_transforms=False)
        c2 = max(c2, abs(mp.mpf(base["d"]) - mp.mpf(big["d"])))
        c3 = max(c3, abs(mp.mpf(base["normK2"]) / mp.mpf(fine["normK2"]) - 1),
                 abs(mp.mpf(base["ip"]) / mp.mpf(fine["ip"]) - 1))
    res["C2_d_abs"] = mp.nstr(c2, 5); res["C2_pass"] = bool(c2 < mp.mpf(10) ** (-20))
    res["C3_rel"] = mp.nstr(c3, 5); res["C3_pass"] = bool(c3 < mp.mpf(10) ** (-20))
    # C4: the stored vector: Gram norm as stored, and the transform zero nearest gamma_1
    c4 = {}; ok4 = True
    for xs in ("3.0000", "4.0000"):
        row = rows[xs]; a = mp.log(mp.mpf(xs)) / 2
        g, th2 = theta_fn(mp, row["even"]["vec"][0], a)
        z = min(row["even"]["zeros"][0], key=lambda t: abs(t - GAMMA1))
        nodes = gl_nodes(mp, NQ_THETA)
        def ghat(tau):
            return mp.fsum(a * wt * g(a * s) * mp.cos(tau * a * s) for s, wt in nodes)
        lo, hi = ghat(mp.mpf(z) - mp.mpf(10) ** (-6)), ghat(mp.mpf(z) + mp.mpf(10) ** (-6))
        c4[xs] = {"gram_norm2_as_stored": mp.nstr(th2, 15), "stored_zero": z, "sign_change": bool(lo * hi < 0)}
        ok4 = ok4 and bool(lo * hi < 0)
    res["C4"] = c4; res["C4_pass"] = ok4
    # C5: K by the definition and by the piecewise code
    c5 = mp.mpf(0)
    T = Trial(mp, "3.5000", NP)
    br = T.breaks()
    k = 0
    for lo, hi in zip(br[:-1], br[1:]):
        n = T.nterms((lo + hi) / 2)
        for j in range(1, 8):
            w = lo + (hi - lo) * mp.mpf(j) / 8
            c5 = max(c5, abs(T.K(w) - T.K(w, n))); k += 1
    res["C5_points"] = k; res["C5_abs"] = mp.nstr(c5, 5); res["C5_pass"] = bool(c5 < mp.mpf(10) ** (-30) and k >= 20)
    # C6: Fact 6.2 with the Hermite combination, window [-6, 6]
    def hH(t):
        return mp.pi / 2 * t * t * (2 * mp.pi * t * t - 3) * mp.exp(-mp.pi * t * t)
    def kH(w):
        ew = mp.exp(w); tot = mp.mpf(0); n = 1
        while True:
            t = n * ew
            tot += hH(t)
            if t > 12:
                break
            n += 1
        return mp.exp(w / 2) * tot
    nodes = gl_nodes(mp, 100)
    cuts = [mp.mpf(v) for v in (-6, -3, "-1.5", 0, "1.5", 3, 6)]
    kpts = []
    for lo, hi in zip(cuts[:-1], cuts[1:]):
        mid, half = (lo + hi) / 2, (hi - lo) / 2
        for s, wt in nodes:
            w = mid + half * s
            kpts.append((w, half * wt, kH(w)))
    xi = xi_table(mp)
    TKH = {}
    for sg in SIGMAS:
        for tau in TAUS:
            s = mp.mpc(mp.mpf(sg), tau) - mp.mpf(1) / 2
            TKH[(sg, tau)] = mp.fsum(wt * kv * mp.exp(s * w) for (w, wt, kv) in kpts)
    ref = TKH[("0.75", 0)]
    c6 = max(abs(TKH[key] / ref - xi[key] / xi[("0.75", 0)]) for key in TKH) / max(abs(xi[key] / xi[("0.75", 0)]) for key in TKH)
    res["C6_rel"] = mp.nstr(c6, 5); res["C6_pass"] = bool(c6 < mp.mpf(10) ** (-6))
    res["C6_Tk_over_xi_at_three_quarters"] = mp.nstr(ref / xi[("0.75", 0)], 15)
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res, indent=1))


# ------------------------------------------------------------------ analysis
def slope(xs, ys):
    lx = [math.log(x) for x in xs]; ly = [math.log(y) for y in ys]
    n = len(lx); mx = sum(lx) / n; my = sum(ly) / n
    return sum((u - mx) * (v - my) for u, v in zip(lx, ly)) / sum((u - mx) ** 2 for u in lx)


def stage_analyze(levels, controls, R):
    rows = sorted((json.loads(l) for l in open(levels)), key=lambda r: float(r["x"]))
    ctl = json.load(open(controls))
    sel = [r for r in rows if 2.0 - 1e-9 <= float(r["x"]) <= 4.0 + 1e-9]
    xs = [float(r["x"]) for r in sel]
    sd = slope(xs, [float(r["d"]) for r in sel])
    sD = slope(xs, [float(r["D"]) for r in sel])
    sR = slope(xs, [float(r["R"]) for r in sel])
    by = {r["x"]: r for r in rows}
    dmax = max(float(r["d"]) for r in sel)
    Hd = dmax <= 0.3 and sd < 0
    HD = sD < 0
    Rd = dmax > 0.5 or sd >= 0
    R2, R4 = float(by["2.0000"]["R"]), float(by["4.0000"]["R"])
    HF = sR < 0 and R4 <= R2 / 2
    RF = R4 >= R2
    ctlT = all(ctl[k] for k in ("C1_pass", "C2_pass", "C3_pass", "C4_pass", "C5_pass"))
    ctlF = all(ctl[k] for k in ("C1_pass", "C2_pass", "C3_pass", "C5_pass", "C6_pass"))
    vT = "inconclusive" if not ctlT else ("positive" if (Hd and HD) else ("negative" if Rd else "inconclusive"))
    vF = "inconclusive" if not ctlF else ("positive" if HF else ("negative" if RF else "inconclusive"))
    rank = {"positive": 0, "inconclusive": 1, "negative": 2}
    overall = max((vT, vF), key=lambda v: rank[v])
    summary = {"verdict": overall, "part_T": vT, "part_F": vF, "slope_log_d": sd, "slope_log_D": sD, "slope_log_R": sR,
               "d_max_on_2_4": dmax, "Hd": Hd, "HD": HD, "Rd": Rd, "HF": HF, "RF": RF, "R2": R2, "R4": R4,
               "controls_T": ctlT, "controls_F": ctlF, "levels": len(rows), "levels_2_4": len(sel),
               "all_ground_even": all(r["ground_even"] for r in rows)}
    json.dump(summary, open(os.path.join(R, "data", "summary.json"), "w"), indent=1)
    with open(os.path.join(R, "RESULTS.md"), "w") as f:
        f.write(f"# letter_trial_distance — results (2026-11-16)\n\nVERDICT: {overall} (part T {vT}; part F {vF})\n\n")
        f.write("Controls: " + ", ".join(f"{k} {ctl[k]}" for k in
                ("C1_resid", "C2_d_abs", "C3_rel", "C5_abs", "C6_rel")) +
                f", C4 {json.dumps(ctl['C4'])} ({'PASS' if ctlT and ctlF else 'see flags'}: " +
                ", ".join(f"{k} {ctl[k]}" for k in ("C1_pass", "C2_pass", "C3_pass", "C4_pass", "C5_pass", "C6_pass")) + ")\n\n")
        f.write("## Part T (the trial function against the ground state)\n\n")
        f.write(f"Hd {Hd} (max d on [2, 4] = {dmax:.6g}; slope of log d = {sd:.4f}); HD {HD} (slope of log D = {sD:.4f}); "
                f"Rd {Rd}. Ground state even at every level: {summary['all_ground_even']}.\n\n")
        f.write("## Part F (Fact 6.4 on the 93 points)\n\n")
        f.write(f"HF {HF} (slope of log R = {sR:.4f}; R(2) = {R2:.6g}, R(4) = {R4:.6g}); RF {RF}.\n\n")
        f.write("## Levels (every fifth level; all 201 in data/levels.jsonl)\n\n")
        f.write("| x | d | d_even | o | D | mu1 | mu2 | eta_min | eta_min/mu1 | E | R |\n|---|---|---|---|---|---|---|---|---|---|---|\n")
        for i, r in enumerate(rows):
            if i % 5 == 0 or r["x"] in ("2.0000", "2.5000", "3.0000", "3.5000", "4.0000"):
                g = lambda k: f"{float(r[k]):.4e}"
                f.write(f"| {r['x']} | {g('d')} | {g('d_even')} | {g('o')} | {g('D')} | {g('mu1')} | {g('mu2')} | "
                        f"{g('eta_min')} | {g('eta_min_over_mu1')} | {g('E')} | {g('R')} |\n")
    print(json.dumps(summary, indent=1))


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "run":
        stage_run(sys.argv[2], sys.argv[3])
    elif st == "controls":
        stage_controls(sys.argv[2])
    elif st == "analyze":
        stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4])
