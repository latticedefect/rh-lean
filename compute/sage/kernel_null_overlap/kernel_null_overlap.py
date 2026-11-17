"""kernel_null_overlap (registered: compute/receipts/2026-11-17_kernel_null_overlap/proposal.md, commit 780a402af,
amended in f40a6c68a before this generator was written and again with this generator's commit, after its smoke
test; this generator committed before its run).

The inputs of the overlap doors of intake/raw/plans_2026-11-17/real_axis_door/LocalisedLimit.lean:
  null       HN: weilBInf Phi h at 45 digits for six windows h = (1 - (w/a)^2)^p (each computed twice, C5).
  defect     HD: eps_J(X) of the kernel of xi cut on the outer quarter of the window, J = 40, 64, 80; C3, C4.
  kernels    the kernels of Q(i) and of the five functions of edge_state_control, by inverting the cosine transform
             of the completed function on the critical line (C1 for them).
  overlap    HO1, HO2: the overlap of the stored states with the cut kernel (float64).
  famdefect  reported: eps_80(X) of the family's cut kernels at X = 20, 40, 70.
  controls   C1 (Phi), C2 (the stored form against the Lean definitions), C5 (overlaps), C6 (the LMFDB zeros).
  analyze    the registered quantities, the verdict, RESULTS.md.

Uses unchanged (read end to end): widen_budget's gl_nodes, legendre_vals, mangoldt; door_ground_states' load, level_par,
form_M; dh_control/common's Lam_B_direct, CH4, CH5, CH20; edge_state_control's build, lam_list, FUNCS, CACHE, series,
ghat_fn.

Usage (repository root, `sage -python`):  kernel_null_overlap.py <stage>      (stages in the order above)
Outputs: .lake/kno/<stage>.json (not in git); analyze copies them to the receipt's data/ and writes RESULTS.md.
KNO_SMOKE=1 switches sizes only (few windows and levels, J = 12, low precision; outputs in .lake/kno/smoke/).
"""
import sys, os, json, time, math
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
for _d in ("edge_state_control", "dh_control", "breathing_ladder", "dedekind_gaussian", "widen_budget",
           "door_ground_states"):
    sys.path.insert(0, os.path.join(HERE, "..", _d))
import widen_budget as wb
import door_ground_states as dgs
import common as dhc
import edge_state_control as esc

SMOKE = os.environ.get("KNO_SMOKE") == "1"
R = "compute/receipts/2026-11-17_kernel_null_overlap"
WORK = ".lake/kno/smoke" if SMOKE else ".lake/kno"
OUT = WORK if SMOKE else R                      # where analyze writes data/ and RESULTS.md
NPROC = 12
WINDOWS = [(3, 6)] if SMOKE else [(2, 3), (3, 6), (5, 10), (10, 4), (40, 8), (100, 6)]
NULL_PREC = (20, 40, 1.0, 12) if SMOKE else (45, 100, 0.5, 30)          # dps, tau max, panel width, nodes per panel
HD_LEVELS = ["2", "3", "4"] if SMOKE else ["2", "3", "4", "6", "8", "12", "16", "24"]
JBIG, JS = (12, (8, 10, 12)) if SMOKE else (80, (40, 64, 80))
CACHE_BIG = esc.CACHE[JBIG][0]
KEYS = ["Qi", "zK", "L2", "B0.5", "B3", "B2"]
FAM = ["zK", "L2", "B0.5", "B3", "B2"]
KERN_PREC = (15, 30, 1.0, 10) if SMOKE else (30, 60, 0.5, 16)
EDGE_LEVELS = ".lake/edge/smoke/levels.jsonl" if SMOKE else ".lake/edge/levels.jsonl"
EDGE_J = 12 if SMOKE else 80
FAM_LEVELS = ["6"] if SMOKE else ["20", "40", "70"]
C2_LEVELS = ["3"] if SMOKE else ["3", "10"]
C2_J = 12 if SMOKE else 64
C6_LEVELS = ["6"] if SMOKE else ["20", "40"]
C6_SPLIT = ["6"] if SMOKE else ["20", "40", "60"]
C5_FAM = [("B0.5", "3"), ("B0.5", "5")] if SMOKE else [("B0.5", "12"), ("B0.5", "30"), ("B0.5", "46"), ("B0.5", "70")]
BASE_FROM, QI_FROM = (4.0, 5.0) if SMOKE else (10.0, 5.0)
HL_RANGE = (4.0, 8.0) if SMOKE else (40.0, 60.0)
LADDER = "compute/receipts/2026-11-12_door_ground_states/data/ladder.jsonl"
LMFDB = os.path.join(R, "data", "lmfdb_zeros.json")
CHI = {"zeta": None, "chi4": [0, 1, 0, -1], "chi5": [0, 1, -1, -1, 1], "chi20": dhc.CH20}
ZSETS = {"zK": ("zeta", "chi20"), "L2": ("chi4", "chi5")}


# ------------------------------------------------------------------ common (mpmath)
def gl_panels(mp, a, b, npan, n):
    base = wb.gl_nodes(mp, n)
    a = mp.mpf(a); h = (mp.mpf(b) - a) / npan
    return [(a + k * h + (s + 1) * h / 2, w * h / 2) for k in range(npan) for s, w in base]


def Phi(mp, u):
    """The kernel of xi: xi(1/2 + z) = int Phi(u) e^(z u) du."""
    u = abs(u); e2 = mp.exp(2 * u); s = mp.mpf(0); tol = mp.mpf(10) ** (-(mp.mp.dps + 15))
    for n in range(1, 400):
        t = 2 * (2 * mp.pi ** 2 * n ** 4 * mp.exp(9 * u / 2) - 3 * mp.pi * n ** 2 * mp.exp(5 * u / 2)) * mp.exp(-mp.pi * n * n * e2)
        s += t
        if abs(t) < tol: break
    return s


def eta(mp, t):
    if t <= 0: return mp.mpf(0)
    if t >= 1: return mp.mpf(1)
    A = mp.exp(-1 / t); B = mp.exp(-1 / (1 - t))
    return A / (A + B)


def xi(mp, s):
    return s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def bump_hat(mp, a, p):
    """The cosine transform of (1 - (w/a)^2)^p on [-a, a]: a sqrt(pi) Gamma(p+1) (2/y)^(p+1/2) J_{p+1/2}(y), y = a tau."""
    c0 = a * mp.sqrt(mp.pi) * mp.gamma(p + 1); nu = p + mp.mpf(1) / 2
    def f(t):
        if t == 0: return c0 / mp.gamma(nu + 1)
        y = a * t
        return c0 * (2 / y) ** nu * mp.besselj(nu, y)
    return f


def bump_coef(mp, p, J):
    """Legendre coefficients (index 2i) of (1 - u^2)^p on [-1, 1], exact for 2i <= 2p."""
    nodes = wb.gl_nodes(mp, 60)
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = wb.legendre_vals(mp, u, 2 * J)
        g = (1 - u * u) ** p
        for i in range(min(J, p + 1)): c[i] += w * g * P[2 * i] * (4 * i + 1) / 2
    return c


# ------------------------------------------------------------------ null (HN)
def _null(task):
    import mpmath as mp
    xlev, p, order = task
    dps, tmax, pw, ngl = NULL_PREC
    mp.mp.dps = dps
    t0 = time.time()
    a = mp.log(mp.mpf(xlev)) / 2; half = mp.mpf(1) / 2
    hh = bump_hat(mp, a, p)
    arch = mp.mpf(0)
    for t, w in gl_panels(mp, 0, tmax, int(round(tmax / pw)), ngl):
        Xi = mp.re(xi(mp, half + 1j * t))
        k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
        arch += w * Xi * hh(t) * k
    arch /= mp.pi
    M0Phi = 2 * mp.fsum(w * Phi(mp, u) * mp.cosh(u / 2) for u, w in gl_panels(mp, 0, mp.mpf("2.2"), 22, ngl))
    wn = gl_panels(mp, -a, a, 8, ngl)
    h = lambda x: (1 - (x / a) ** 2) ** p
    M0h = mp.fsum(w * h(x) * mp.exp(-x / 2) for x, w in wn)
    pole = 2 * M0Phi * M0h
    comb = mp.mpf(0); tol = mp.mpf(10) ** (-(dps + 10)); nmax = 0
    for n in range(2, 20000):
        ln = mp.log(n)
        if ln > a and Phi(mp, ln - a) < tol: break
        q = wb.mangoldt(n)
        if not q: continue
        C = mp.fsum(w * h(x) * Phi(mp, x + ln) for x, w in wn)
        comb += mp.log(q) / mp.sqrt(n) * 2 * C; nmax = n
    tot = pole + arch - comb
    scale = abs(pole) + abs(arch) + abs(comb)
    return {"level": xlev, "p": p, "order": order, "pole": mp.nstr(pole, 40), "arch": mp.nstr(arch, 40),
            "comb": mp.nstr(comb, 40), "total": mp.nstr(tot, 10), "ratio": mp.nstr(abs(tot) / scale, 6),
            "M0Phi_minus_half": mp.nstr(M0Phi - half, 6), "n_last": nmax, "wall_s": round(time.time() - t0, 1)}


def stage_null():
    tasks = [(x, p, 0) for x, p in WINDOWS] + [(x, p, 1) for x, p in reversed(WINDOWS)]
    out = []
    with get_context("spawn").Pool(min(NPROC, len(tasks))) as pool:
        for r in pool.imap_unordered(_null, tasks, chunksize=1):
            out.append(r)
            print(f"null level {r['level']} p {r['p']} (order {r['order']}): total {r['total']} ratio {r['ratio']} ({r['wall_s']}s)", flush=True)
    json.dump(out, open(os.path.join(WORK, "null.json"), "w"), indent=1)


# ------------------------------------------------------------------ defect (HD, C3, C4)
def cut_coef(mp, kern, a, J):
    """First J even Legendre coefficients of h(w) = kern(w) eta((a - |w|)/(a/4)) on [-a, a], and int h^2."""
    pan = gl_panels(mp, 0, mp.mpf(3) / 4, 6, 40) + gl_panels(mp, mp.mpf(3) / 4, 1, 24, 40)
    c = [mp.mpf(0)] * J; n2 = mp.mpf(0)
    for u, w in pan:
        hv = kern(a * u) * eta(mp, 4 * (1 - u))
        n2 += w * hv * hv
        if hv == 0: continue
        P = wb.legendre_vals(mp, u, 2 * J)
        for i in range(J): c[i] += w * hv * P[2 * i] * (4 * i + 1)
    return c, 2 * a * n2


def eps_of(mp, F, G, c, J):
    r = [mp.fsum(F[i, j] * c[j] for j in range(J)) for i in range(J)]
    num = mp.fsum(r[i] * r[i] / G[i, i] for i in range(J)); den = mp.fsum(c[i] * c[i] * G[i, i] for i in range(J))
    return mp.sqrt(num / den)


def _defect(xs):
    import mpmath as mp
    mp.mp.dps = 70
    t0 = time.time()
    nodes = wb.gl_nodes(mp, 360)
    data = dgs.load(CACHE_BIG, mp, JBIG)
    L = dgs.level_par(mp, data, nodes, xs, JBIG, 0)
    M, _ = dgs.form_M(mp, data, nodes, xs, JBIG, L, 1)
    cv = L["c"]; F = M + 2 * (cv * cv.T); G = L["G"]; a = L["a"]
    c, n2 = cut_coef(mp, lambda u: Phi(mp, u), a, JBIG)
    captured = mp.fsum(c[i] * c[i] * G[i, i] for i in range(JBIG))
    resid = mp.sqrt(max(n2 - captured, mp.mpf(0)) / n2)
    eps = {str(J): mp.nstr(eps_of(mp, F, G, c, J), 12) for J in JS}
    return {"x": xs, "a": float(a), "eps": eps, "c3_resid": mp.nstr(resid, 6), "norm2": mp.nstr(n2, 12),
            "cut_start_ratio": mp.nstr(Phi(mp, 3 * a / 4) / Phi(mp, 0), 6), "wall_s": round(time.time() - t0, 1)}


def stage_defect():
    out = []
    with get_context("spawn").Pool(min(NPROC, len(HD_LEVELS))) as pool:
        for r in pool.imap_unordered(_defect, HD_LEVELS, chunksize=1):
            out.append(r)
            print(f"defect X={r['x']}: eps {r['eps']} c3 {r['c3_resid']} ({r['wall_s']}s)", flush=True)
    json.dump(out, open(os.path.join(WORK, "defect.json"), "w"), indent=1)


# ------------------------------------------------------------------ kernels
def Xi_fn(mp, key):
    half = mp.mpf(1) / 2
    if key == "Qi":
        def f(t):
            s = half + 1j * t
            return mp.re(xi(mp, s) * (4 / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, [0, 1, 0, -1]))
        return f
    c, pole = esc.FUNCS[key]
    cc = mp.mpf(1) / 2 if c == "1/2" else mp.mpf(c)
    def f(t):
        s = half + 1j * t
        L = dhc.Lam_B_direct(s, cc)
        return mp.re(s * (s - 1) * L if pole else L)
    return f


def _kernel(key):
    import mpmath as mp
    dps, tmax, pw, ngl = KERN_PREC
    mp.mp.dps = dps
    t0 = time.time()
    f = Xi_fn(mp, key)
    tau = gl_panels(mp, 0, tmax, int(round(tmax / pw)), ngl)
    vals = [f(t) for t, _ in tau]
    un = gl_panels(mp, 0, 5, 40, ngl)
    K = [mp.fsum(w * v * mp.cos(t * u) for (t, w), v in zip(tau, vals)) / mp.pi for u, _ in un]
    c1 = {}
    for tt in (0, 3, 10):
        fwd = 2 * mp.fsum(wu * Ku * mp.cos(tt * u) for (u, wu), Ku in zip(un, K))
        ref = f(mp.mpf(tt))
        c1[str(tt)] = mp.nstr(abs(fwd - ref) / abs(ref), 6)
    return {"key": key, "tau": [mp.nstr(t, 20) for t, _ in tau], "w": [mp.nstr(w, 20) for _, w in tau],
            "Xi": [mp.nstr(v, 20) for v in vals], "c1": c1, "wall_s": round(time.time() - t0, 1)}


def stage_kernels():
    out = {}
    with get_context("spawn").Pool(min(NPROC, len(KEYS))) as pool:
        for r in pool.imap_unordered(_kernel, KEYS, chunksize=1):
            out[r["key"]] = r
            print(f"kernel {r['key']}: C1 {r['c1']} ({r['wall_s']}s)", flush=True)
    json.dump(out, open(os.path.join(WORK, "kernels.json"), "w"))


# ------------------------------------------------------------------ overlap (float64)
def np_tools():
    import numpy as np
    from numpy.polynomial import legendre as Lg

    def eta_np(t):
        t = np.asarray(t, dtype=float); out = np.zeros_like(t)
        out[t >= 1] = 1.0
        m = (t > 0) & (t < 1)
        A = np.exp(-1.0 / t[m]); B = np.exp(-1.0 / (1.0 - t[m]))
        out[m] = A / (A + B)
        return out

    def Phi_np(u):
        u = np.abs(np.asarray(u, dtype=float)); s = np.zeros_like(u)
        for n in range(1, 14):
            s += 2 * (2 * np.pi ** 2 * n ** 4 * np.exp(4.5 * u) - 3 * np.pi * n ** 2 * np.exp(2.5 * u)) * np.exp(-np.pi * n ** 2 * np.exp(2 * u))
        return s

    def gl(a, b, n):
        x, w = Lg.leggauss(n)
        return 0.5 * (b - a) * x + 0.5 * (b + a), 0.5 * (b - a) * w

    def kernel_from(kd):
        tau = np.array([float(t) for t in kd["tau"]]); w = np.array([float(t) for t in kd["w"]])
        X = np.array([float(t) for t in kd["Xi"]])
        return lambda u: (np.cos(np.outer(np.atleast_1d(np.asarray(u, dtype=float)), tau)) @ (w * X)) / np.pi

    def overlap(a, v, parity, kern):
        """cos, int theta h / sqrt(int h^2), int h^2 for the even state with coefficients v and the cut kernel."""
        if parity == 1: return 0.0, 0.0, None
        U, W = gl(0.0, a, 800)
        th = Lg.legval(U / a, esc.series(v, 0))
        h = kern(U) * eta_np((a - U) / (a / 4))
        I = 2 * np.sum(W * th * h); n2 = 2 * np.sum(W * th * th); h2 = 2 * np.sum(W * h * h)
        return float(abs(I) / np.sqrt(n2 * h2)), float(I / np.sqrt(h2)), float(h2)
    return np, Phi_np, kernel_from, overlap, gl


def fam_rows():
    rows = {}
    for line in open(EDGE_LEVELS):
        r = json.loads(line)
        if r["J"] == EDGE_J: rows[(r["key"], float(r["x"]))] = r
    return rows


def stage_overlap():
    np, Phi_np, kernel_from, overlap, gl = np_tools()
    kd = json.load(open(os.path.join(WORK, "kernels.json")))
    kern = {k: kernel_from(kd[k]) for k in kd}
    out = {"rung1": [], "rung2": [], "family": []}
    for line in open(LADDER):
        r = json.loads(line)
        k = Phi_np if r["rung"] == 1 else kern["Qi"]
        c, _, h2 = overlap(r["a"], r["even"]["vec"][0], 0, k)
        out["rung1" if r["rung"] == 1 else "rung2"].append({"x": float(r["x"]), "cos": c})
    for key in ("rung1", "rung2"): out[key].sort(key=lambda t: t["x"])
    U, W = gl(0.0, 5.0, 2000)
    full = {k: float(2 * np.sum(W * kern[k](U) ** 2)) for k in kern}
    rows = fam_rows()
    for (key, x), r in sorted(rows.items()):
        if key not in kern: continue
        me, mo = float(r["even"]["mu"][0]), float(r["odd"]["mu"][0])
        par = 0 if me <= mo else 1
        ev = [overlap(r["a"], v, 0, kern[key]) for v in r["even"]["vec"]]
        cb, ib, _ = (ev[0][0], ev[0][1], None) if par == 0 else (0.0, 0.0, None)
        out["family"].append({"key": key, "x": x, "bottom": min(me, mo), "parity": "even" if par == 0 else "odd",
                              "cos_bottom": cb, "pair_bottom": ib, "cos_even": [t[0] for t in ev],
                              "even_mu": [float(t) for t in r["even"]["mu"]],
                              "even_outer": [p["outer"] for p in r["even"]["prof"]], "kept": ev[0][2] / full[key]})
    # C5 (overlaps): recompute four in reverse order
    c5 = 0.0
    byk = {(t["key"], t["x"]): t for t in out["family"]}
    for key, xs in reversed(C5_FAM):
        r = rows[(key, float(xs))]
        again = overlap(r["a"], r["even"]["vec"][0], 0, kern[key])[0]
        c5 = max(c5, abs(again - byk[(key, float(xs))]["cos_even"][0]))
    out["c5_overlap"] = c5
    json.dump(out, open(os.path.join(WORK, "overlap.json"), "w"))
    print(f"overlap: rung 1 min {min(t['cos'] for t in out['rung1']):.4f}, rung 2 min {min(t['cos'] for t in out['rung2']):.4f}, "
          f"family rows {len(out['family'])}, C5 {c5:.1e}", flush=True)


# ------------------------------------------------------------------ famdefect (reported)
def _famdefect(task):
    import mpmath as mp
    key, xs, kd = task
    mp.mp.dps = 30
    t0 = time.time()
    tau = [mp.mpf(t) for t in kd["tau"]]; w = [mp.mpf(t) for t in kd["w"]]; X = [mp.mpf(t) for t in kd["Xi"]]
    wX = [a_ * b_ for a_, b_ in zip(w, X)]
    kern = lambda u: mp.fsum(c_ * mp.cos(t * u) for c_, t in zip(wX, tau)) / mp.pi
    nodes = wb.gl_nodes(mp, 360)
    lam, shift, pole = esc.lam_list(mp, key)
    data = dgs.load(esc.CACHE[EDGE_J][0], mp, EDGE_J)
    a, G, F, used = esc.build(mp, data, nodes, xs, 0, lam, shift, pole, EDGE_J)
    pan = gl_panels(mp, 0, mp.mpf(3) / 4, 4, 24) + gl_panels(mp, mp.mpf(3) / 4, 1, 12, 24)
    c = [mp.mpf(0)] * EDGE_J
    for u, ww in pan:
        hv = kern(a * u) * eta(mp, 4 * (1 - u))
        P = wb.legendre_vals(mp, u, 2 * EDGE_J)
        for i in range(EDGE_J): c[i] += ww * hv * P[2 * i] * (4 * i + 1)
    return {"key": key, "x": xs, "eps": float(eps_of(mp, F, G, c, EDGE_J)), "wall_s": round(time.time() - t0, 1)}


def stage_famdefect():
    kd = json.load(open(os.path.join(WORK, "kernels.json")))
    tasks = [(k, x, kd[k]) for k in FAM for x in FAM_LEVELS]
    out = []
    with get_context("spawn").Pool(min(NPROC, len(tasks))) as pool:
        for r in pool.imap_unordered(_famdefect, tasks, chunksize=1):
            out.append(r)
            print(f"famdefect {r['key']} X={r['x']}: eps {r['eps']:.3e} ({r['wall_s']}s)", flush=True)
    json.dump(out, open(os.path.join(WORK, "famdefect.json"), "w"), indent=1)


# ------------------------------------------------------------------ controls
def _c2(xs):
    """The Lean weilForm of g = (1 - (w/a)^2)^6 by quadrature against c^T F c from door_ground_states' matrices."""
    import mpmath as mp
    mp.mp.dps = 20 if SMOKE else 50
    x = mp.mpf(xs); a = mp.log(x) / 2; p = 6
    gh = bump_hat(mp, a, p)
    T = (20 if SMOKE else 100) / a
    arch = mp.mpf(0)
    for t, w in gl_panels(mp, 0, T, int(mp.ceil(T / (1.0 if SMOKE else 0.5))), 12 if SMOKE else 20):
        arch += w * gh(t) ** 2 * (mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi))
    arch /= mp.pi
    wn = gl_panels(mp, -a, a, 4, 30)
    g = lambda u: (1 - (u / a) ** 2) ** p if abs(u) < a else mp.mpf(0)
    M0 = mp.fsum(w * g(u) * mp.exp(-u / 2) for u, w in wn)
    comb = mp.mpf(0)
    for n in range(1, int(mp.floor(x)) + 1):
        q = wb.mangoldt(n)
        if not q: continue
        ln = mp.log(n)
        lo, hi = -a, a - ln
        if hi <= lo: continue
        A = mp.fsum(w * g(u) * g(u + ln) for u, w in gl_panels(mp, lo, hi, 4, 30))
        comb += mp.log(q) / mp.sqrt(n) * A
    lean = 2 * M0 ** 2 + arch - 2 * comb
    nodes = wb.gl_nodes(mp, 360)
    data = dgs.load(esc.CACHE[C2_J][0], mp, C2_J)
    L = dgs.level_par(mp, data, nodes, xs, C2_J, 0)
    M, _ = dgs.form_M(mp, data, nodes, xs, C2_J, L, 1)
    cv = L["c"]; F = M + 2 * (cv * cv.T)
    c = mp.matrix(bump_coef(mp, p, C2_J))
    stored = (c.T * F * c)[0]
    return {"x": xs, "lean": mp.nstr(lean, 25), "stored": mp.nstr(stored, 25), "rel": mp.nstr(abs(lean - stored) / abs(lean), 6)}


def _c6b(task):
    import mpmath as mp
    key, xs, zeros = task
    mp.mp.dps = 30
    nodes = wb.gl_nodes(mp, 360)
    lam, shift, pole = esc.lam_list(mp, key)
    data = dgs.load(esc.CACHE[EDGE_J][0], mp, EDGE_J)
    a, G, F, used = esc.build(mp, data, nodes, xs, 0, lam, shift, pole, EDGE_J)
    c = mp.matrix(bump_coef(mp, 6, EDGE_J))
    form = (c.T * F * c)[0]
    gh = bump_hat(mp, a, 6)                       # the cosine transform, in w, of g(w) = (1 - (w/a)^2)^6
    zs = mp.fsum(2 * gh(mp.mpf(z)) ** 2 for z in zeros)
    return {"key": key, "x": xs, "form": mp.nstr(form, 20), "zeros": mp.nstr(zs, 20), "rel": mp.nstr(abs(form - zs) / abs(form), 6)}


def stage_controls():
    import mpmath as mp
    ctl = {}
    # C1 (Phi)
    mp.mp.dps = NULL_PREC[0]
    un = gl_panels(mp, 0, mp.mpf("2.2"), 22, NULL_PREC[3])
    pv = [(u, w, Phi(mp, u)) for u, w in un]
    c1 = {"M0_minus_half": mp.nstr(2 * mp.fsum(w * v * mp.cosh(u / 2) for u, w, v in pv) - mp.mpf(1) / 2, 6)}
    worst = abs(mp.mpf(c1["M0_minus_half"]))
    for t in ("0", "5", "14.1347", "30"):
        d = 2 * mp.fsum(w * v * mp.cos(mp.mpf(t) * u) for u, w, v in pv) - mp.re(xi(mp, mp.mpf(1) / 2 + 1j * mp.mpf(t)))
        c1[t] = mp.nstr(d, 6); worst = max(worst, abs(d))
    kd = json.load(open(os.path.join(WORK, "kernels.json")))
    kworst = max(float(v) for k in kd for v in kd[k]["c1"].values())
    ctl["C1"] = c1; ctl["C1_kernels"] = {k: kd[k]["c1"] for k in kd}; ctl["C1_max_Phi"] = mp.nstr(worst, 6)
    ctl["C1_max_kernels"] = kworst
    ctl["C1_pass"] = bool(worst <= mp.mpf(10) ** (-25 if not SMOKE else -10)) and kworst <= (1e-10 if not SMOKE else 1e-4)
    print("C1", ctl["C1_max_Phi"], kworst, flush=True)
    # C6a
    lm = json.load(open(LMFDB))["functions"]
    zeros = {k: lm[k]["zeros"].split(",") for k in lm}
    mp.mp.dps = 40
    w6 = 0.0
    for k, zl in zeros.items():
        for z in zl:
            g = mp.mpf(z)
            L = (lambda t: mp.zeta(mp.mpf(1) / 2 + 1j * t)) if k == "zeta" else (lambda t, ch=CHI[k]: mp.dirichlet(mp.mpf(1) / 2 + 1j * t, ch))
            w6 = max(w6, float(abs(L(g)) / abs(L(g + mp.mpf("0.3")))))
    zz = max(abs(mp.im(mp.zetazero(n)) - mp.mpf(z)) for n, z in enumerate(zeros["zeta"], start=1))
    ctl["C6a_max_ratio"] = w6; ctl["C6a_zetazero_max"] = mp.nstr(zz, 6); ctl["C6a_n"] = sum(len(v) for v in zeros.values())
    c6a = w6 <= 1e-8 and bool(zz <= mp.mpf(10) ** -25)
    print("C6a", w6, ctl["C6a_zetazero_max"], flush=True)
    # C2, C6b in parallel
    tasks6 = [(k, x, zeros[ZSETS[k][0]] + zeros[ZSETS[k][1]]) for k in ZSETS for x in C6_LEVELS]
    with get_context("spawn").Pool(min(NPROC, len(C2_LEVELS) + len(tasks6))) as pool:
        r2 = pool.map_async(_c2, C2_LEVELS, chunksize=1)
        r6 = pool.map_async(_c6b, tasks6, chunksize=1)
        c2 = r2.get(); c6b = r6.get()
    ctl["C2"] = c2; ctl["C2_max"] = max(float(t["rel"]) for t in c2); ctl["C2_pass"] = ctl["C2_max"] <= (1e-12 if not SMOKE else 1e-3)
    ctl["C6b"] = c6b; ctl["C6b_max"] = max(float(t["rel"]) for t in c6b)
    ctl["C6_pass"] = c6a and ctl["C6b_max"] <= (1e-9 if not SMOKE else 1e-2)
    print("C2", ctl["C2_max"], "C6b", ctl["C6b_max"], flush=True)
    # C6 reported: the baselines' bottoms split over the LMFDB zeros (float64)
    rows = fam_rows(); rep = []
    for k in ZSETS:
        zl = [float(z) for z in zeros[ZSETS[k][0]] + zeros[ZSETS[k][1]]]
        for xs in C6_SPLIT:
            r = rows[(k, float(xs))]
            me, mo = float(r["even"]["mu"][0]), float(r["odd"]["mu"][0])
            sec, par = ("even", 0) if me <= mo else ("odd", 1)
            gh = esc.ghat_fn(r["a"], r[sec]["vec"][0], par)
            sg = 1.0 if par == 0 else -1.0
            line = float(sum(2 * (sg * gh(1j * t) ** 2).real for t in zl))
            rep.append({"key": k, "x": xs, "bottom": min(me, mo), "line": line, "remainder": min(me, mo) - line})
    ctl["C6_split"] = rep
    json.dump(ctl, open(os.path.join(WORK, "controls.json"), "w"), indent=1)
    print("controls:", {k: ctl[k] for k in ("C1_pass", "C2_pass", "C6_pass")}, flush=True)


# ------------------------------------------------------------------ analysis
def g(v, p=4):
    return f"{v:.{p}g}"


def stage_analyze():
    import mpmath as mp
    mp.mp.dps = 50
    ld = lambda n: json.load(open(os.path.join(WORK, n + ".json")))
    null, defect, ov, fd, ctl = ld("null"), ld("defect"), ld("overlap"), ld("famdefect"), ld("controls")
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    # HN, C5 (null)
    n0 = sorted((t for t in null if t["order"] == 0), key=lambda t: t["level"])
    n1 = {(t["level"], t["p"]): t for t in null if t["order"] == 1}
    c5n = max(abs(mp.mpf(t["pole"]) - mp.mpf(n1[(t["level"], t["p"])]["pole"])) + abs(mp.mpf(t["arch"]) - mp.mpf(n1[(t["level"], t["p"])]["arch"]))
              + abs(mp.mpf(t["comb"]) - mp.mpf(n1[(t["level"], t["p"])]["comb"])) for t in n0)
    HN = all(float(t["ratio"]) <= 1e-25 for t in n0); RN = any(float(t["ratio"]) > 1e-10 for t in n0)
    # HD, C3, C4
    dd = sorted(defect, key=lambda t: float(t["x"])); JB = str(JS[-1]); JM = str(JS[1]); JL = str(JS[0])
    for t in dd:
        e = {k: float(v) for k, v in t["eps"].items()}
        t["c3_pass"] = float(t["c3_resid"]) <= 1e-2 * e[JB]
        t["c4_pass"] = abs(e[JM] - e[JB]) <= 0.1 * e[JB] and abs(e[JL] - e[JB]) <= 0.5 * e[JB]      # second amendment
    eb = {float(t["x"]): float(t["eps"][JB]) for t in dd}
    kept = [t for t in dd if t["c3_pass"]]
    left_out = [t["x"] for t in dd if not t["c3_pass"]]
    seq = [float(t["eps"][JB]) for t in kept if float(t["x"]) >= 4]
    dec = all(seq[i + 1] < seq[i] for i in range(len(seq) - 1))
    hi1, hi2 = (3.0, 4.0) if SMOKE else (16.0, 24.0)
    hd_resolved = all(any(float(t["x"]) == X for t in kept) for X in (hi1, hi2))
    HD = hd_resolved and dec and eb[hi1] <= 1e-4 and eb[hi2] <= 1e-7
    RD = eb[hi2] >= eb.get(4.0, eb[min(eb)])
    C4 = all(t["c4_pass"] for t in dd)
    # HO1
    r1 = ov["rung1"]; r2 = [t for t in ov["rung2"] if t["x"] >= QI_FROM]
    m1 = min(r1, key=lambda t: t["cos"]); m2 = min(r2, key=lambda t: t["cos"])
    HO1 = m1["cos"] >= 0.98 and m2["cos"] >= 0.95
    RO = m1["cos"] < 0.5 or m2["cos"] < 0.5
    # HO2
    fam = {}
    for t in ov["family"]: fam.setdefault(t["key"], []).append(t)
    for k in fam: fam[k].sort(key=lambda t: t["x"])
    ho2 = {}; HO2 = True
    for k in ("zK", "L2"):
        late = [t for t in fam[k] if t["x"] >= BASE_FROM]
        mn = min(late, key=lambda t: t["cos_bottom"])
        ho2[k] = {"levels": len(late), "min_cos": mn["cos_bottom"], "at": mn["x"], "holds": mn["cos_bottom"] >= 0.95}
        HO2 = HO2 and ho2[k]["holds"]
        if mn["cos_bottom"] < 0.5: RO = True
    xc = {}
    for k in ("B0.5", "B3", "B2"):
        neg = [t["x"] for t in fam[k] if t["bottom"] < 0]
        xc[k] = min(neg) if neg else None
        late = [t for t in fam[k] if xc[k] is not None and t["x"] >= 1.3 * xc[k] - 1e-12]
        if not late:
            ho2[k] = {"x_c": xc[k], "enters": False}
            continue
        mx = max(late, key=lambda t: t["cos_bottom"])
        ho2[k] = {"x_c": xc[k], "enters": True, "levels": len(late), "max_cos": mx["cos_bottom"], "at": mx["x"],
                  "odd_bottoms": sum(t["parity"] == "odd" for t in late), "holds": mx["cos_bottom"] <= 0.2}
        HO2 = HO2 and ho2[k]["holds"]
        if mx["cos_bottom"] > 0.5: RO = True
    hl = []
    for t in fam["B0.5"]:
        if not (HL_RANGE[0] <= t["x"] <= HL_RANGE[1]): continue
        cand = [(abs(t["even_mu"][i]), i) for i in range(len(t["even_mu"])) if t["even_outer"][i] <= 0.05]
        if not cand:
            hl.append({"x": t["x"], "index": None}); continue
        _, i = min(cand)
        hl.append({"x": t["x"], "index": i, "cos": t["cos_even"][i], "mu": t["even_mu"][i]})
    hl_ok = bool(hl) and all(h["index"] is not None and h["cos"] >= 0.95 for h in hl)
    ho2["B0.5_localised"] = {"rows": hl, "holds": hl_ok}
    HO2 = HO2 and hl_ok
    # reported: family defect against the pairing bound
    fdr = []
    byf = {(t["key"], t["x"]): t for t in ov["family"]}
    for t in sorted(fd, key=lambda t: (t["key"], float(t["x"]))):
        b = byf[(t["key"], float(t["x"]))]
        fdr.append({"key": t["key"], "x": t["x"], "eps": t["eps"], "bottom": b["bottom"], "parity": b["parity"],
                    "eps_over_m": t["eps"] / abs(b["bottom"]), "pair": abs(b["pair_bottom"]), "cos_bottom": b["cos_bottom"]})
    C5 = bool(c5n <= mp.mpf(10) ** -30) and ov["c5_overlap"] <= 1e-12
    controls = ctl["C1_pass"] and ctl["C2_pass"] and C4 and C5 and ctl["C6_pass"]
    if not controls: verdict = "inconclusive"
    elif RN or RD or RO: verdict = "negative"
    elif HN and HD and HO1 and HO2: verdict = "positive"
    else: verdict = "inconclusive"
    summ = {"verdict": verdict, "HN": HN, "RN": RN, "HD": HD, "RD": RD, "HD_left_out": left_out, "HD_resolved": hd_resolved,
            "HO1": HO1, "HO2": HO2, "RO": RO, "controls": {"C1": ctl["C1_pass"], "C2": ctl["C2_pass"], "C4": C4, "C5": C5,
            "C6": ctl["C6_pass"]}, "C5_null_max": mp.nstr(c5n, 5), "C5_overlap": ov["c5_overlap"], "null": n0, "defect": dd,
            "rung1_min": m1, "rung2_min": m2, "ho2": ho2, "x_c": xc, "famdefect": fdr}
    json.dump(summ, open(os.path.join(OUT, "data", "analysis.json"), "w"), indent=1)
    json.dump(ctl, open(os.path.join(OUT, "data", "controls.json"), "w"), indent=1)
    json.dump({"rung1": ov["rung1"], "rung2": ov["rung2"],
               "family": [{k: v for k, v in t.items()} for t in ov["family"]]}, open(os.path.join(OUT, "data", "overlap.json"), "w"))
    write_results(summ, ctl, ov, fam)
    print(f"VERDICT: {verdict} (HN {HN}, HD {HD}, HO1 {HO1}, HO2 {HO2}; RN {RN}, RD {RD}, RO {RO}; controls {summ['controls']})", flush=True)


def write_results(S, ctl, ov, fam):
    o = ["# kernel_null_overlap — results (2026-11-17)\n", f"VERDICT: {S['verdict']}\n"]
    o.append(f"Controls: C1 Φ max {ctl['C1_max_Phi']}, kernels max {g(ctl['C1_max_kernels'], 3)}; C2 max {g(ctl['C2_max'], 3)}; C4 {S['controls']['C4']}; "
             f"C5 null {S['C5_null_max']}, overlaps {g(S['C5_overlap'], 3)}; C6a {ctl['C6a_n']} zeros, largest |L(½+iγ)|/|L(½+i(γ+0.3))| "
             f"{g(ctl['C6a_max_ratio'], 3)}, ζ against zetazero {ctl['C6a_zetazero_max']}; C6b max {g(ctl['C6b_max'], 3)} "
             f"({', '.join(f'{k} {v}' for k, v in S['controls'].items())})\n")
    if S["HD_left_out"]: o.append(f"Levels left out of HD by C3: {S['HD_left_out']}.\n")
    o.append("## The registered quantities\n")
    o.append(f"* HN holds {S['HN']} (RN {S['RN']}): `weilBInf Φ h`, 45 digits:\n")
    o.append("| level | p | pole | arch | comb | total | total / (|pole| + |arch| + |comb|) |")
    o.append("|---|---|---|---|---|---|---|")
    for t in S["null"]:
        o.append(f"| {t['level']} | {t['p']} | {t['pole'][:16]} | {t['arch'][:17]} | {t['comb'][:16]} | {t['total']} | {t['ratio']} |")
    o.append("")
    o.append(f"* HD holds {S['HD']} (RD {S['RD']}): the defect of the kernel of ξ cut on the outer quarter of the window:\n")
    o.append("| X | Φ(0.75 a)/Φ(0) | " + " | ".join(f"ε_{J}" for J in JS) + " | C3: residual of the cut on the basis | C3 | C4 |")
    o.append("|---|---|" + "---|" * len(JS) + "---|---|---|")
    for t in S["defect"]:
        o.append(f"| {t['x']} | {t['cut_start_ratio']} | " + " | ".join(g(float(t['eps'][str(J)])) for J in JS) + f" | {t['c3_resid']} | {t['c3_pass']} | {t['c4_pass']} |")
    o.append("")
    m1, m2 = S["rung1_min"], S["rung2_min"]
    o.append(f"* HO1 holds {S['HO1']}: `ζ`, {len(ov['rung1'])} stored levels: least overlap {g(m1['cos'], 6)} at level {g(m1['x'], 5)}; "
             f"`ℚ(i)`, levels ≥ {g(QI_FROM)}: least {g(m2['cos'], 6)} at level {g(m2['x'], 5)}.")
    h2 = S["ho2"]
    for k in ("zK", "L2"):
        o.append(f"* HO2 `{k}`: holds {h2[k]['holds']}: bottom state's least overlap {g(h2[k]['min_cos'], 6)} at level {g(h2[k]['at'])} "
                 f"({h2[k]['levels']} ladder levels ≥ {g(BASE_FROM)}).")
    for k in ("B0.5", "B3", "B2"):
        if not h2[k]["enters"]: o.append(f"* HO2 `{k}`: does not enter (`x_c` = {h2[k]['x_c']}).")
        else: o.append(f"* HO2 `{k}`: holds {h2[k]['holds']}: `x_c` = {g(h2[k]['x_c'])}; bottom state's largest overlap {g(h2[k]['max_cos'], 3)} at level "
                       f"{g(h2[k]['at'])} over {h2[k]['levels']} ladder levels ({h2[k]['odd_bottoms']} of them with an odd bottom, overlap 0 by parity).")
    o.append(f"* HO2 `B0.5`, the localised even state: holds {h2['B0.5_localised']['holds']}: " +
             ", ".join(f"level {g(h['x'])}: {g(h['cos'], 6) if h['index'] is not None else 'none'}" for h in h2["B0.5_localised"]["rows"]) + ".")
    o.append(f"* RO {S['RO']}.\n")
    o.append("## Reported with no verdict\n")
    o.append("Overlap of the stored even ground state with the cut kernel, every 20th level:\n")
    o.append("| function | " + " | ".join("x: cos" for _ in range(6)) + " |")
    o.append("|---|" + "---|" * 6)
    for name, key in (("ζ", "rung1"), ("ℚ(i)", "rung2")):
        rr = ov[key][::20] + [ov[key][-1]]
        for i in range(0, len(rr), 6):
            o.append(f"| {name} | " + " | ".join(f"{g(t['x'], 5)}: {t['cos']:.5f}" for t in rr[i:i + 6]) + " |" * 1)
    o.append("")
    for k in FAM:
        o.append(f"### {k}: the bottom state and the even sector's lowest states against the cut kernel\n")
        o.append("| x | bottom | parity | overlap of the bottom | overlaps of the 4 lowest even states | share of ∫K² kept by the cut |")
        o.append("|---|---|---|---|---|---|")
        for t in fam[k]:
            o.append(f"| {g(t['x'])} | {g(t['bottom'])} | {t['parity']} | {g(t['cos_bottom'], 4)} | {', '.join(g(c, 4) for c in t['cos_even'])} | {g(t['kept'], 5)} |")
        o.append("")
    o.append("The family's defect against the pairing identity (`|∫ θ h_X|/√∫h_X² ≤ ε(X)/|m|` for a unit eigenvector with eigenvalue `m`, `ε` the sup over all of `L²`; `ε_80` is the sup over the basis):\n")
    o.append("| function | X | ε_80(X) | bottom m | parity | ε_80/|m| | |∫ θ h_X|/√∫h_X² |")
    o.append("|---|---|---|---|---|---|---|")
    for t in S["famdefect"]:
        o.append(f"| {t['key']} | {t['x']} | {g(t['eps'])} | {g(t['bottom'])} | {t['parity']} | {g(t['eps_over_m'])} | {g(t['pair'])} |")
    o.append("")
    o.append("C6, reported: the baselines' bottom eigenvalue against `Σ 2 θ̂(γ)²` over the LMFDB zeros (to height 100.5; float64):\n")
    o.append("| function | X | bottom | sum over the zeros | remainder |")
    o.append("|---|---|---|---|---|")
    for t in ctl["C6_split"]: o.append(f"| {t['key']} | {t['x']} | {g(t['bottom'])} | {g(t['line'])} | {g(t['remainder'], 3)} |")
    o.append("")
    o.append("C2 (the Lean definitions by quadrature against the stored matrices): " + "; ".join(f"level {t['x']}: {t['lean'][:20]} and {t['stored'][:20]}, relative {t['rel']}" for t in ctl["C2"]) + ".\n")
    o.append("C6b (the form against the sum over the LMFDB zeros): " + "; ".join(f"{t['key']} level {t['x']}: {t['form'][:16]} and {t['zeros'][:16]}, relative {t['rel']}" for t in ctl["C6b"]) + ".\n")
    o.append("## What this does and does not say\n")
    o.append("* The verdict is the registered rule, as amended before the generator was written, applied to the registered quantities.")
    o.append("* HN is six windows at 45 digits; HD is one cut on a finite basis at eight levels; neither is a proof that nearly null windows exist at every level.")
    o.append("* The overlaps are on stored states: `ζ` to level 4, `ℚ(i)` to level 20, the family to level 70. Nothing here is about `ζ` beyond level 4.")
    o.append("* The thresholds were chosen after the quick tests; see the proposal's last section and its amendment.")
    open(os.path.join(OUT, "RESULTS.md"), "w").write("\n".join(o) + "\n")


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    {"null": stage_null, "defect": stage_defect, "kernels": stage_kernels, "overlap": stage_overlap,
     "famdefect": stage_famdefect, "controls": stage_controls, "analyze": stage_analyze}[sys.argv[1]]()
