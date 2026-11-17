"""Quick test, not a receipt. The removal family in the continuum limit (sigma -> 0), separated from N.

Xi_L(t) = 4 int_0^L Phi(u) cos(t u) du (Phi = RH.Thesis.Polya.Phi, the series of sampled_polya.phi_series; Xi_infty = xi(1/2 + i t)).
Computed as Xi(t) - R_L(t), R_L(t) = 4 int_L^infty Phi cos(t u) du (the tail: short, no cancellation at the zeros).
Non-real zeros t0 of Xi_L in the open first quadrant: solutions of F = R_L / Xi = 1, followed along the chain log F = 2 pi i k
(path following + Newton). Count checked by the argument principle on the rectangle [0, X] x [delta, Y].
E_rem(L): W(t) = (Xi_L(t)/Xi_L(0)) / prod_{t0} (1 - t^2/t0^2)(1 - t^2/conj(t0)^2) against Xi(t)/Xi(0) on the grid of
sampled_polya.xi_grid (|t| <= 10, 24 angles): max |W - Xi/Xi(0)| / max |Xi/Xi(0)|, the E of the receipt and of remove.py.

stages:  controls  |  zeros <out.jsonl> L,L,...  |  count <zeros.jsonl> <out.jsonl>  |  err <zeros.jsonl> <out.jsonl>
env: DPS (default 30), NPROC (default 8).
(v1 of this script, dps 60 and difference quotients, gave cont_zeros_v1_dps60.jsonl for L = 1, 1.25, 1.5; too slow beyond.)
"""
import sys, os, json, time
import mpmath as mp
from multiprocessing import get_context

DPS = int(os.environ.get("DPS", "30"))
NPROC = int(os.environ.get("NPROC", "8"))
_NODES = None


def nodes():
    global _NODES
    if _NODES is None:
        with mp.workdps(DPS + 10):
            _NODES = mp.calculus.quadrature.GaussLegendre(mp.mp).calc_nodes(4, mp.mp.prec)   # 24 nodes on [-1, 1]
    return _NODES


def xi(t):
    """xi(1/2 + i t), entire and even in t; evaluated at s = 1/2 - i t with Im t >= 0 (Re s >= 1/2)."""
    t = mp.mpc(t)
    if t.imag < 0:
        t = -t
    s = mp.mpf(1) / 2 - 1j * t
    return s * (s - 1) / 2 * mp.exp(-s / 2 * mp.log(mp.pi) + mp.loggamma(s / 2)) * mp.zeta(s)


def phi_v(v):
    """Phi at u = (1/2) log v, as a function of v = e^{2u} >= 1."""
    lim = mp.pi * v + mp.mp.dps * mp.log(10) + 20
    s = mp.mpf(0)
    n = 1
    v54 = v ** (mp.mpf(5) / 4)
    v94 = v54 * v
    while True:
        n2 = n * n
        e = mp.pi * n2 * v
        if n > 1 and e > lim:
            break
        s += (2 * mp.pi ** 2 * n2 * n2 * v94 - 3 * mp.pi * n2 * v54) * mp.exp(-e)
        n += 1
    return s


def tail_d(L, t, deriv=True):
    """R_L(t) = 4 int_L^infty Phi(u) cos(t u) du = 2 int_{v_L}^infty Phi(v) cos((t/2) log v) dv / v and dR_L/dt;
    Gauss-Legendre panels in v."""
    t = mp.mpc(t)
    flip = t.imag < 0
    if flip:
        t = -t
    y = t.imag
    vL = mp.exp(2 * mp.mpf(L))
    K = mp.mp.dps * mp.log(10) + 25

    def h(v):
        return -mp.pi * v + (y / 2) * mp.log(v)

    vm = max(vL, y / (2 * mp.pi))
    hm = h(vm)
    step = mp.mpf(8)
    vhi = vm + step
    while h(vhi) > hm - K:
        step *= 1.5
        vhi += step
    w = min(mp.mpf(1), 3 * vL / (abs(t.real) + 1))          # at most 1.5 rad of Re(t) (log v)/2 per panel
    npan = int(mp.ceil((vhi - vL) / w))
    w = (vhi - vL) / npan
    half_t = t / 2
    tot = mp.mpc(0)
    dtot = mp.mpc(0)
    nd = nodes()
    for p in range(npan):
        mid = vL + (p + mp.mpf(1) / 2) * w
        acc = mp.mpc(0)
        dacc = mp.mpc(0)
        for x, wt in nd:
            v = mid + x * w / 2
            lv = mp.log(v)
            e = mp.exp(1j * half_t * lv)
            ei = 1 / e
            pv = wt * phi_v(v) / v
            acc += pv * (e + ei)
            if deriv:
                dacc += pv * lv * (e - ei)
        tot += acc * w / 2
        dtot += dacc * w / 2
    R = tot                                                  # 2 * (1/2)(e + 1/e)
    dR = dtot * 1j / 2                                       # d/dt cos((t/2) lv) = -(lv/2) sin = (lv/2) i (e - 1/e)/2
    if flip:
        dR = -dR
    return R, dR


def tail(L, t):
    return tail_d(L, t, deriv=False)[0]


def direct(L, t, n=400):
    """4 int_0^L Phi cos(t u) du by mp.quad (control only; cancels badly at large real t)."""
    t = mp.mpc(t)
    pts = [mp.mpf(L) * i / n for i in range(n + 1)]
    return 4 * mp.quad(lambda u: phi_v(mp.exp(2 * u)) * mp.cos(t * u), pts)


def g(L, t):
    return xi(t) - tail(L, t)


def Fd(L, t):
    """F = R_L / Xi and G' = (log F)' = R'/R - Xi'/Xi at t."""
    R, dR = tail_d(L, t)
    hh = mp.mpf(10) ** (-(mp.mp.dps // 3)) * max(1, abs(t))
    x0 = xi(t)
    dx = (xi(t + hh) - xi(t - hh)) / (2 * hh)
    return R / x0, dR / R - dx / x0


def newton(L, t, it=40):
    tol = mp.mpf(10) ** (-(mp.mp.dps // 2))
    for _ in range(it):
        f0, gp = Fd(L, t)
        dt = (1 - 1 / f0) / gp
        if abs(dt) > 5:
            dt = dt / abs(dt) * 5
        t = t - dt
        if abs(dt) < tol:
            return t, True
    return t, False


def follow(L, t, sgn, max_steps=80):
    """from a zero t of F - 1, follow log F by sgn * 2 pi i (midpoint steps, each at most 3 in |dt|), then Newton."""
    done = mp.mpf(0)
    steps = 0
    while done < 1:
        _, gp = Fd(L, t)
        rate = sgn * 2j * mp.pi / gp
        dtau = min(1 - done, mp.mpf(1) / 3, 3 / abs(rate))
        _, gpm = Fd(L, t + rate * dtau / 2)
        t = t + sgn * 2j * mp.pi / gpm * dtau
        done += dtau
        steps += 1
        if steps > max_steps:
            return t, False, "steps"
        if t.real < 0:
            return t, False, "left"
    z, ok = newton(L, t)
    return z, ok, "" if ok else "newton"


def zeros_task(L):
    mp.mp.dps = DPS
    t0 = time.time()
    tiny = mp.mpf(10) ** -10
    x = 3 * mp.exp(2 * mp.mpf(L))            # the crossover is near 4.1 e^{2L} (deficit.out)
    if abs(F1(L, mp.mpc(x, 1))) >= 1:
        x = mp.mpf(4)
    while abs(F1(L, mp.mpc(x, 1))) < 1:
        x += mp.mpf(1) / 2
    seed, ok = newton(L, mp.mpc(x, 1))
    if not ok:
        return {"L": L, "error": "seed newton failed", "seed_x": float(x)}
    if seed.imag < 0:
        seed = mp.conj(seed)
    _, gp = Fd(L, seed)
    up = 1 if (2j * mp.pi / gp).imag > 0 else -1
    found = [seed]
    log = []
    for sgn, name in ((up, "up"), (-up, "down")):
        t = seed
        while True:
            z, ok, why = follow(L, t, sgn)
            if not ok:
                log.append({"dir": name, "stop": why, "at": [float(z.real), float(z.imag)], "from": [float(t.real), float(t.imag)]})
                break
            if any(abs(z - w) < tiny for w in found):
                log.append({"dir": name, "stop": "repeat", "at": [float(z.real), float(z.imag)]})
                break
            if name == "down" and z.imag < tiny:
                log.append({"dir": name, "stop": "reached the axis or below", "at": [float(z.real), float(z.imag)]})
                break
            found.append(z)
            t = z
    nonreal = sorted([z for z in found if z.imag > tiny and z.real > 0], key=lambda z: z.real)
    res = [abs(g(L, z) / xi(z)) for z in nonreal]
    return {"L": L, "n_quad": len(nonreal), "n_found": len(found),
            "zeros": [[mp.nstr(z.real, 25), mp.nstr(z.imag, 25)] for z in nonreal],
            "max_residual": float(max(res)) if res else 0.0, "seed": [float(seed.real), float(seed.imag)],
            "log": log, "wall": round(time.time() - t0, 1)}


def F1(L, t):
    return tail(L, t) / xi(t)


# ---------------------------------------------------------------- zeros the chain steps over, and the chain's links
def patch_task(r):
    """Newton from a grid of starts near the axis end of the chain (where the chain can step over a zero to the conjugate
    chain); then, for consecutive chain zeros (by real part), (1/2 pi i) int G' along the segment, which is 1 when no
    solution of log F = 2 pi i k lies between them."""
    mp.mp.dps = DPS
    t0 = time.time()
    L = r["L"]
    tiny = mp.mpf(10) ** -10
    zs = [mp.mpc(mp.mpf(a), mp.mpf(b)) for a, b in r["zeros"]]
    xl = max(z.real for z in zs)
    added = []
    x = xl - 25
    while x <= xl + 35:
        for y in (0.3, 1.5, 4, 8):
            z, ok = newton(L, mp.mpc(x, y), it=25)
            if not ok:
                continue
            if z.imag < 0:
                z = mp.conj(z)
            if z.imag > tiny and z.real > 0 and abs(z.real - xl) < 80 and not any(abs(z - w) < tiny for w in zs + added):
                added.append(z)
        x += mp.mpf(3) / 2
    chain = sorted(zs, key=lambda z: z.real)
    links = []
    for a, b in zip(chain[:-1], chain[1:]):
        n = 6
        tot = mp.mpc(0)
        for i in range(n + 1):
            wgt = 1 if i in (0, n) else (4 if i % 2 else 2)
            tot += wgt * Fd(L, a + (b - a) * i / n)[1]
        links.append(tot * (b - a) / n / 3 / (2j * mp.pi))
    bad = [[float(chain[i].real), float(chain[i].imag), complex(l).real, complex(l).imag]
           for i, l in enumerate(links) if abs(abs(l.real) - 1) > 0.2 or abs(l.imag) > 0.2]
    allz = sorted(zs + added, key=lambda z: z.real)
    return {"L": L, "n_quad": len(allz), "n_chain": len(zs), "added": [[float(z.real), float(z.imag)] for z in added],
            "zeros": [[mp.nstr(z.real, 25), mp.nstr(z.imag, 25)] for z in allz],
            "links_checked": len(links), "links_bad": bad,
            "link_max_dev": float(max([abs(abs(l.real) - 1) + abs(l.imag) for l in links] or [0])),
            "max_residual": float(max(abs(g(L, z) / xi(z)) for z in allz)), "wall": round(time.time() - t0, 1)}


def stage_patch(zpath, out):
    rows = [json.loads(l) for l in open(zpath)]
    rows = [r for r in rows if "error" not in r]
    with get_context("spawn").Pool(NPROC) as pool, open(out, "w") as f:
        for r in pool.imap_unordered(patch_task, rows):
            f.write(json.dumps(r) + "\n"); f.flush()
            print({k: v for k, v in r.items() if k != "zeros"}, flush=True)


# ---------------------------------------------------------------- argument principle
def _phase_seg(L, a, b, ga, gb, depth=0):
    d = mp.arg(gb / ga)
    if abs(d) < mp.mpf(1) / 2 or depth > 30:
        return d, 0
    m = (a + b) / 2
    gm = g(L, m)
    d1, n1 = _phase_seg(L, a, m, ga, gm, depth + 1)
    d2, n2 = _phase_seg(L, m, b, gm, gb, depth + 1)
    return d1 + d2, n1 + n2 + 1


def count_task(task):
    L, a_re, a_im, b_re, b_im, n = task
    mp.mp.dps = DPS
    a = mp.mpc(a_re, a_im)
    b = mp.mpc(b_re, b_im)
    tot = mp.mpf(0)
    extra = 0
    prev = a
    gprev = g(L, a)
    worst = abs(gprev) / abs(xi(a))
    for i in range(1, n + 1):
        cur = a + (b - a) * i / n
        gc = g(L, cur)
        worst = min(worst, abs(gc) / abs(xi(cur)))
        d, e = _phase_seg(L, prev, cur, gprev, gc)
        tot += d
        extra += e
        prev, gprev = cur, gc
    return {"L": L, "dphase": mp.nstr(tot, 20), "evals": n + extra, "min_rel": float(worst)}


def stage_count(zpath, out):
    rows = [json.loads(l) for l in open(zpath)]
    if os.environ.get("LS"):
        keep = [float(s) for s in os.environ["LS"].split(",")]
        rows = [r for r in rows if r["L"] in keep]
    tasks = []
    meta = {}
    for r in rows:
        if "error" in r:
            continue
        L = r["L"]
        zs = [(float(a), float(b)) for a, b in r["zeros"]]
        delta = 0.25
        X = 1.12 * max([z[0] for z in zs] + [10.0]) + 3.0
        Y = 1.25 * max([z[1] for z in zs] + [10.0]) + 5.0
        meta[L] = {"X": X, "Y": Y, "delta": delta, "chain_above_delta": sum(1 for z in zs if z[1] > delta),
                   "chain_all": len(zs)}
        # bottom (0,delta)->(X,delta); right (X,delta)->(X,Y); top (X,Y)->(0,Y); left edge: Xi_L > 0 on the imaginary axis
        sb, se = float(os.environ.get("STEP_B", "0.04")), float(os.environ.get("STEP_E", "0.08"))   # refined where the phase moves > 0.5
        for (p, q, step) in [((0.0, delta), (X, delta), sb), ((X, delta), (X, Y), se), ((X, Y), (0.0, Y), se)]:
            length = abs(complex(*q) - complex(*p))
            nchunk = max(1, int(length / 25))
            for c in range(nchunk):
                a = (p[0] + (q[0] - p[0]) * c / nchunk, p[1] + (q[1] - p[1]) * c / nchunk)
                b = (p[0] + (q[0] - p[0]) * (c + 1) / nchunk, p[1] + (q[1] - p[1]) * (c + 1) / nchunk)
                tasks.append((L, a[0], a[1], b[0], b[1], max(4, int(length / nchunk / step))))
    acc = {L: mp.mpf(0) for L in meta}
    ev = {L: 0 for L in meta}
    mr = {L: 1.0 for L in meta}
    with get_context("spawn").Pool(NPROC) as pool:
        for r in pool.imap_unordered(count_task, tasks, chunksize=1):
            acc[r["L"]] += mp.mpf(r["dphase"])
            ev[r["L"]] += r["evals"]
            mr[r["L"]] = min(mr[r["L"]], r["min_rel"])
    with open(out, "w") as f:
        for L in sorted(meta):
            m = meta[L]
            m.update({"L": L, "winding": float(acc[L] / (2 * mp.pi)), "evals": ev[L], "min_rel_g": mr[L]})
            f.write(json.dumps(m) + "\n")
            print(m, flush=True)


# ---------------------------------------------------------------- the error of the repaired function
def err_task(r):
    import numpy as np
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../../compute/sage/sampled_polya"))
    import sampled_polya as SP
    mp.mp.dps = DPS
    L = r["L"]
    zs = [mp.mpc(mp.mpf(a), mp.mpf(b)) for a, b in r["zeros"]]
    G, XG, XM = SP.xi_grid(mp)
    g0 = g(L, 0)
    x0 = xi(0)

    def P(t):
        t2 = t * t
        return mp.fprod([(1 - t2 / (z * z)) * (1 - t2 / (mp.conj(z) ** 2)) for z in zs])

    W, Wraw, XI = [], [], []
    for t in G:
        tt = mp.mpc(t.real, t.imag)
        raw = g(L, tt) / g0
        Wraw.append(complex(raw))
        W.append(complex(raw / P(tt)))
        XI.append(complex(xi(tt) / x0))
    W = np.array(W); Wraw = np.array(Wraw); XI = np.array(XI)
    rad = np.abs(np.array(G))
    return {"L": L, "n_quad": len(zs), "n_off": 4 * len(zs),
            "E_rem": float(np.max(np.abs(W - XI)) / XM), "E_raw": float(np.max(np.abs(Wraw - XI)) / XM),
            "E_rem_r5": float(np.max(np.abs(W - XI)[rad <= 5.0001]) / XM),
            "xi_grid_check": float(np.max(np.abs(XI - XG))),
            "S_re": float(sum(2 * (1 / (z * z)).real for z in zs)), "S_abs": float(sum(2 / abs(z) ** 2 for z in zs)),
            "x_min": float(min(z.real for z in zs)), "x_max": float(max(z.real for z in zs)),
            "y_max": float(max(z.imag for z in zs)), "y_min": float(min(z.imag for z in zs)),
            "t_abs_min": float(min(abs(z) for z in zs))}


def stage_err(zpath, out):
    rows = [json.loads(l) for l in open(zpath)]
    rows = [r for r in rows if "error" not in r]
    with get_context("spawn").Pool(NPROC) as pool, open(out, "w") as f:
        for r in pool.imap_unordered(err_task, rows):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(r, flush=True)


def stage_zeros(out, Ls):
    with get_context("spawn").Pool(NPROC) as pool, open(out, "w") as f:
        for r in pool.imap_unordered(zeros_task, Ls):
            f.write(json.dumps(r) + "\n"); f.flush()
            print({k: v for k, v in r.items() if k != "zeros"}, flush=True)


def stage_controls():
    mp.mp.dps = DPS
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../../compute/sage/sampled_polya"))
    import sampled_polya as SP
    c1 = max(abs(phi_v(mp.exp(2 * mp.mpf(u))) - SP.phi_series(mp, u)) / abs(SP.phi_series(mp, u)) for u in [0.0, 0.3, 0.9, 1.2])
    c2 = []
    for (L, t) in [(1.0, mp.mpc(0)), (1.0, mp.mpc(7, 0)), (1.0, mp.mpc(12, 9)), (1.5, mp.mpc(30, 40)), (0.5, mp.mpc(3, 2))]:
        c2.append(float(abs(direct(L, t) + tail(L, t) - xi(t)) / abs(xi(t))))
    # C3: the analytic derivative of the tail against a difference quotient
    c3 = []
    for (L, t) in [(1.0, mp.mpc(25, 20)), (2.0, mp.mpc(150, 60)), (1.5, mp.mpc(40, -30))]:
        R, dR = tail_d(L, t)
        hh = mp.mpf(10) ** -10
        num = (tail(L, t + hh) - tail(L, t - hh)) / (2 * hh)
        c3.append(float(abs(dR - num) / abs(num)))
    # C4: the v1 zeros (dps 60, difference quotients) are zeros here
    c4 = []
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cont_zeros_v1_dps60.jsonl")
    for l in open(p):
        r = json.loads(l)
        for a, b in r["zeros"]:
            z = mp.mpc(mp.mpf(a), mp.mpf(b))
            c4.append(float(abs(g(r["L"], z) / xi(z))))
    t0 = time.time()
    for _ in range(5):
        Fd(2.0, mp.mpc(150, 60))
    print(json.dumps({"dps": DPS, "C1_phi_rel": float(c1), "C2_split_rel": c2, "C3_dtail_rel": c3,
                      "C4_v1_zero_residual_max": max(c4), "Fd_seconds": round((time.time() - t0) / 5, 4)}), flush=True)


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "controls":
        stage_controls()
    elif st == "zeros":
        stage_zeros(sys.argv[2], [float(s) for s in sys.argv[3].split(",")])
    elif st == "patch":
        stage_patch(sys.argv[2], sys.argv[3])
    elif st == "count":
        stage_count(sys.argv[2], sys.argv[3])
    elif st == "err":
        stage_err(sys.argv[2], sys.argv[3])
