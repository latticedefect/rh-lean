"""Quick test, not a receipt. The Weil form of zeta from its zeros (LMFDB) against the form from the primes, and the
level at which an off-line pair of zeros would first make the form negative.

Even windows on [-a, a], a = (1/2) log x, basis P_{2i}(u/a), i < J (the basis of widen_budget / golden_ladder).
Prime side (exact in the basis): F = Ar + sum_{m < x} Pr_m, from golden_ladder.level_real with the weights of zeta.
Transform of the i-th basis function: v_i(tau) = int P_{2i}(u/a) cos(tau u) du = 2 a (-1)^i j_{2i}(a tau).

E1 (the zeros give the form): for a smooth window g of zero pole moment (two polynomials (1 - s^2)^p, s = u/a, combined
    to kill the pole moment), the prime-side F(g) against 2 sum_{n <= 30} ghat(gamma_n)^2 over the 30 LMFDB zeros, plus the
    smooth remainder (1/pi) int_H^infty ghat^2 archKernel, H = 102.5 (ghat^2 decays like tau^-2p-2... , so this is small).
E2 (which level sees which zeros): F_pert = F - 2 v(g_k) v(g_k)^T - 2 v(g_{k+1}) v(g_{k+1})^T + 4 Re[v(z) v(z)^T],
    z = (g_k + g_{k+1})/2 + i delta: the form if the zeros g_k, g_{k+1} had left the line as a quadruple at distance delta.
    Lowest eigenvalue on the subspace of zero pole moment, at each level of a grid; the first level where it is negative.

Every row is appended to its jsonl as it is computed; every stage writes start/end lines to log.txt.
usage:  zero_model.py e1 <out.jsonl>     |    zero_model.py mats <dir>    |    zero_model.py e2 <dir> <out.jsonl>
env: J (default 48), DPS (60), NPROC (8), XS (levels, default 2.0,2.5,...,14.0)
"""
import sys, os, json, time
from multiprocessing import get_context

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../../../../.."))
sys.path.insert(0, os.path.join(ROOT, "compute/sage/golden_ladder"))
sys.path.insert(0, os.path.join(ROOT, "compute/sage/widen_budget"))
J = int(os.environ.get("J", "48"))
DPS = int(os.environ.get("DPS", "60"))
NPROC = int(os.environ.get("NPROC", "4"))
MIN_FREE_GB = float(os.environ.get("MIN_FREE_GB", "6"))      # a task waits while the machine has less than this available
RSS_CAP_GB = float(os.environ.get("RSS_CAP_GB", "3"))        # a worker stops if its own memory passes this
NGL = 300
CACHE = os.path.join(ROOT, ".lake/breathing/cache80.json" if J > 64 else ".lake/breathing/cache64.json")
_DATA = {}
XS = os.environ.get("XS") or ",".join("%.4f" % (2 + 0.5 * i) for i in range(25))
LOG = os.path.join(HERE, "log.txt")


def log(msg):
    with open(LOG, "a") as f:
        f.write(time.strftime("%Y-%m-%dT%H:%M:%S") + " " + msg + "\n")


def free_gb():
    """memory available on the machine (macOS vm_stat: free + inactive + speculative + purgeable pages), in GB."""
    try:
        out = os.popen("vm_stat").read()
        page = 16384
        for line in out.splitlines():
            if "page size of" in line:
                page = int(line.split("page size of")[1].split()[0])
        tot = 0
        for line in out.splitlines():
            for key in ("Pages free", "Pages inactive", "Pages speculative", "Pages purgeable"):
                if line.startswith(key):
                    tot += int(line.split(":")[1].strip().rstrip("."))
        return tot * page / 1e9
    except Exception:
        return float("inf")


def rss_gb():
    import resource
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e9      # bytes on macOS


def guard(tag):
    """memory guard, called at the start of every task: wait while the machine is short, stop if this worker is too big."""
    waited = 0
    while free_gb() < MIN_FREE_GB:
        if waited == 0:
            log("guard %s: %.1f GB available < %.1f, waiting" % (tag, free_gb(), MIN_FREE_GB))
        time.sleep(15); waited += 15
        if waited >= 1800:
            log("guard %s: still short after 30 min, stopping this task" % tag)
            raise SystemExit("memory guard: machine short of memory")
    if rss_gb() > RSS_CAP_GB:
        log("guard %s: worker at %.2f GB > cap %.1f, stopping" % (tag, rss_gb(), RSS_CAP_GB))
        raise SystemExit("memory guard: worker over its cap")


def zeros(mp):
    d = json.load(open(os.path.join(HERE, "lmfdb_zeta_zeros.json")))
    return [mp.mpf(s) for s in d["positive_zeros"]]


def vvec(mp, a, tau, n):
    """(v_0, ..., v_{n-1}) at tau (real or complex): 2 a (-1)^i j_{2i}(a tau)."""
    z = a * tau
    out = []
    for i in range(n):
        k = 2 * i
        jk = mp.sqrt(mp.pi / (2 * z)) * mp.besselj(k + mp.mpf(1) / 2, z)
        out.append(2 * a * (-1) ** i * jk)
    return out


def prime_side(mp, xs, n):
    import golden_ladder as gl, widen_budget as wb
    if n not in _DATA:
        _DATA[n] = (wb._load(CACHE, mp, n), wb.gl_nodes(mp, NGL))
    data, nodes = _DATA[n]
    L = gl.level_real(mp, data, nodes, xs, n)
    F = L["Ar"].copy()
    for m in L["Pr"]:
        F = F + L["Pr"][m]
    return L, F


def arch_kernel(mp, tau):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * tau / 2)) - mp.log(mp.pi)


# ---------------------------------------------------------------- E1
def e1_task(xs):
    import mpmath as mp
    mp.mp.dps = DPS
    t0 = time.time()
    n = 12
    L, F = prime_side(mp, xs, n)
    a = L["a"]
    # (1 - s^2)^p in the even Legendre basis, by Gauss-Legendre projection (exact: degree 2p <= 2n - 2)
    import widen_budget as wb
    nodes = wb.gl_nodes(mp, 80)

    def coeffs(p):
        c = [mp.mpf(0)] * n
        for s, w in nodes:
            P = wb.legendre_vals(mp, s, 2 * n)
            f = (1 - s * s) ** p
            for i in range(n):
                c[i] += w * f * P[2 * i] * (4 * i + 1) / 2
        return mp.matrix(c)

    out = []
    for (p, q) in [(4, 5), (6, 7)]:
        g1, g2 = coeffs(p), coeffs(q)
        m1, m2 = (L["c"].T * g1)[0], (L["c"].T * g2)[0]
        g = g1 - (m1 / m2) * g2
        pole = (L["c"].T * g)[0]
        norm = (g.T * L["G"] * g)[0]
        prime = (g.T * F * g)[0]
        zs = zeros(mp)
        terms = []
        for gam in zs:
            v = vvec(mp, a, gam, n)
            gh = mp.fsum(g[i] * v[i] for i in range(n))
            terms.append(2 * gh * gh)
        H = mp.mpf("102.5")

        def integrand(t):
            v = vvec(mp, a, t, n)
            gh = mp.fsum(g[i] * v[i] for i in range(n))
            return gh * gh * arch_kernel(mp, t)

        with mp.workdps(20):
            tail = mp.quad(integrand, mp.linspace(H, H + 200, 41)) / mp.pi
        zsum = mp.fsum(terms)
        out.append({"x": xs, "p": [p, q], "pole_moment": mp.nstr(pole, 5), "norm": mp.nstr(norm, 12),
                    "prime_side": mp.nstr(prime, 25), "zero_sum_30": mp.nstr(zsum, 25), "tail_102.5_302.5": mp.nstr(tail, 8),
                    "diff": mp.nstr(prime - zsum - tail, 8), "rel_diff": mp.nstr((prime - zsum - tail) / prime, 8),
                    "share_first_k": [mp.nstr(mp.fsum(terms[:k]) / prime, 8) for k in (1, 2, 3, 5, 10, 20, 30)],
                    "wall": round(time.time() - t0, 1)})
    return out


def stage_e1(out):
    xs = ["3.0000", "4.0000", "6.0000", "10.0000"]
    log("e1 start levels=" + ",".join(xs))
    with get_context("spawn").Pool(min(NPROC, len(xs))) as pool, open(out, "a") as f:
        for rows in pool.imap_unordered(e1_task, xs):
            for r in rows:
                f.write(json.dumps(r) + "\n"); f.flush()
                log("e1 row x=%s p=%s rel_diff=%s" % (r["x"], r["p"], r["rel_diff"]))
    log("e1 end")


# ---------------------------------------------------------------- E2
def mats_task(args):
    import mpmath as mp
    xs, d = args
    mp.mp.dps = DPS
    guard("mats x=%s" % xs)
    t0 = time.time()
    L, F = prime_side(mp, xs, J)
    p = os.path.join(d, "mat_%s.json" % xs)
    json.dump({"x": xs, "J": J, "dps": DPS, "a": mp.nstr(L["a"], DPS),
               "F": [[mp.nstr(F[i, j], DPS) for j in range(J)] for i in range(J)],
               "G": [mp.nstr(L["G"][i, i], DPS) for i in range(J)],
               "c": [mp.nstr(L["c"][i], DPS) for i in range(J)]}, open(p, "w"))
    return xs, round(time.time() - t0, 1)


def stage_mats(d):
    os.makedirs(d, exist_ok=True)
    xs = [s for s in XS.split(",") if not os.path.exists(os.path.join(d, "mat_%s.json" % s))]
    log("mats start J=%d dps=%d levels=%d nproc=%d free=%.1fGB" % (J, DPS, len(xs), NPROC, free_gb()))
    with get_context("spawn").Pool(NPROC, maxtasksperchild=12) as pool:
        for x, w in pool.imap_unordered(mats_task, [(s, d) for s in xs]):
            log("mats x=%s wall=%ss saved (free %.1f GB)" % (x, w, free_gb()))
    log("mats end")


CASES = [(k, dl) for k in (1, 3, 5, 8) for dl in ("0", "0.05", "0.2", "0.45")]   # k: zeros number k and k+1 (1-based); delta 0 = unperturbed


def e2_task(args):
    import mpmath as mp, widen_budget as wb
    xs, d = args
    mp.mp.dps = DPS
    t0 = time.time()
    m = json.load(open(os.path.join(d, "mat_%s.json" % xs)))
    n = m["J"]
    a = mp.mpf(m["a"])
    F = mp.matrix([[mp.mpf(s) for s in row] for row in m["F"]])
    G = mp.diag([mp.mpf(s) for s in m["G"]])
    c = mp.matrix([mp.mpf(s) for s in m["c"]])
    zs = zeros(mp)
    rows = []
    for k, dl in CASES:
        g1, g2 = zs[k - 1], zs[k]
        M = F.copy()
        if dl != "0":
            v1 = mp.matrix(vvec(mp, a, g1, n)); v2 = mp.matrix(vvec(mp, a, g2, n))
            z = mp.mpc((g1 + g2) / 2, mp.mpf(dl))
            vz = vvec(mp, a, z, n)
            for i in range(n):
                for j in range(n):
                    M[i, j] += -2 * v1[i] * v1[j] - 2 * v2[i] * v2[j] + 4 * mp.re(vz[i] * vz[j])
        E = wb.cmin(mp, M, G, c)
        rows.append({"x": xs, "k": k, "zeros": [float(g1), float(g2)], "delta": dl, "mu": mp.nstr(E[0], 12), "mu2": mp.nstr(E[1], 12)})
    return xs, rows, round(time.time() - t0, 1)


def stage_e2(d, out):
    xs = XS.split(",")
    log("e2 start levels=%d cases=%d" % (len(xs), len(CASES)))
    with get_context("spawn").Pool(NPROC) as pool, open(out, "a") as f:
        for x, rows, w in pool.imap_unordered(e2_task, [(s, d) for s in xs]):
            for r in rows:
                f.write(json.dumps(r) + "\n")
            f.flush()
            log("e2 x=%s wall=%ss" % (x, w))
    log("e2 end")


# ---------------------------------------------------------------- E3: the first negative level, by bisection on the level grid
PAIRS = [1, 3, 5, 8, 11, 15, 20, 25, 29]
DELTAS = ["0.01", "0.02", "0.05", "0.1", "0.2", "0.45"]


def _load_mat(mp, d, xs):
    m = json.load(open(os.path.join(d, "mat_%s.json" % xs)))
    n = m["J"]
    return (n, mp.mpf(m["a"]), mp.matrix([[mp.mpf(t) for t in row] for row in m["F"]]),
            mp.diag([mp.mpf(t) for t in m["G"]]), mp.matrix([mp.mpf(t) for t in m["c"]]))


def _mu(mp, d, xs, k, dl):
    import widen_budget as wb
    n, a, F, G, c = _load_mat(mp, d, xs)
    M = F.copy()
    if dl != "0":
        zs = zeros(mp)
        g1, g2 = zs[k - 1], zs[k]
        v1 = vvec(mp, a, g1, n); v2 = vvec(mp, a, g2, n)
        vz = vvec(mp, a, mp.mpc((g1 + g2) / 2, mp.mpf(dl)), n)
        for i in range(n):
            for j in range(n):
                M[i, j] += -2 * v1[i] * v1[j] - 2 * v2[i] * v2[j] + 4 * mp.re(vz[i] * vz[j])
    return wb.cmin(mp, M, G, c)[0]


def e3_task(args):
    import mpmath as mp
    kind, k, dl, d, xs = args
    mp.mp.dps = DPS
    guard("e3 k=%s delta=%s" % (k, dl))
    t0 = time.time()
    if kind == "unpert":
        mu = _mu(mp, d, xs[0], 0, "0")
        log("e3 unperturbed x=%s mu=%s" % (xs[0], mp.nstr(mu, 8)))
        return {"kind": "unperturbed", "x": xs[0], "mu": mp.nstr(mu, 12), "wall": round(time.time() - t0, 1)}
    zs = zeros(mp)
    solves = []

    def neg(i):
        mu = _mu(mp, d, xs[i], k, dl)
        solves.append([xs[i], mp.nstr(mu, 8)])
        log("e3 k=%d delta=%s x=%s mu=%s rss=%.2fGB" % (k, dl, xs[i], mp.nstr(mu, 8), rss_gb()))
        with open(os.path.join(HERE, "e3_solves.jsonl"), "a") as fs:      # every solve saved the moment it is done
            fs.write(json.dumps({"k": k, "delta": dl, "x": xs[i], "mu": mp.nstr(mu, 12)}) + "\n")
        return mu < 0

    lo, hi = 0, len(xs) - 1          # invariant aimed at: not negative at lo, negative at hi
    first = None
    if not neg(hi):
        first = "none up to %s" % xs[hi]
    elif neg(lo):
        first = "at or below %s" % xs[lo]
    else:
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if neg(mid):
                hi = mid
            else:
                lo = mid
        first = xs[hi]
    return {"kind": "threshold", "k": k, "zeros": [float(zs[k - 1]), float(zs[k])], "mid": float((zs[k - 1] + zs[k]) / 2),
            "gap": float(zs[k] - zs[k - 1]), "delta": dl, "first_negative": first, "last_nonnegative": xs[lo] if first == xs[hi] else None,
            "solves": solves, "wall": round(time.time() - t0, 1)}


def stage_e3(d, out):
    xs = XS.split(",")
    done = set()
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            done.add(("thr", r["k"], r["delta"]) if r["kind"] == "threshold" else ("unpert", r["x"]))
    tasks = [("thr", k, dl, d, xs) for k in PAIRS for dl in DELTAS if ("thr", k, dl) not in done]
    tasks += [("unpert", 0, "0", d, [s]) for s in xs if abs(float(s) - round(float(s))) < 1e-9 and ("unpert", s) not in done]
    log("e3 start tasks=%d (already done %d) levels=%d J=%d dps=%d nproc=%d free=%.1fGB" % (len(tasks), len(done), len(xs), J, DPS, NPROC, free_gb()))
    with get_context("spawn").Pool(NPROC, maxtasksperchild=6) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(e3_task, tasks, chunksize=1):
            f.write(json.dumps(r) + "\n"); f.flush()
    log("e3 end")


if __name__ == "__main__":
    st = sys.argv[1]
    if st == "e1":
        stage_e1(sys.argv[2])
    elif st == "mats":
        stage_mats(sys.argv[2])
    elif st == "e2":
        stage_e2(sys.argv[2], sys.argv[3])
    elif st == "e3":
        stage_e3(sys.argv[2], sys.argv[3])
