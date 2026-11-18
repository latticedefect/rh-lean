"""Quick test (scratch; no proposal, no receipt). Run from the repository root:
  sage -python intake/raw/plans_2026-11-17/real_axis_door/scratch/overlap_zero_model.py

Uses the level matrices that plans_2026-11-17/zero_model built (its scratch/mats80, not in git: zeta, prime side, even
basis P_{2i}(u/a) on [-a, a], a = (log x)/2, J = 80, 60 digits; F is the form without its pole term, G the Gram
diagonal, c the pole moments). At the integer levels 2..10:
  * the ground state of the full form F + 2 c c^T (pole term included: the door's form), its bottom m and the next
    eigenvalue;
  * its overlap cos = |int theta h| / sqrt(int theta^2 int h^2) with the kernel of xi cut to the window, for
      plain1: the cut of KernelCut.lean's shape, 1 on |w| <= a/2, 0 from a on (cutoff r = a, s = a/2),
      plain2: the same with s = 3a/4,
      moll:   plain1 with r = 7a/8, convolved with a bump of radius a/8 (integral 1);
  * the share of the ground state's L2 mass in the modes P_{2i}, i >= 20, and i >= 40.
Writes overlap_zero_model.jsonl beside this file.
"""
import sys, os, json, time
from multiprocessing import get_context
import numpy as np
from numpy.polynomial import legendre as Lg

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "../../../../.."))
MATS = os.path.join(ROOT, "intake/raw/plans_2026-11-17/zero_model/scratch/mats80")
LEVELS = [s for s in os.environ.get("XS", "2,3,4,5,6,7,8,9,10").split(",")]
DPS = 70


def Phi(u):
    """The kernel of xi in LocalisedLimit.lean's normalisation (xiKernel)."""
    u = np.abs(np.asarray(u, dtype=float))
    out = np.zeros_like(u)
    for n in range(1, 40):
        out += 2 * (2 * np.pi ** 2 * n ** 4 * np.exp(4.5 * u) - 3 * np.pi * n ** 2 * np.exp(2.5 * u)) \
            * np.exp(-np.pi * n ** 2 * np.exp(2 * u))
    return out


def st(x):
    """Mathlib's Real.smoothTransition."""
    x = np.asarray(x, dtype=float)
    out = np.where(x >= 1, 1.0, 0.0)
    m = (x > 0) & (x < 1)
    xm = x[m]
    e1 = np.exp(-1 / xm); e2 = np.exp(-1 / (1 - xm))
    out[m] = e1 / (e1 + e2)
    return out


def cutoff(r, s, w):
    """RH.LevelThree.cutoff r s."""
    return st((r * r - np.asarray(w, dtype=float) ** 2) / (r * r - s * s))


def gl(lo, hi, n):
    t, w = np.polynomial.legendre.leggauss(n)
    return 0.5 * (hi - lo) * t + 0.5 * (hi + lo), 0.5 * (hi - lo) * w


def task(xs):
    import mpmath as mp
    mp.mp.dps = DPS
    t0 = time.time()
    m = json.load(open(os.path.join(MATS, "mat_%.4f.json" % float(xs))))
    n = m["J"]; a = float(m["a"])
    F = mp.matrix([[mp.mpf(t) for t in row] for row in m["F"]])
    G = [mp.mpf(t) for t in m["G"]]; c = [mp.mpf(t) for t in m["c"]]
    A = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            A[i, j] = (F[i, j] + 2 * c[i] * c[j]) / mp.sqrt(G[i] * G[j])
    E, Q = mp.eigsy(A)
    order = sorted(range(n), key=lambda k: E[k])
    k0, k1 = order[0], order[1]
    v = [Q[i, k0] / mp.sqrt(G[i]) for i in range(n)]                 # coefficients, v^T G v = 1
    mass = [float(Q[i, k0] ** 2) for i in range(n)]
    vf = np.array([float(t) for t in v])
    co = np.zeros(2 * n - 1)
    co[0::2] = vf
    theta = lambda w: np.where(np.abs(w) <= a, Lg.legval(np.clip(np.asarray(w, dtype=float) / a, -1, 1), co), 0.0)
    W, WW = gl(-a, a, 1200)
    th = theta(W)
    n2 = float(np.sum(WW * th * th))

    def cos_with(h):
        hh = h(W)
        return float(abs(np.sum(WW * th * hh)) / np.sqrt(n2 * np.sum(WW * hh * hh)))

    plain1 = lambda w: Phi(w) * cutoff(a, a / 2, w)
    plain2 = lambda w: Phi(w) * cutoff(a, 0.75 * a, w)
    r = a / 8
    V, VW = gl(-r, r, 200)
    bump = np.exp(-1 / (1 - (V / r) ** 2)); bump /= np.sum(VW * bump)
    base = lambda w: Phi(w) * cutoff(a - r, a / 2, w)
    moll = lambda w: np.array([np.sum(VW * bump * base(x - V)) for x in np.asarray(w, dtype=float)])
    return {"x": xs, "a": a, "J": n, "bottom": mp.nstr(E[k0], 8), "next": mp.nstr(E[k1], 8),
            "norm2_check": n2, "cos_plain_half": cos_with(plain1), "cos_plain_3q": cos_with(plain2),
            "cos_moll": cos_with(moll), "mass_i_ge_20": float(sum(mass[20:])), "mass_i_ge_40": float(sum(mass[40:])),
            "sign_at_0": float(np.sign(theta(np.array([0.0]))[0])), "wall": round(time.time() - t0, 1)}


if __name__ == "__main__":
    out = os.path.join(HERE, "overlap_zero_model.jsonl")
    rows = []
    with get_context("spawn").Pool(min(8, len(LEVELS))) as pool:
        for r in pool.imap(task, LEVELS):
            rows.append(r)
            print(json.dumps(r), flush=True)
    json.dump(rows, open(out, "w"), indent=1)
