"""Quick test, not a receipt. Removal to z = -1 (each off-circle root pair replaced by a double root at -1) of the hard-window sampled Polya polynomial.
Q(z) = sum_k Phi(u_k) z^k; T(theta) = R(cos theta). Every root x of R off [-1, 1] (equivalently every root z of Q off |z| = 1)
is replaced by x' = cos(arg(x + sqrt(x^2 - 1))) (the root pair z, 1/z moved radially onto the circle); R_proj = lead * prod (x - x').
Q_proj has every root on the circle by construction. Reported: n_off, the angles of the moved roots in t = angle/sigma, |Im| of the
moved approximant zeros, and E (relative sup error on the tied-scale grid |t| <= 10) for T and T_proj normalised at 0."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "../../../../../compute/sage/sampled_polya"))
import numpy as np, mpmath as mp, sampled_polya as SP
from multiprocessing import get_context

def run(args):
    import mpmath as mp
    L, N = args
    mp.mp.dps = int(1.5 * float(mp.pi * mp.e ** (2 * L)) / 2.302585 + 120)
    a, sig = SP.coeffs(mp, L, N)
    c = a[N // 2:]
    d = [c[0]] + [2 * t for t in c[1:]]
    mono = SP.cheb_to_mono(mp, d)
    coef = list(reversed(mono))
    xs = mp.polyroots(coef, maxsteps=8000, extraprec=800)
    lead = coef[0]
    xp, moved = [], []
    for x in xs:
        z = x + mp.sqrt(x * x - 1)
        if abs(mp.log(abs(z))) < mp.mpf(10) ** -20:
            xp.append(mp.re(x))
        else:
            xp.append(mp.mpf(-1))
            # the approximant zero t0 = (angle + i log|z|... ) / sigma: z = e^{i sigma t0}
            t0 = -1j * mp.log(z) / sig
            moved.append([float(abs(mp.re(t0))), float(abs(mp.im(t0)))])
    G, XG, XM = SP.xi_grid(mp)
    def ev(roots, th):
        return lead * mp.fprod([mp.cos(th) - r for r in roots])
    with mp.workdps(mp.mp.dps):
        P0 = ev(xs, mp.mpf(0)); Pp0 = ev(xp, mp.mpf(0))
        W = np.array([complex(ev(xs, mp.mpc(t.real, t.imag) * sig) / P0) for t in G])
        Wp = np.array([complex(ev(xp, mp.mpc(t.real, t.imag) * sig) / Pp0) for t in G])
    E = float(np.max(np.abs(W - XG)) / XM); Ep = float(np.max(np.abs(Wp - XG)) / XM)
    moved.sort()
    return {"L": L, "N": N, "n_off": 2 * len(moved), "E": E, "E_proj": Ep,
            "moved_t_min": moved[0] if moved else None, "moved_t_max": moved[-1] if moved else None,
            "moved_im_max": max([m[1] for m in moved] or [0])}

if __name__ == "__main__":
    tasks = [tuple(map(float, s.split(":"))) for s in os.environ["TASKS"].split(",")]; tasks = [(L, int(N)) for L, N in tasks]
    with get_context("spawn").Pool(8) as pool, open(sys.argv[1], "w") as f:
        for r in pool.imap_unordered(run, tasks):
            f.write(json.dumps(r) + "\n"); f.flush(); print(r, flush=True)
