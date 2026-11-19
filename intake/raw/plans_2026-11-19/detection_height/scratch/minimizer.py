"""Quick test (not a receipt): where does the hardest photon-free window of each level live in frequency?

Tom, 2026-11-19: "with complex time we have the radius/pi rotation and some sort of weird flipping that should transfer
positivity", "test the flip". detect.py found that level x sees zeros up to height about 2πx. If the hardest window at level n is a
wave packet at height about 2πn, then one level up is a rotation of its phase by about e^{2πit} (a shift of 2π in frequency), and
the per-level factor of the minimum (photon_lock: about 1e-5 per level) is that rotation's price.

Same zero-side model as detect.py (ζ's zeros to height 1500, the smooth density above, no planted zero): the photon-free minimum
of Q(g)/‖g‖², its minimiser's |ĝ(τ)|², where its Fourier mass sits, and the gaps of the minimiser's ĝ to the zeros.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/minimizer.py [levels]
"""
import math, sys, time
import mpmath as mp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import detect as dt


def gram(a, J, n=240):
    xs, ws = dt.gl(n)
    G = mp.zeros(J, J)
    for u, w in zip(xs, ws):
        t = (2 * u - 1) * a
        env = mp.cos(mp.pi * t / (2 * a)) ** 8
        ph = [mp.cos(j * mp.pi * t / a) for j in range(J)]
        c = 2 * a * w * env
        for i in range(J):
            for j in range(i, J):
                G[i, j] += c * ph[i] * ph[j]
    for i in range(J):
        for j in range(i):
            G[i, j] = G[j, i]
    return G


def minimiser(x, J):
    a, A, p = dt.build(x, J)
    G = gram(a, J)
    piv = max(range(J), key=lambda j: abs(p[j]))
    keep = [j for j in range(J) if j != piv]
    E = mp.zeros(J, J - 1)
    for col, j in enumerate(keep):
        E[j, col] = 1
        E[piv, col] = -p[j] / p[piv]
    QP = E.T * A * E; GP = E.T * G * E
    L = mp.cholesky(GP)
    Li = mp.inverse(L)
    M = Li * QP * Li.T
    M = (M + M.T) / 2
    ev, V = mp.eigsy(M)
    k = min(range(len(ev)), key=lambda i: ev[i])
    y = Li.T * V[:, k]
    c = E * y
    return a, ev[k], c, sorted(ev)[:3]


if __name__ == '__main__':
    levels = [float(t) for t in sys.argv[1].split(',')] if len(sys.argv) > 1 else [3, 4, 5, 6, 7, 8]
    zs = [float(z) for z in dt.ZEROS]
    for x in levels:
        mp.mp.dps = int(7 * x + 50)
        J = int(math.ceil((2 * math.pi * x + 45) * math.log(x) / 2 / math.pi)) + 8
        t0 = time.time()
        a, lam, c, low3 = minimiser(mp.mpf(x), J)
        # |ĝ|² on a grid, its mass by band, the peak
        top = 2 * math.pi * x + 60
        grid = [0.25 * k for k in range(int(top / 0.25) + 1)]
        g2 = []
        for tau in grid:
            f = dt.Fvec(mp.mpf(tau), a, J)
            g2.append(float(sum(ci * fi for ci, fi in zip(c, f)) ** 2))
        tot = sum(g2)
        peak = grid[max(range(len(grid)), key=lambda i: g2[i])]
        cum, med = 0.0, None
        for tau, v in zip(grid, g2):
            cum += v
            if med is None and cum >= tot / 2:
                med = tau
        below = sum(v for tau, v in zip(grid, g2) if tau < 2 * math.pi * x) / tot
        # ĝ at the zeros below 2πx relative to its peak value: how well it steers round them
        ztest = [z for z in zs if z < 2 * math.pi * x + 10]
        gz = []
        for z in ztest:
            f = dt.Fvec(mp.mpf(z), a, J)
            gz.append(float(sum(ci * fi for ci, fi in zip(c, f)) ** 2))
        print(f'x {x:5.2f} 2pi x {2*math.pi*x:6.2f} J {J:3d} dps {mp.mp.dps}: lambda_PF {float(lam):.3e} (next {float(low3[1]):.2e}) '
              f'peak |g^|^2 at {peak:6.2f}, median {med:6.2f}, mass below 2pi x {below:.3f}; '
              f'|g^(gamma)|^2/peak at zeros: ' + ' '.join(f'{z:.1f}:{v/max(g2):.0e}' for z, v in zip(ztest, gz)) +
              f'  ({time.time()-t0:.0f}s)', flush=True)
