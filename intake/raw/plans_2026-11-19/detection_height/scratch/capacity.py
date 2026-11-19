"""Quick test (not a receipt): is a level-x window a channel of capacity log x/(2π)?

Tom, 2026-11-19: "like information compression", "test it" (NOTES.md: a window of level x steers round points of density up to
log x/(2π) per unit height; ζ's zeros have rate (1/2π) log(T/2π); the two meet at T = 2πx). If that is the law, it holds with no ζ
in it. Here: an evenly spaced set of points of density ρ (spacing 1/ρ, offset half a spacing) up to height 200 and the constant
density ρ above it, the windows of minimizer.py (cos⁴(πt/2a) cos(jπt/a), a = log x/2, even, no photon condition), and the minimum of
Σ_points 2ĝ(γ)² + tail over ‖g‖ = 1, at capacities C = log x/(2π) = c·ρ for c around 1. Prediction: of order one for c < 1 (the
points sample every window), falling to near zero for c > 1 (the window steers round them), the switch at c = 1, x = e^{2πρ}.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/capacity.py
"""
import math, sys, os, time
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import detect as dt
import minimizer as mz

H = 200


def lam_min(x, rho, J):
    a = mp.log(x) / 2
    A = mp.zeros(J, J)
    k = 0
    while True:
        g = (k + mp.mpf(1) / 2) / rho
        if g > H: break
        f = dt.Fvec(g, a, J)
        for i in range(J):
            fi = 2 * f[i]
            for j in range(i, J): A[i, j] += fi * f[j]
        k += 1
    xs, ws = dt.gl(120)
    for u, w in zip(xs, ws):
        tau = H / u; f = dt.Fvec(tau, a, J); c = 2 * w * rho * H / u ** 2
        for i in range(J):
            for j in range(i, J): A[i, j] += c * f[i] * f[j]
    for i in range(J):
        for j in range(i): A[i, j] = A[j, i]
    G = mz.gram(a, J)
    L = mp.cholesky(G); Li = mp.inverse(L)
    M = Li * A * Li.T; M = (M + M.T) / 2
    return min(mp.eigsy(M)[0])


if __name__ == "__main__":
  for rho in (0.3, 0.5, 0.8):
    out = []
    for c in (0.6, 0.8, 0.9, 1.0, 1.1, 1.25, 1.5, 2.0):
        x = math.exp(2 * math.pi * rho * c)
        mp.mp.dps = 60
        J = int(math.ceil(90 * math.log(x) / 2 / math.pi)) + 8
        t0 = time.time()
        lv = lam_min(mp.mpf(x), mp.mpf(rho), J)
        out.append(f'c {c:4.2f} (x {x:8.2f}, J {J}): {float(lv):.3e}')
        print(f'rho {rho}: ' + out[-1] + f'  ({time.time()-t0:.0f}s)', flush=True)
