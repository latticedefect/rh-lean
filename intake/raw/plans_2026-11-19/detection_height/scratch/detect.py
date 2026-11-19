"""Quick test (not a receipt): at which level does the window form first see an off-line zero?

Idea: a window of level x (support [-a, a], a = log x / 2) has Fourier transform of exponential type a, so it can be steered
around zeros only where their density (1/2π) log(T/2π) is below its capacity a/π = log x/(2π), that is below the height
T ≈ 2πx. So an off-line zero at height γ0 should first make a photon-free window negative at the level x ≈ γ0/(2π).

Model (the zero side of the explicit formula, the record's RH.EFBridge.weilForm_eq_onLine_add_offLine read on a model zero
set): ζ's zeros up to height H (PARI lfunzeros), the Riemann–von Mangoldt density (1/2π) log(τ/2π) above H, and one planted
quadruple ½ ± δ ± iγ0. For an even real window g with ĝ(z) = ∫ g(t) cos(z t) dt:
    Q(g) = 2 Σ_γ ĝ(γ)² + 2 ∫_H^∞ ĝ(τ)² (1/2π) log(τ/2π) dτ + 4 (C² − S²),   ĝ(γ0 − iδ) = C + iS,
on photon-free windows (ĝ(i/2) = 0). A negative direction exists iff D = 4 sᵀ A⁻¹ s > 1, A the positive part restricted to
photon-free windows, s the S-functional. Basis: cos⁴(πt/2a) cos(jπt/a), j < J (smooth, even, vanishing at ±a).
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/detect.py
"""
import math, sys, time
import mpmath as mp
import cypari2

P = cypari2.Pari(); P.allocatemem(2 * 10 ** 9)
H = 1500
ZEROS = [str(z) for z in P(f'lfunzeros(lfuncreate(1),{H})')]
W = (mp.mpf(3) / 8, mp.mpf(1) / 2, mp.mpf(1) / 8)


def Fvec(z, a, J):
    """F_j(z) = ∫_{-a}^{a} cos⁴(πt/2a) cos(jπt/a) cos(zt) dt, j < J."""
    def Sf(u):
        return a if u == 0 else mp.sin(u * a) / u
    K = [Sf(z - m * mp.pi / a) + Sf(z + m * mp.pi / a) for m in range(J + 3)]
    return [sum(W[k] * (K[j + k] + K[abs(j - k)]) / 2 for k in range(3)) for j in range(J)]


def build(x, J):
    a = mp.log(x) / 2
    A = mp.zeros(J, J)
    for g in ZEROS:
        f = Fvec(mp.mpf(g), a, J)
        for i in range(J):
            fi = 2 * f[i]
            for j in range(i, J):
                A[i, j] += fi * f[j]
    # smooth density above H: τ = H/u, u in (0, 1]
    nodes, weights = zip(*[(mp.mpf(n), mp.mpf(w)) for n, w in zip(*gl(120))])
    for u, w in zip(nodes, weights):
        tau = H / u
        rho = mp.log(tau / (2 * mp.pi)) / (2 * mp.pi)
        f = Fvec(tau, a, J)
        c = 2 * w * rho * H / u ** 2
        for i in range(J):
            for j in range(i, J):
                A[i, j] += c * f[i] * f[j]
    for i in range(J):
        for j in range(i):
            A[i, j] = A[j, i]
    p = Fvec(mp.mpc(0, 0.5), a, J)
    p = [mp.re(t) for t in p]
    return a, A, p


def gl(n):
    """Gauss-Legendre nodes and weights on (0, 1]."""
    xs, ws = [], []
    for k in range(1, n + 1):
        r = mp.cos(mp.pi * (k - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(100):
            p0, p1 = mp.mpf(1), r
            for m in range(2, n + 1):
                p0, p1 = p1, ((2 * m - 1) * r * p1 - (m - 1) * p0) / m
            dp = n * (r * p1 - p0) / (r * r - 1)
            dr = p1 / dp
            r -= dr
            if abs(dr) < mp.mpf(10) ** (-mp.mp.dps + 5):
                break
        xs.append((r + 1) / 2); ws.append(1 / ((1 - r * r) * dp * dp))
    return xs, ws


def detect(x, gamma0, delta, J):
    a, A, p = build(x, J)
    piv = max(range(J), key=lambda j: abs(p[j]))
    keep = [j for j in range(J) if j != piv]
    E = mp.zeros(J, J - 1)       # c = E y : photon-free
    for col, j in enumerate(keep):
        E[j, col] = 1
        E[piv, col] = -p[j] / p[piv]
    v = Fvec(mp.mpc(gamma0, -delta), a, J)
    cv = mp.matrix([mp.re(t) for t in v]); sv = mp.matrix([mp.im(t) for t in v])
    AP = E.T * A * E
    cP = E.T * cv; sP = E.T * sv
    AP = AP + 4 * cP * cP.T
    y = mp.lu_solve(AP, sP)
    D = 4 * (sP.T * y)[0]
    return D


if __name__ == '__main__':
    out = []
    cases = [(float(g), float(d)) for g, d in (a.split(':') for a in sys.argv[1].split(','))] if len(sys.argv) > 1 else \
        [(27.6, 0.3), (27.6, 0.05), (46.2, 0.3), (46.2, 0.05)]
    xs = [float(t) for t in sys.argv[2].split(',')] if len(sys.argv) > 2 else [2, 3, 4, 5, 6, 7, 8, 10, 12]
    for gamma0, delta in cases:
        for x in xs:
            mp.mp.dps = int(6 * x + 40)
            J = int(math.ceil((gamma0 + 40) * math.log(x) / 2 / math.pi)) + 6
            t0 = time.time()
            D = detect(mp.mpf(x), mp.mpf(gamma0), mp.mpf(delta), J)
            line = f'gamma0 {gamma0:7.2f} delta {delta:5.3f} x {x:6.2f} (2pi x = {2*math.pi*x:7.2f}) J {J:3d} dps {mp.mp.dps:3d}: ' \
                   f'log10 D = {float(mp.log10(D)) if D > 0 else float("nan"):9.3f}  {"NEGATIVE DIRECTION" if D > 1 else "positive"}  ({time.time()-t0:.0f}s)'
            print(line, flush=True); out.append(line)
