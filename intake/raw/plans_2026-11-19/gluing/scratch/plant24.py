"""Quick test (not a receipt): does the coin code mod 24 carry ζ's sign, or hide it?

Tom, 2026-11-19: "Yes, test it" (how the code mod 24 keeps ζ's own form from going negative). code24.py: the eight patterns
mod 24, each with its own memory, sum to a strongly positive form (9.8 … 16.7 at levels 3 … 12). Here, in detect.py's zero-side
model: ζ's zeros with one off-line pair planted (height γ0, offset δ), alone and together with the zeros of the other seven
real characters mod 24 (PARI lfunzeros of the Kronecker L-functions, conductors 4, 8, 8, 3, 12, 24, 24) and each one's density
(1/2π) log(qτ/2π) above the list; photon-free by ζ's pole moment. The first level at which a photon-free window sees the pair
(D > 1), for ζ alone and for the code.
Run (repo root): sage -python intake/raw/plans_2026-11-19/gluing/scratch/plant24.py [gamma0] [delta]
"""
import os, sys, math, time
import mpmath as mp
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'detection_height', 'scratch'))
import detect as dt
import cypari2
P = cypari2.Pari(); P.allocatemem(2 * 10 ** 9)
H = 600
LISTS = {1: [str(z) for z in P(f'lfunzeros(lfuncreate(1),{H})')]}
for d in (-4, 8, -8, -3, 12, -24, 24):
    LISTS[d] = [str(z) for z in P(f'lfunzeros(lfuncreate({d}),{H})')]
print('zeros below', H, ':', {d: len(v) for d, v in LISTS.items()}, flush=True)


def build(x, J, which):
    a = mp.log(x) / 2
    A = mp.zeros(J, J)
    xs, ws = dt.gl(120)
    for d in which:
        for g in LISTS[d]:
            f = dt.Fvec(mp.mpf(g), a, J)
            for i in range(J):
                fi = 2 * f[i]
                for j in range(i, J): A[i, j] += fi * f[j]
        q = abs(d)
        for u, w in zip(xs, ws):
            tau = H / u; rho = mp.log(q * tau / (2 * mp.pi)) / (2 * mp.pi); f = dt.Fvec(tau, a, J); c = 2 * w * rho * H / u ** 2
            for i in range(J):
                for j in range(i, J): A[i, j] += c * f[i] * f[j]
    for i in range(J):
        for j in range(i): A[i, j] = A[j, i]
    p = [mp.re(t) for t in dt.Fvec(mp.mpc(0, 0.5), a, J)]
    return a, A, p


def detect(x, g0, de, which):
    mp.mp.dps = int(6 * x + 40)
    J = int(math.ceil((g0 + 40) * math.log(x) / 2 / math.pi)) + 6
    a, A, p = build(mp.mpf(x), J, which)
    piv = max(range(J), key=lambda j: abs(p[j])); keep = [j for j in range(J) if j != piv]
    E = mp.zeros(J, J - 1)
    for col, j in enumerate(keep): E[j, col] = 1; E[piv, col] = -p[j] / p[piv]
    v = dt.Fvec(mp.mpc(g0, -de), a, J)
    cv = mp.matrix([mp.re(t) for t in v]); sv = mp.matrix([mp.im(t) for t in v])
    AP = E.T * A * E; cP = E.T * cv; sP = E.T * sv; AP = AP + 4 * cP * cP.T
    return 4 * (sP.T * mp.lu_solve(AP, sP))[0]


g0 = float(sys.argv[1]) if len(sys.argv) > 1 else 27.6
de = float(sys.argv[2]) if len(sys.argv) > 2 else 0.3
for x in (4, 5, 6, 8, 10, 12, 16):
    t0 = time.time()
    Dz = detect(x, g0, de, [1]); Dc = detect(x, g0, de, list(LISTS))
    print(f'gamma0 {g0} delta {de} x {x:3d} (2pi x {2*math.pi*x:6.1f}): zeta alone log10 D {float(mp.log10(Dz)):+8.3f} '
          f'{"SEES IT" if Dz > 1 else "blind"} | code mod 24 log10 D {float(mp.log10(Dc)):+8.3f} {"SEES IT" if Dc > 1 else "blind"}'
          f'  ({time.time()-t0:.0f}s)', flush=True)
