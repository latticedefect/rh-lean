"""Quick test (not a receipt): does the level ladder step at the transitions of the cycles?

Tom, 2026-11-19: "its complex time why.. it converts complex to real.. and yeah its hiding, but you see it on the transitions of
the cycles". Each turn of the Kerr phase θ by π is one cycle; the rotating lattice s_n (θ = (n − 3/2)π) are the cycles' centres,
the Gram points g_n (θ = nπ) the transitions between cycles. The photon-free minimum λ(x) on a fine grid of levels, for the
rotating lattice and for ζ's zeros; the local slope d log λ/dx and where its jumps sit, against the heights 2πx of the centres
and the transitions.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/cycles.py [x0] [x1] [step]
"""
import math, sys, time
import mpmath as mp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import detect as dt
import minimizer as mz
import steer as st


def lam(x, zeros):
    dt.ZEROS[:] = zeros
    mp.mp.dps = int(7 * x + 50)
    J = int(math.ceil((2 * math.pi * x + 45) * math.log(x) / 2 / math.pi)) + 8
    return mz.minimiser(mp.mpf(x), J)[1]


if __name__ == '__main__':
    x0, x1, h = (float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])) if len(sys.argv) > 3 else (4.0, 8.0, 0.05)
    ZETA = list(dt.ZEROS); ROT = st.rotation_points()
    mp.mp.dps = 30
    gram = []
    n = 0
    t = mp.mpf(17.8)
    while t < 2 * mp.pi * x1 + 5:
        t = mp.findroot(lambda u: mp.siegeltheta(u) - n * mp.pi, t)
        gram.append(float(t)); n += 1; t = t + 2 * mp.pi / mp.log(t / (2 * mp.pi))
    rot = [float(mp.mpf(p)) for p in ROT if float(mp.mpf(p)) < 2 * math.pi * x1 + 5]
    zet = [float(mp.mpf(p)) for p in ZETA if float(mp.mpf(p)) < 2 * math.pi * x1 + 5]
    print('gram points g_n (theta = n pi): ' + ', '.join(f'{g:.3f}' for g in gram))
    print('lattice s_n (theta = (n - 3/2) pi): ' + ', '.join(f'{g:.3f}' for g in rot))
    print('zeta zeros: ' + ', '.join(f'{g:.3f}' for g in zet), flush=True)
    xs = [x0 + h * k for k in range(int(round((x1 - x0) / h)) + 1)]
    L = {'rotation': [], 'zeta': []}
    for x in xs:
        t0 = time.time()
        L['rotation'].append(float(mp.log(lam(x, ROT))))
        L['zeta'].append(float(mp.log(lam(x, ZETA))))
        print(f'x {x:6.3f} 2pi x {2*math.pi*x:7.3f}: log lambda rotation {L["rotation"][-1]:10.4f}  zeta {L["zeta"][-1]:10.4f}  ({time.time()-t0:.0f}s)', flush=True)
    for name in ('rotation', 'zeta'):
        sl = [(L[name][i + 1] - L[name][i]) / h for i in range(len(xs) - 1)]
        print(f'{name}: slope d log lambda / dx at midpoints (2pi x): ' +
              '  '.join(f'{2*math.pi*(xs[i]+h/2):.2f}:{sl[i]:.2f}' for i in range(len(sl))), flush=True)
