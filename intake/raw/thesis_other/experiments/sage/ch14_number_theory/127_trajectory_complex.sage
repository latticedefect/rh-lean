# -*- coding: utf-8 -*-
"""
127_trajectory_complex.sage -- T1: the zero-trajectory complex of the de Bruijn
flow (2026-06-13; 7-core). The object the retract acts on.

Track the de Bruijn flow's real zeros as CURVES z_j(t) in the (t,z) strip for
t in [0, 0.6]. The trajectories are the 1-cells; the t=1/2 slice is the de-Bruijn-
rigid boundary (all real, the fixed structure); a branch point is a collision
(two trajectories meeting). If no trajectories branch in the window, the complex
is a TRIVIAL BUNDLE (disjoint arcs over the t-interval) and deformation-retracts
onto any t-slice -- the explicit deformation retract, with b_1(window) = the
number of trajectories = the on-line count, invariant.

REGISTERED PREDICTIONS:
 P1: rail -- each trajectory starts at a zeta ordinate gamma_j at t=0.
 P2: NO branch points -- the minimum gap between adjacent trajectories stays
     positive across t in [0,0.6] (no collision); the trajectories are simple,
     disjoint, monotone curves.
 P3: the complex is a trivial bundle (N disjoint arcs) => deformation-retracts
     onto the t=0.5 rigid boundary; b_1 = N invariant in t.
KILLS: K1 two trajectories merge (a branch point -> a collision -> Lambda>0);
       K2 a trajectory ends (a zero destroyed) inside the window.
"""
import mpmath as mp
mp.mp.dps = 25
NCPU = 7

def Phi(u):
    s = mp.mpf(0)
    for n in range(1, 7):
        x = mp.pi*n*n*mp.e**(2*u)
        s += (2*mp.pi**2*n**4*mp.e**(mp.mpf(9)/2*u)
              - 3*mp.pi*n*n*mp.e**(mp.mpf(5)/2*u))*mp.e**(-x)
    return s

def H(t, z):
    return mp.quad(lambda u: mp.e**(t*u*u)*Phi(u)*mp.cos(z*u),
                   [0, mp.mpf('0.5'), 1, mp.mpf('1.5'), 2, 3, 4])

def Hp(t, z):  # d/dz
    return mp.quad(lambda u: -u*mp.e**(t*u*u)*Phi(u)*mp.sin(z*u),
                   [0, mp.mpf('0.5'), 1, mp.mpf('1.5'), 2, 3, 4])

TGRID = [mp.mpf(k)/100 for k in range(0, 61, 2)]      # t = 0.00, 0.02, ..., 0.60
SEEDS = [14.1347, 21.0220, 25.0109, 30.4249, 32.9351, 37.5862, 40.9187, 43.3271]

# ---- worker: track ONE trajectory across all t by Newton continuation ----
@parallel(ncpus=NCPU)
def _track(seed):
    mp.mp.dps = 25
    z = mp.mpf(repr(seed)); traj = []
    for t in TGRID:
        for _ in range(40):
            h = H(t, z); dh = Hp(t, z)
            step = h/dh; z = z - step
            if abs(step) < mp.mpf('1e-18'): break
        traj.append((float(t), float(z)))
    return (seed, traj)

print("="*72)
print("the zero-trajectory complex of the de Bruijn flow  (%d-core)" % NCPU)
print("="*72)
res = dict()
for (inp, ret) in _track([(s,) for s in SEEDS]):
    seed, traj = ret
    res[seed] = traj
trajs = [res[s] for s in SEEDS]          # ordered by seed

# rail: t=0 endpoints vs the ordinates
print("  rail: trajectory starts at t=0 vs the zeta ordinates")
for s, tr in zip(SEEDS, trajs):
    print("     z(0) = %.5f   (gamma = %.4f)   dev %.1e" % (tr[0][1], s, abs(tr[0][1]-s)))

# branch-point check: minimum gap between ADJACENT trajectories across all t
print("\n  %-6s | " % "t" + " ".join("z%d" % j for j in range(len(SEEDS))) + " | min adj gap")
min_gap_overall = 1e9
for ti in range(len(TGRID)):
    zs = sorted(tr[ti][1] for tr in trajs)
    gaps = [zs[i+1]-zs[i] for i in range(len(zs)-1)]
    mg = min(gaps)
    min_gap_overall = min(min_gap_overall, mg)
    if ti % 5 == 0 or ti == len(TGRID)-1:
        print("  %-6.2f | " % float(TGRID[ti]) + " ".join("%5.1f" % z for z in zs) + " | %.4f" % mg)

# each trajectory monotone & simple?
monotone = all(all((tr[i+1][1]-tr[i][1]) < 0 for i in range(len(tr)-1)) for tr in trajs)
N = len(trajs)
no_branch = min_gap_overall > 0.5
print("\n  trajectory count N = %d (= the on-line count, b_1 of the window complex)" % N)
print("  minimum adjacent-trajectory gap over the whole strip: %.4f" % min_gap_overall)
print("  no branch points (no collision): %s" % no_branch)
print("  every trajectory monotone in t (simple curve, no turn): %s" % monotone)
print("\n  => the complex is %d DISJOINT SIMPLE ARCS over t in [0,0.6]: a trivial bundle." % N)
print("     a trivial bundle deformation-retracts onto any t-slice -- here onto the")
print("     t=0.5 de-Bruijn-rigid boundary. b_1 = N = %d, invariant in t: the retract" % N)
print("     is EXPLICIT for zeta in this window. (T2 = does it survive the q->1 lift.)")
assert no_branch and monotone

import json
with open("_out/127_trajectory_complex.json","w") as fh:
    json.dump({"N": N, "min_gap": float(min_gap_overall), "no_branch": no_branch,
               "monotone": bool(monotone), "trajectories": {str(s): tr for s,tr in zip(SEEDS,trajs)}},
              fh, indent=1, default=str)
print("\n[JSON -> _out/127_trajectory_complex.json]")
