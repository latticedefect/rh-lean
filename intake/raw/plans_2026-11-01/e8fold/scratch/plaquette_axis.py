# Quick test (scratch, not a receipt): every E8 plaquette as an FCC [111] zone.
# Tom 2026-11-22: "defect gravity crushes along a miller plane causing colour confinement". Thesis ch.4: the face diagonals
# [110],[101],[011] meet pairwise at 60 deg, sum to 2[111], and project perpendicular to [111] to three directions at 120 deg (the
# A2 of the (111) plane, receipt 197); a quark is a Miller-plane defect with 1/3 winding. Here, for all 60480 E8 plaquettes
# {v, w, u} (roots pairwise +1): the axis n = v + w + u, its length, each root's component along it, and the transverse parts.
import numpy as np, itertools
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = np.zeros(8); v[i] = si; v[j] = sj; roots.append(v)
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0: roots.append(np.array(signs) / 2)
R = np.array(roots); Gm = np.round(R @ R.T).astype(int)
plq = [(a, b, c) for a in range(240) for b in np.nonzero(Gm[a] == 1)[0] if b > a for c in np.nonzero((Gm[a] == 1) & (Gm[b] == 1))[0] if c > b]
n2, axial, tcos, tnorm, tsum, axis_is_lattice = set(), set(), set(), set(), True, 0
for (a, b, c) in plq:
    v, w, u = R[a], R[b], R[c]; n = v + w + u
    n2.add(round(n @ n, 9))
    P = [x - (x @ n) / (n @ n) * n for x in (v, w, u)]
    axial.add(round((v @ n) / (n @ n), 9))
    tnorm.add(round(P[0] @ P[0], 9)); tcos.add(round((P[0] @ P[1]) / (P[0] @ P[0]), 9))
    tsum &= np.allclose(P[0] + P[1] + P[2], 0)
    axis_is_lattice += int(np.allclose(2 * n, np.round(2 * n)) and (np.round(2 * n).astype(int) % 2 == 0).all() or abs((n * 2) % 2 - 0).sum() < 1e-9)
print("plaquettes:", len(plq))
print("axis n = v + w + u: |n|^2 values", sorted(n2), "(12 = the FCC kissing number)")
print("each root's component along n, as a multiple of n:", sorted(axial))
print("transverse parts: |p|^2", sorted(tnorm), " cos between them", sorted(tcos), "(-1/2 = 120 deg)  sum to zero:", tsum)
# how many distinct axes, and how many plaquettes share each
axes = {}
for (a, b, c) in plq:
    k = tuple(np.round(2 * (R[a] + R[b] + R[c])).astype(int)); axes[k] = axes.get(k, 0) + 1
print("distinct axes:", len(axes), " plaquettes per axis:", sorted(set(axes.values())))
