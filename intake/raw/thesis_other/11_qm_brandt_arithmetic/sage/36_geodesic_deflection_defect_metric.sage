# =============================================================================
# 36_geodesic_deflection_defect_metric.sage
# Path C (GR field equations): the geodesic equation as light deflection on a
# close-packed lattice with a mass-defect optical metric.  A point defect sources
# phi(r) = -GM/r (the 1/r of script 06); the optical metric gives edge length
# |u-v|*(1 + 2|phi(midpoint)|) (index n = 1 + 2|phi|, the light-bending metric).
# Geodesics = shortest weighted paths (Dijkstra).  Two sweeps:
#   (1) fixed impact parameter b, increasing GM -> does the closest approach r_min
#       fall below b (geodesic bends toward the defect)?  [bending onset]
#   (2) fixed strong GM, increasing b -> deflection law.
# 2D triangular (FCC (111) close-packed) lattice.  DATE: 2026-06-30.
# =============================================================================

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import dijkstra

R = 34.0; r0 = 1.0
e1 = np.array([1.0, 0.0]); e2 = np.array([0.5, np.sqrt(3) / 2])
pts = []
for i in range(-40, 41):
    for j in range(-40, 41):
        p = i * e1 + j * e2
        if abs(p[0]) <= R and abs(p[1]) <= R * 0.7:
            pts.append(p)
pts = np.array(pts); Nn = len(pts)
idx = {(round(p[0], 4), round(p[1], 4)): k for k, p in enumerate(pts)}
neigh = [e1, -e1, e2, -e2, e1 - e2, e2 - e1]
# fixed edge list; weights recomputed per GM
elist = []
for k, p in enumerate(pts):
    for d in neigh:
        key = (round((p + d)[0], 4), round((p + d)[1], 4))
        if key in idx:
            elist.append((k, idx[key], np.linalg.norm(d), 0.5 * (2 * p + d)))


def build_W(GM):
    rows, cols, wts = [], [], []
    for (a, b, L, mid) in elist:
        r = np.hypot(mid[0], mid[1])
        rows.append(a); cols.append(b); wts.append(L * (1.0 + 2.0 * GM / max(r, r0)))
    return csr_matrix((wts, (rows, cols)), shape=(Nn, Nn))


def nearest(x, y):
    return int(np.argmin((pts[:, 0] - x) ** 2 + (pts[:, 1] - y) ** 2))


def geodesic(GM, b):
    Wm = build_W(GM)
    s = nearest(-R + 1, b); t = nearest(R - 1, b)
    _, pred = dijkstra(Wm, indices=s, return_predecessors=True)
    path = []; cur = t
    while cur != s and cur >= 0:
        path.append(cur); cur = pred[cur]
    path.append(s); P = pts[path[::-1]]
    rmin = float(np.hypot(P[:, 0], P[:, 1]).min())
    din = P[6] - P[0]; dout = P[-1] - P[-7]
    dtheta = float(np.arctan2(din[1], din[0]) - np.arctan2(dout[1], dout[0]))
    return rmin, dtheta


print("=" * 70)
print(" Path C: geodesic (light) deflection in a 1/r defect metric (lattice N=%d)" % Nn)
print("=" * 70)
print("\n (1) bending onset: fixed b=12, increasing defect strength GM")
print("   %5s | %8s %8s %10s" % ("GM", "r_min", "b-r_min", "dtheta"))
print("   " + "-" * 40)
for GM in [0.0, 0.5, 1.0, 2.0, 4.0, 8.0]:
    rmin, dth = geodesic(GM, 12.0)
    print("   %5.1f | %8.3f %8.3f %10.4f" % (GM, rmin, 12.0 - rmin, dth))

print("\n (2) deflection law: fixed strong GM=8, increasing impact parameter b")
print("   %5s | %8s %8s %10s | %10s" % ("b", "r_min", "b-r_min", "dtheta", "b*dtheta"))
print("   " + "-" * 52)
for b in [6.0, 9.0, 12.0, 16.0, 20.0]:
    rmin, dth = geodesic(8.0, b)
    print("   %5.0f | %8.3f %8.3f %10.4f | %10.4f" % (b, rmin, b - rmin, dth, b * dth))
print()
print("  Reading: if the geodesic bends toward the defect, r_min < b (b-r_min > 0) and")
print("  dtheta > 0, growing with GM; the lens law dtheta ~ 4GM/b makes b*dtheta roughly")
print("  constant. Weak fields may sit below the lattice resolution (lattice-snapped paths).")
print("=" * 70)
