"""V3: Delta(2,3,n) primitive classes with trace <= TM against the PSL2(Z) classes pushed through rho_n (R -> a = xy, L -> b = x y^{-1}).

usage: sage -python validate_v3.py DATADIR N [TM=40]
Reads DATADIR/classes_psl2z.csv (words) and DATADIR/../data_v3/classes_nN.csv (a T=60 run of triangle.py)."""
import sys, os, numpy as np
d = sys.argv[1]; n = int(sys.argv[2]); TM = float(sys.argv[3]) if len(sys.argv) > 3 else 40.0
v3dir = os.path.join(d, "..", "data_v3")
s = 2 * np.cos(np.pi / n); u = np.sqrt(s * s - 3) / 2
x = np.array([[0.0, -1.0], [1.0, 0.0]])
y = np.array([[0.5, s / 2 + u], [-s / 2 + u, 0.5]])
assert abs(np.linalg.det(y) - 1) < 1e-12 and abs(np.trace(y) - 1) < 1e-12 and abs(abs(np.trace(x @ y)) - s) < 1e-12
a = x @ y; b = x @ np.linalg.inv(y)
rho = []
for line in open(os.path.join(d, "classes_psl2z.csv")).read().split("\n")[1:]:
    if not line: continue
    t2, ell, wl, prim, w = line.split(",")
    if prim != "1": continue
    M = np.eye(2)
    for ch in w:
        M = M @ (a if ch == "R" else b)
    t = abs(np.trace(M))
    if t > 2 + 1e-9 and t <= TM:
        rho.append(t)
rho = np.sort(np.array(rho))
tri = []
for line in open(os.path.join(v3dir, f"classes_n{n}.csv")).read().split("\n")[1:]:
    if not line: continue
    t2, ell, orb, prim = line.split(",")
    if prim == "1" and float(t2) <= TM:
        tri.append(float(t2))
tri = np.sort(np.array(tri))
ok = len(rho) == len(tri) and np.allclose(rho, tri, rtol=1e-6, atol=0)
print(f"V3 n={n} TM={TM}: Delta primitive classes {len(tri)}, rho_n(PSL2Z words) {len(rho)}, max rel diff",
      (np.abs(rho - tri) / tri).max() if len(rho) == len(tri) else None, "PASS" if ok else "FAIL")
