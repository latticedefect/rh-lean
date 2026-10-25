# Quick scan: zeros of 1 + R(w) = P_D(w) / (D(N0) N0^-w) in Re w >= 3 (Dirichlet series truncated at NMAX).
import sys, os, math, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "forward_zeros"))
from fz_common import load, LEVELS
import numpy as np
p = int(sys.argv[1]); X1 = float(sys.argv[2]); T = float(sys.argv[3])
d = load(p, "eta"); D = d["D"]; nz = np.nonzero(D)[0]; n0 = nz[0]
lr = np.log(nz / n0); c = D[nz] / D[n0]
def F(w):
    w = np.atleast_1d(w)
    out = np.zeros(w.shape, complex)
    for k in range(0, len(w), 2000):
        out[k:k+2000] = np.exp(-np.outer(w[k:k+2000], lr)) @ c
    return out
def wind(x0, x1, y0, y1, h):
    def seg(a, b):
        m = max(2, int(math.ceil(abs(b - a) / h))); return [a + (b - a) * j / m for j in range(m)]
    path = [complex(x, y0) for x in seg(x0, x1)] + [complex(x1, y) for y in seg(y0, y1)] + \
           [complex(x, y1) for x in seg(x1, x0)] + [complex(x0, y) for y in seg(y1, y0)]
    path.append(path[0]); v = F(np.array(path)); st = np.angle(v[1:] / v[:-1])
    return np.sum(st) / 2 / math.pi, np.max(np.abs(st))
t0 = time.time()
print(p, "n0", n0, "tail bound at Re 3: sum_{n>NMAX} 2.1 sqrt(n) n^-3 / (|D(n0)| n0^-3) ~ %.1e" % (2.1 * 2 * len(D) ** -1.5 / (abs(D[n0]) * n0 ** -3.0)))
for (x0, x1) in [(3, 6), (6, 12), (12, 25), (25, 50), (50, 100), (100, X1)]:
    if x0 >= X1: break
    w, ms = wind(x0, min(x1, X1), 0.001, T, 0.01)
    print("  zeros of 1+R in [%g,%g] x (0,%g]: winding %.4f (max step %.2f)" % (x0, min(x1, X1), T, w, ms), flush=True)
xr = np.linspace(3, X1, 20001); vr = F(xr + 0j).real
print("  real-axis sign changes on [3,%g]:" % X1, int(np.sum(np.sign(vr[1:]) != np.sign(vr[:-1]))), " min 1+R on axis %.3g" % vr.min())
print("  %.1fs" % (time.time() - t0))
