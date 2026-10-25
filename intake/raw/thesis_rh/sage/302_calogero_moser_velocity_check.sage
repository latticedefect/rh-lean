"""
302_calogero_moser_velocity_check.sage  (2026-09-04; registered 2026-09-04ak)

Velocities of the first zeros of the de Bruijn–Newman flow H_t(x) = ∫_0^∞ e^{tu²}Φ(u)cos(xu)du at t = 0
(finite differences with δ = 0.005 and 0.01, 300's trapezoid quadrature recomputed here) against the
Calogero–Moser law  ẋ_j = H''/H'|_{x_j} = Σ_{k≠j} 4 x_j / (x_j² − x_k²)  summed over ζ's zeros γ_k
(mpmath.zetazero, k ≤ N, N ∈ {10, 100, 300, 1000}) plus the density tail −4x_j ∫_{γ_N}^∞ (log(x/2π)/2π) dx/x².
Numbers only.  Receipt: _out/302_calogero_moser_velocity_check.{json,stdout.txt}
"""
import json, os, time
from mpmath import mp, mpf, cos, exp, pi, zetazero, log, quad

mp.dps = 25
NTERMS = 8; U_MAX = mpf("2.6"); NNODES = 2000; h = U_MAX/NNODES
X_MAX = mpf(52); STEP = mpf("0.1"); NZ = 10

def Phi(u):
    e2u = exp(2*u); s = mpf(0)
    for n in range(1, NTERMS+1):
        n2 = n*n
        s += (2*pi**2*n2*n2*exp(mpf(9)*u/2) - 3*pi*n2*exp(mpf(5)*u/2)) * exp(-pi*n2*e2u)
    return s
U = [h*k for k in range(NNODES+1)]; PH = [Phi(u) for u in U]; U2 = [u*u for u in U]
_W = {}
def weights(t):
    key = str(t)
    if key not in _W:
        w = [h*exp(t*U2[k])*PH[k] for k in range(NNODES+1)]; w[0] = w[0]/2; _W[key] = w
    return _W[key]
def H(t, x):
    w = weights(t); return sum(w[k]*cos(x*U[k]) for k in range(NNODES+1))
def zeros_of(t, nz=NZ):
    xs = []; x = mpf("0.5"); hp = H(t, x)
    while x < X_MAX and len(xs) < nz:
        xn = x + STEP; hn = H(t, xn)
        if hp*hn < 0:
            a, b, fa, fb = x, xn, hp, hn
            for _ in range(60):
                m = (a+b)/2; fm = H(t, m)
                if fa*fm <= 0: b, fb = m, fm
                else: a, fa = m, fm
                if b - a < mpf(10)**(-18): break
            xs.append((a+b)/2)
        x, hp = xn, hn
    return xs

t0 = time.time()
x0 = zeros_of(mpf(0)); xa = zeros_of(mpf("0.005")); xb = zeros_of(mpf("0.01"))
print("t=0 zeros:", [float(v) for v in x0])
NMAX = 1000
mp.dps = 15
gam = [zetazero(k).imag for k in range(1, NMAX+1)]
mp.dps = 25
print("zetazero(1000) = %s  (%.1f s)" % (gam[-1], time.time()-t0))
def density_tail(xj, gN):
    f = lambda x: (log(x/(2*pi))/(2*pi))/(x*x)
    return -4*xj*quad(f, [gN, 10*gN, 100*gN, mpf(10)**8])
rows = []
for j in range(min(5, len(x0))):
    xj = x0[j]
    v5 = (xa[j]-xj)/mpf("0.005"); v10 = (xb[j]-xj)/mpf("0.01")
    row = {"j": int(j+1), "x_j": float(xj), "v_fd_005": float(v5), "v_fd_010": float(v10),
           "fd_agreement": float(abs(v5-v10)/abs(v5))}
    for N in (10, 100, 300, 1000):
        vcm = sum(4*xj/(xj*xj - gam[k]*gam[k]) for k in range(N) if k != j)
        tail = density_tail(xj, gam[N-1])
        row["v_cm_N%d" % N] = float(vcm); row["tail_N%d" % N] = float(tail)
        row["ratio_N%d" % N] = float(v5/(vcm+tail))
    rows.append(row)
    print("j=%d x=%.4f  v_fd(δ=.005)=%.5f v_fd(.01)=%.5f  | N=10: cm=%.4f tail=%.4f ratio=%.3f | N=100: %.4f %.4f %.3f | N=300: %.4f %.4f %.3f | N=1000: %.4f %.4f ratio=%.3f" %
          (j+1, float(xj), float(v5), float(v10), row["v_cm_N10"], row["tail_N10"], row["ratio_N10"],
           row["v_cm_N100"], row["tail_N100"], row["ratio_N100"], row["v_cm_N300"], row["tail_N300"], row["ratio_N300"],
           row["v_cm_N1000"], row["tail_N1000"], row["ratio_N1000"]))
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
json.dump({"script": "302_calogero_moser_velocity_check", "date": "2026-09-04", "rows": rows,
           "zeros_t0": [float(v) for v in x0], "zeros_t0005": [float(v) for v in xa], "zeros_t001": [float(v) for v in xb],
           "elapsed_s": float(time.time()-t0)}, open(os.path.join(out, "302_calogero_moser_velocity_check.json"), "w"), indent=1)
print("total %.1f s" % (time.time()-t0))
