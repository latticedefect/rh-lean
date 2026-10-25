"""
300_debruijn_newman_zero_flow.sage  (2026-09-04)

Zeros of the de Bruijn–Newman flow
    H_t(x) = ∫_0^∞ e^{t u²} Φ(u) cos(x u) du,
    Φ(u)   = Σ_{n≥1} (2π² n⁴ e^{9u/2} − 3π n² e^{5u/2}) e^{−π n² e^{2u}}   (Pólya; even),
for t on a grid in [0, 1/2].  H_0 = ¼·Ξ with Ξ(x) = ξ(½ + i x).
Quadrature: the integrand is entire, even in u, and doubly-exponentially small beyond u ≈ 2.4, so the
trapezoid rule with N nodes on [0, U] (half weight at u = 0) is the full-line trapezoid of an entire
function: its error is the transform at frequency 2π/h ≈ 4800, i.e. zero to all digits; Φ(u_k) is
precomputed once, the t-dependence enters through the weights, the x-dependence through cos(x u_k).
Per t: the first N zeros x_1 < … < x_N by sign scan (step 0.1) + bisection; the gaps g_j = x_{j+1} − x_j;
the ratio vector r_j = g_j / g_{j+1}; the minimal gap; the zero count.  At t = 0 the zeros are compared
with mpmath.zetazero (fidelity).  The finite-difference velocity (x_j(δ) − x_j(0))/δ at δ = 0.01 is
compared with the 10-zero Calogero–Moser sum Σ_{k≠j} 2 x_j /(x_j² − x_k²) (tail-truncated).
Receipts: _out/300_debruijn_newman_zero_flow.{jsonl,json,stdout.txt}
"""
import json, os, time, sys
from mpmath import mp, mpf, cos, exp, pi, zetazero

mp.dps = 25
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)
JSONL = os.path.join(OUT, "300_debruijn_newman_zero_flow.jsonl")
JSON  = os.path.join(OUT, "300_debruijn_newman_zero_flow.json")
open(JSONL, "w").close()

NTERMS = 8
U_MAX  = mpf("2.6")
NNODES = 2000
h      = U_MAX / NNODES
T_GRID = [mpf(s) for s in ["0", "0.01", "0.05", "0.1", "0.2", "0.3", "0.5"]]
X_MAX  = mpf(52)
STEP   = mpf("0.1")
NZ     = 10

def Phi(u):
    e2u = exp(2*u)
    s = mpf(0)
    for n in range(1, NTERMS+1):
        n2 = n*n
        s += (2*pi**2*n2*n2*exp(mpf(9)*u/2) - 3*pi*n2*exp(mpf(5)*u/2)) * exp(-pi*n2*e2u)
    return s

U  = [h*k for k in range(NNODES+1)]
PH = [Phi(u) for u in U]
U2 = [u*u for u in U]
print("Phi(0) = %s   Phi(%s) = %s" % (PH[0], U_MAX, PH[-1]))

_W = {}
def weights(t):
    key = str(t)
    if key not in _W:
        w = [h*exp(t*U2[k])*PH[k] for k in range(NNODES+1)]
        w[0] = w[0]/2
        _W[key] = w
    return _W[key]

def H(t, x):
    w = weights(t)
    return sum(w[k]*cos(x*U[k]) for k in range(NNODES+1))

def zeros_of(t, nz=NZ):
    xs = []
    x = mpf("0.5"); hprev = H(t, x)
    while x < X_MAX and len(xs) < nz:
        xn = x + STEP; hn = H(t, xn)
        if hprev * hn < 0:
            a, b, fa, fb = x, xn, hprev, hn
            for _ in range(60):                       # bisection to ~1e-18
                m = (a+b)/2; fm = H(t, m)
                if fa*fm <= 0: b, fb = m, fm
                else: a, fa = m, fm
                if b - a < mpf(10)**(-18): break
            xs.append((a+b)/2)
        x, hprev = xn, hn
    return xs

def ratios(xs):
    g = [xs[j+1]-xs[j] for j in range(len(xs)-1)]
    r = [g[j]/g[j+1] for j in range(len(g)-1)]
    return g, r

t0 = time.time()
rows = []
zeta_ord = [zetazero(k).imag for k in range(1, NZ+1)]
print("zetazero γ_1..γ_%d: %s" % (NZ, [float(z) for z in zeta_ord]))
print("H_0(0) = %s   (¼·Ξ(0) = ¼·0.4971207781883 = 0.12428019454708)" % H(mpf(0), mpf(0)))

x_at_0 = None
for t in T_GRID:
    tt = time.time()
    xs = zeros_of(t)
    g, r = ratios(xs)
    row = {"t": float(t), "n_zeros_found": len(xs), "zeros": [float(v) for v in xs],
           "gaps": [float(v) for v in g], "ratios": [float(v) for v in r],
           "min_gap": float(min(g)) if g else None,
           "max_abs_dev_from_zetazero": (float(max(abs(xs[j]-zeta_ord[j]) for j in range(min(len(xs),NZ)))) if t == 0 else None),
           "elapsed_s": float(round(time.time()-tt, 1))}
    if t == 0: x_at_0 = xs
    rows.append(row)
    with open(JSONL, "a") as fh: fh.write(json.dumps(row) + "\n")
    print("t=%-5s n=%d  zeros=%s" % (t, len(xs), [round(float(v),4) for v in xs]))
    print("       gaps=%s" % [round(float(v),4) for v in g])
    print("       r=%s  min_gap=%.4f" % ([round(float(v),4) for v in r], float(min(g)) if g else float('nan')))
    sys.stdout.flush()

# Calogero–Moser check at t = 0 with δ = 0.01 (row index 1)
cm = []
if x_at_0 and len(rows) > 1 and rows[1]["t"] == 0.01:
    xd = rows[1]["zeros"]
    for j in range(min(5, len(x_at_0), len(xd))):
        xj = x_at_0[j]
        v_fd = (mpf(xd[j]) - xj) / mpf("0.01")
        v_cm = sum(2*xj/(xj*xj - x_at_0[k]*x_at_0[k]) for k in range(len(x_at_0)) if k != j)
        cm.append({"j": int(j+1), "v_fd": float(v_fd), "v_cm_10zeros": float(v_cm),
                   "ratio": float(v_fd/v_cm) if v_cm != 0 else None})
        print("CM j=%d  v_fd=%.5f  v_cm(10 zeros)=%.5f  ratio=%.3f" % (j+1, float(v_fd), float(v_cm), float(v_fd/v_cm)))

zeta_r = ratios(zeta_ord)[1]
summary = {"script": "300_debruijn_newman_zero_flow", "date": "2026-09-04", "dps": int(mp.dps), "quadrature": "trapezoid", "n_nodes": int(NNODES),
           "phi_terms": int(NTERMS), "u_max": float(U_MAX), "x_max": float(X_MAX), "scan_step": float(STEP),
           "t_grid": [float(t) for t in T_GRID], "zeta_ordinates": [float(z) for z in zeta_ord],
           "zeta_ratios": [float(v) for v in zeta_r], "rows": rows, "calogero_moser_t0": cm,
           "elapsed_s": float(round(time.time()-t0, 1))}
with open(JSON, "w") as fh: json.dump(summary, fh, indent=1)
print("ζ ratios r_1..r_4 =", [round(float(v),4) for v in zeta_r[:4]])
print("total %.1f s" % (time.time()-t0))
