"""
196_prime_hop_imaginary_channel.sage
Follow-up to 195. 195 showed the pole of -zeta'/zeta at rho=1/2+i*gamma,
approached along real xi at fixed sigma=1/2, dumps its whole divergence
into Im[-zeta'/zeta(1/2+i xi)] and leaves Re[...] smooth (195's lambda(xi)
found 0 peaks; the sigma!=1/2 diagnostic showed the real blowup only
appears transverse to the line). So the companion "odd hop channel"

  mu(xi) = Im[ -zeta'/zeta(1/2 + i*xi) ]
         = -sum_n Lambda(n) n^{-1/2} sin(xi * log n)   (formally; via
           analytic continuation off the Re(s)>1 convergence region)

is the one that should show a sharp odd (sign-flipping) divergence
exactly at each zero height xi=gamma, the way a bare 1/(xi-gamma) does
near a simple pole crossed transversally in the imaginary direction.

Scan mu(xi), detect pole CROSSINGS (adjacent grid points of opposite
sign with large magnitude on both sides -- the signature of a simple
pole, not a smooth peak), and compare crossing locations against the
true zeta zero heights (mpmath.zetazero), blind (no zero heights used
in the crossing detector itself).
Data only. Date 2026-07-09.
"""
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

XI_MAX = 60.0
N_GRID = 60000  # finer than 195, since poles are sharp features
xis = [XI_MAX * k / N_GRID for k in range(1, N_GRID)]


def mu_of_xi(xi):
    s = mp.mpc(0.5, xi)
    val = -mp.zeta(s, derivative=1) / mp.zeta(s)
    return float(val.imag)


print("scanning mu(xi) = Im[-zeta'/zeta(1/2+i xi)] on (0, %.1f], %d points..."
      % (XI_MAX, len(xis)), flush=True)
mu_vals = []
for i, xi in enumerate(xis):
    try:
        mu_vals.append(mu_of_xi(xi))
    except Exception:
        mu_vals.append(0.0)
    if i % 10000 == 0:
        print("  xi=%.2f  mu=%.4f  (%.0fs)" % (xi, mu_vals[-1], time.time() - T0), flush=True)

# pole-crossing detector: adjacent points, opposite sign, both |mu| large
THRESH = 100.0
crossings = []
for i in range(len(mu_vals) - 1):
    a, b = mu_vals[i], mu_vals[i + 1]
    if a * b < 0 and abs(a) > THRESH and abs(b) > THRESH:
        # linear-in-1/mu interpolation for the crossing location (pole ~ 1/(xi-gamma))
        # 1/a and 1/b bracket 0 roughly linearly in xi near a simple pole
        inv_a, inv_b = 1.0 / a, 1.0 / b
        t = inv_a / (inv_a - inv_b)  # fraction of the way from xis[i] to xis[i+1]
        xi_cross = xis[i] + t * (xis[i + 1] - xis[i])
        crossings.append(xi_cross)

print("\ndetected %d pole crossings (|mu|>%.0f both sides, sign flip):" % (len(crossings), THRESH))

N_ZEROS = len(crossings) + 3
truth = [float(mp.zetazero(k).imag) for k in range(1, N_ZEROS + 1)]

compare = []
for i, xc in enumerate(crossings):
    nearest = min(truth, key=lambda g: abs(g - xc))
    dev = abs(xc - nearest)
    compare.append({'detected_crossing_xi': xc, 'nearest_true_zero_gamma': nearest, 'abs_dev': dev})
    print("  crossing #%2d: detected xi=%.6f   true gamma=%.6f   |dev|=%.2e"
          % (i + 1, xc, nearest, dev))

n_true_below = len([g for g in truth if g <= XI_MAX])
print("\ntrue zeros with gamma <= %.1f: %d ; crossings detected: %d"
      % (XI_MAX, n_true_below, len(crossings)))

report = {
    'xi_max': XI_MAX, 'n_grid': N_GRID, 'threshold': THRESH,
    'n_crossings_detected': len(crossings), 'n_true_zeros_below_ximax': n_true_below,
    'crossing_comparison': compare,
    'runtime_seconds': float(time.time() - T0),
}
with open(os.path.join(OUTDIR, "196_prime_hop_imaginary_channel.json"), "w") as f:
    json.dump(report, f, indent=2, default=str)
print("\nsaved -> _out/196_prime_hop_imaginary_channel.json  (%.0fs)" % report['runtime_seconds'])
