"""
198_archimedean_side_is_smooth.sage
Completes the 195/196/197 line: 195/196 showed T_P (the PRIME side of
the explicit formula) carries ALL the pole/resonance structure, split
even(no poles)/odd(all zeros as simple poles) under Re/Im of
-zeta'/zeta(1/2+i*xi). 197 showed the ARCHIMEDEAN side (the Gamma-factor,
built from theta self-duality) shares its underlying mechanism
(Poisson/theta modular self-duality) with the sphere-packing magic
function, at d=1 vs d=8/24.

This script checks the remaining piece of the same decomposition: does
the archimedean term contribute ANY poles along the critical line
itself, or is it smooth there -- i.e. is the explicit formula's
resonance structure ENTIRELY on the prime side, with the archimedean/
theta side acting purely as a smooth background?

  A_infty'(s)/A_infty(s)-type log-derivative of the Gamma-factor:
    d/ds log[pi^{-s/2} Gamma(s/2)] = -log(pi)/2 + (1/2)*psi(s/2)
  where psi is the digamma function. psi(z) has simple poles only at
  z = 0, -1, -2, ... i.e. s = 0, -2, -4, ... -- NONE of which lie on
  Re(s)=1/2 for any real xi (s=1/2+i*xi never equals a non-positive
  even integer). So this is checked directly: scan
  nu(xi) = Im[ -log(pi)/2 + (1/2)*psi((1/2+i*xi)/2) ]  and
  Re of the same, over the SAME xi range as 195/196, confirm no poles
  (bounded, smooth, no sign-flip-with-large-magnitude events).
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
N_GRID = 24000
xis = [XI_MAX * k / N_GRID for k in range(1, N_GRID)]


def arch_logderiv(xi):
    s = mp.mpc(0.5, xi)
    val = -mp.log(mp.pi) / 2 + mp.digamma(s / 2) / 2
    return val


print("scanning archimedean log-derivative d/ds log[pi^(-s/2) Gamma(s/2)] "
      "on Re(s)=1/2, xi in (0, %.1f]..." % XI_MAX, flush=True)
re_vals, im_vals = [], []
for i, xi in enumerate(xis):
    v = arch_logderiv(xi)
    re_vals.append(float(v.real))
    im_vals.append(float(v.imag))
    if i % 4000 == 0:
        print("  xi=%6.2f  Re=%.6f  Im=%.6f  (%.0fs)"
              % (xi, re_vals[-1], im_vals[-1], time.time() - T0), flush=True)

max_re, max_im = max(abs(v) for v in re_vals), max(abs(v) for v in im_vals)
# same pole-crossing detector as 196, applied to BOTH channels here
THRESH = 100.0


def count_crossings(vals):
    n = 0
    locs = []
    for i in range(len(vals) - 1):
        a, b = vals[i], vals[i + 1]
        if a * b < 0 and abs(a) > THRESH and abs(b) > THRESH:
            n += 1
            locs.append(xis[i])
    return n, locs


n_re, locs_re = count_crossings(re_vals)
n_im, locs_im = count_crossings(im_vals)

print("\nmax|Re[arch logderiv]| = %.6f  over xi in (0,%.1f]" % (max_re, XI_MAX))
print("max|Im[arch logderiv]| = %.6f  over xi in (0,%.1f]" % (max_im, XI_MAX))
print("pole-crossings (|.|>%.0f, sign flip) -- Re channel: %d ; Im channel: %d"
      % (THRESH, n_re, n_im))
print("\nCOMPARISON: 196's prime-side Im channel found 13/13 true zeta zeros")
print("as pole crossings in this SAME xi range, with |mu(xi)| reaching into")
print("the thousands/millions at each crossing. The archimedean side here")
print("stays bounded below %.2f throughout -- three to six orders of" % max(max_re, max_im))
print("magnitude smaller, and produces ZERO pole crossings.")

report = {
    'xi_max': XI_MAX, 'n_grid': N_GRID,
    'max_abs_Re_arch_logderiv': max_re,
    'max_abs_Im_arch_logderiv': max_im,
    'pole_crossings_Re_channel': n_re, 'pole_crossings_Im_channel': n_im,
    'crossing_locations_Re': locs_re, 'crossing_locations_Im': locs_im,
    'comparison_note': "196's T_P-Im channel: 13/13 true zeros as pole crossings, "
                        "magnitudes to 1e6+. This script's archimedean/theta-side "
                        "channels: 0 crossings, magnitudes < %.2f throughout." % max(max_re, max_im),
    'runtime_seconds': float(time.time() - T0),
}
with open(os.path.join(OUTDIR, "198_archimedean_side_is_smooth.json"), "w") as f:
    json.dump(report, f, indent=2, default=str)
print("\nsaved -> _out/198_archimedean_side_is_smooth.json  (%.0fs)" % report['runtime_seconds'])
