"""
199_prime_hop_pole_residues.sage
Next step after 196: 196 detected WHERE T_P's odd/imaginary channel
mu(xi) = Im[-zeta'/zeta(1/2+i*xi)] has poles (13/13 true zero heights,
blind, to 1e-8). This script asks WHAT KIND of pole each one is.

Near a zero rho=1/2+i*gamma of order m, zeta'/zeta(s) ~ m/(s-rho), so
along s=1/2+i*xi (s-rho = i*(xi-gamma)):
  -zeta'/zeta(s) ~ -m/(i*(xi-gamma)) = i*m/(xi-gamma)
  mu(xi) = Im[-zeta'/zeta] ~ m/(xi-gamma)
so mu(xi)*(xi-gamma) -> m as xi -> gamma. Every zero ever computed is
simple (m=1); this extracts the residue m directly from mu(xi) at each
of 196's 13 crossings, independent of and not assuming that fact.

Method: for each crossing, evaluate mu(xi) at several points closely
spaced around gamma (using the true gamma from mpmath.zetazero here,
since 196 already established the crossing IS at gamma to 1e-8 -- this
script's new content is the residue, not the location), fit
mu(xi)*(xi-gamma) and extrapolate to xi->gamma from both sides.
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

with open(os.path.join(OUTDIR, "196_prime_hop_imaginary_channel.json")) as f:
    prior = json.load(f)

gammas = [c['nearest_true_zero_gamma'] for c in prior['crossing_comparison']]
print("residue extraction at %d zero heights (from 196's crossing list):" % len(gammas))


def mu(xi):
    s = mp.mpc(0.5, xi)
    return float((-mp.zeta(s, derivative=1) / mp.zeta(s)).imag)


results = []
for gamma in gammas:
    # sample mu(xi)*(xi-gamma) at several small offsets on EACH side,
    # extrapolate to offset -> 0 via a simple Richardson-style average
    offsets = [1e-3, 3e-4, 1e-4, 3e-5, 1e-5]
    left_est, right_est = [], []
    for d in offsets:
        xi_r = gamma + d
        xi_l = gamma - d
        left_est.append(mu(xi_l) * (xi_l - gamma))
        right_est.append(mu(xi_r) * (xi_r - gamma))
    res_left = left_est[-1]   # smallest offset = best estimate
    res_right = right_est[-1]
    res_avg = (res_left + res_right) / 2
    # convergence check: is the estimate stabilizing as offset shrinks?
    drift = abs(left_est[-1] - left_est[0])
    results.append({'gamma': gamma, 'residue_from_left': res_left,
                     'residue_from_right': res_right, 'residue_avg': res_avg,
                     'drift_over_offsets': drift,
                     'left_series': left_est, 'right_series': right_est})
    print("  gamma=%-10.4f  residue(left)=%.6f  residue(right)=%.6f  avg=%.6f  drift=%.2e"
          % (gamma, res_left, res_right, res_avg, drift))

devs = [abs(r['residue_avg'] - 1.0) for r in results]
print("\nresidue deviation from 1.0 (simple-pole prediction): max=%.2e  mean=%.2e"
      % (max(devs), sum(devs) / len(devs)))

report = {
    'n_poles_tested': len(results),
    'results': results,
    'max_dev_from_1': max(devs),
    'mean_dev_from_1': sum(devs) / len(devs),
    'runtime_seconds': float(time.time() - T0),
}
with open(os.path.join(OUTDIR, "199_prime_hop_pole_residues.json"), "w") as f:
    json.dump(report, f, indent=2, default=str)
print("\nsaved -> _out/199_prime_hop_pole_residues.json  (%.0fs)" % report['runtime_seconds'])
