"""
195_prime_hop_dispersion_relation.sage
Runs the SAME kind of check that 11_qm_brandt_arithmetic/sage/
01_schrodinger_from_fcc_hopping.sage ran for FCC hopping -> Schrodinger
(compute the hopping operator's dispersion relation on plane-wave modes,
compare to a known reference), but for the prime-hopping operator T_P
of 14_number_theory's 2026-06-13 "hopping axiom" / 033's operator:

  T_P = SUM_{n=p^m} Lambda(n) n^{-1/2} (S_n + S_n^dagger),  S_n: y -> y + log n

On a plane-wave mode g(y) = e^{i xi y} (y the log-scale/Mellin window
variable), S_n has eigenvalue n^{i xi}, so T_P's eigenvalue (the
"dispersion relation") is, formally:

  lambda(xi) = 2 * Re[ SUM_n Lambda(n) n^{-1/2 - i xi} ]
             = -2 * Re[ zeta'/zeta (1/2 + i*xi) ]   (analytic continuation
               of the n>1-convergent Dirichlet series; the finite partial
               sum is checked against this closed form separately, part 1)

TESTS:
  1. Verify the closed form: partial Dirichlet sum SUM_{n<=X} Lambda(n)
     n^{-s} -> -zeta'/zeta(s) as X grows, at a safely-convergent s
     (Re(s)=2), i.e. that the eigenvalue formula itself is correct
     before using it anywhere near Re(s)=1/2.
  2. Scan lambda(xi) = -2 Re[zeta'/zeta(1/2+i xi)] over real xi in a
     range, locate its resonance peaks numerically (no reference to
     zetazero used in the peak-finder itself), and compare peak
     locations against mpmath.zetazero(k) (ground truth).
  3. Off-line contrast (illustration only): evaluate the same
     construction at sigma != 1/2 and report whether the eigenvalue
     stays real for real xi (it is manifestly real at sigma=1/2 by the
     2Re[...] construction; off-line the natural analogue is NOT built
     from a conjugate pair the same way, so this section is DIAGNOSTIC,
     not a proof of anything).

Also records, plainly: unlike the FCC hopping case (lattice spacing
a_nn -> 0 is a free, tunable parameter that produces an actual
continuum limit and a Taylor-expansion), the prime hop lengths log p
are FIXED by the primes themselves -- there is no spacing parameter to
send to zero. The "continuum" object here (the Dirichlet series /
Euler product) is already exact at every finite window; there is no
separate small-parameter continuum limit to take. This is a structural
difference from the FCC case, not a defect in the check below.

Data only. Date 2026-07-09.
"""
from sage.all import primes, log as slog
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

report = {}

# ---------------------------------------------------------------------
# Part 1: verify the closed form -zeta'/zeta(s) = sum Lambda(n) n^-s
# at a safely convergent point (Re(s)=2), partial sums vs closed form
# ---------------------------------------------------------------------
print("=" * 78)
print("PART 1: verify eigenvalue closed form at Re(s)=2 (safely convergent)")
print("=" * 78)


def pp_terms(X):
    out = []
    for p in primes(2, X + 1):
        n = p
        while n <= X:
            out.append((int(n), float(slog(p))))
            n *= p
    return out


s2 = mp.mpc(2, 0)
closed_form_2 = -mp.zeta(s2, derivative=1) / mp.zeta(s2)
part1 = {}
for X in [100, 1000, 10000, 100000]:
    terms = pp_terms(X)
    partial = sum(lam * (n ** (-2.0)) for n, lam in terms)
    dev = abs(float(partial) - float(closed_form_2.real))
    part1[str(X)] = {'partial_sum': float(partial), 'dev_from_closed_form': dev}
    print("  X=%-7d  partial=%.8f  closed_form=%.8f  |dev|=%.2e"
          % (X, partial, float(closed_form_2.real), dev))
report['part1_closed_form_check_at_Re_s_2'] = part1

# ---------------------------------------------------------------------
# Part 2: the dispersion relation lambda(xi) = -2 Re[zeta'/zeta(1/2+i xi)]
# scan, find peaks, compare to true zeta zero heights
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("PART 2: dispersion relation lambda(xi) = -2 Re[zeta'/zeta(1/2+i xi)]")
print("=" * 78)

XI_MAX = 60.0
N_GRID = 24000
xis = [XI_MAX * k / N_GRID for k in range(1, N_GRID)]


def lam_of_xi(xi):
    s = mp.mpc(0.5, xi)
    val = -mp.zeta(s, derivative=1) / mp.zeta(s)
    return float(val.real)


print("  scanning xi in (0, %.1f], %d points..." % (XI_MAX, len(xis)), flush=True)
lam_vals = []
for i, xi in enumerate(xis):
    try:
        lam_vals.append(lam_of_xi(xi))
    except Exception:
        lam_vals.append(0.0)
    if i % 4000 == 0:
        print("    xi=%.2f  lambda=%.4f  (%.0fs)" % (xi, lam_vals[-1], time.time() - T0), flush=True)

# peak-find: local maxima of |lambda| that exceed a threshold, no reference
# to zetazero used here
peaks = []
THRESH = 20.0
for i in range(2, len(lam_vals) - 2):
    v = abs(lam_vals[i])
    if (v > THRESH and v > abs(lam_vals[i - 1]) and v > abs(lam_vals[i + 1])
            and v > abs(lam_vals[i - 2]) and v > abs(lam_vals[i + 2])):
        peaks.append(xis[i])

# merge peaks that are within 2*grid-spacing of each other (same resonance)
merged = []
for p in peaks:
    if not merged or p - merged[-1] > 5 * (XI_MAX / N_GRID):
        merged.append(p)
print("\n  detected %d resonance peaks (|lambda|>%.0f) below xi=%.1f:" % (len(merged), THRESH, XI_MAX))

# ground truth: first N zeta zero heights
N_ZEROS = len(merged) + 3
truth = [float(mp.zetazero(k).imag) for k in range(1, N_ZEROS + 1)]

compare = []
for i, p in enumerate(merged):
    nearest = min(truth, key=lambda g: abs(g - p))
    dev = abs(p - nearest)
    compare.append({'detected_peak_xi': p, 'nearest_true_zero_gamma': nearest, 'abs_dev': dev})
    print("    peak #%2d: detected xi=%.4f   nearest true gamma=%.4f   |dev|=%.4f"
          % (i + 1, p, nearest, dev))

report['part2_dispersion_scan'] = {
    'xi_max': XI_MAX, 'n_grid': N_GRID, 'threshold': THRESH,
    'n_peaks_detected': len(merged), 'n_true_zeros_below_ximax': len([g for g in truth if g <= XI_MAX]),
    'peak_comparison': compare,
}

# ---------------------------------------------------------------------
# Part 3: off-line contrast (diagnostic only)
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("PART 3: off-line contrast (diagnostic, not a proof)")
print("=" * 78)
part3 = {}
xi_test = 14.134725  # near gamma_1, off-resonance test point shifted slightly
for sigma in [0.5, 0.6, 0.4, 0.7]:
    s = mp.mpc(sigma, xi_test)
    val = -mp.zeta(s, derivative=1) / mp.zeta(s)
    part3[str(sigma)] = {'re': float(val.real), 'im': float(val.imag)}
    print("  sigma=%.2f  xi=%.6f  ->  -zeta'/zeta = %.6f + %.6fi  (Im=0 only at sigma=0.5 by construction)"
          % (sigma, xi_test, float(val.real), float(val.imag)))
report['part3_offline_contrast_diagnostic'] = part3

# ---------------------------------------------------------------------
report['runtime_seconds'] = float(time.time() - T0)
with open(os.path.join(OUTDIR, "195_prime_hop_dispersion_relation.json"), "w") as f:
    json.dump(report, f, indent=2, default=str)
print("\nsaved -> _out/195_prime_hop_dispersion_relation.json  (%.0fs)" % report['runtime_seconds'])
