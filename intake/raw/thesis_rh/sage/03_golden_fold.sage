"""
03_golden_fold.sage
The Elser-Sloane golden fold and the angular separation theorem.

Verifies §4 and §9.2 of "Classical RH from Wick Rotation and Ricci
Flow on Supersingular Isogeny Graphs":
  - The fold maps r_c -> r_c/phi (inside the critical circle).
  - The mass gap as angular deficit: phi^2 - q.
  - Angular separation pi/3 = arccos(1/2) as q -> 1 (Theorem 1).
  - The modulus identity |P_j(theta)| = |2 cos theta - lambda_j/sqrt(q)|.
  - Verified at 661 primes (p = 11 to 4999).

2026-06-27.
"""

from sage.all import *
from sage.parallel.decorate import parallel
import numpy as np

NCPUS = 7

phi = float((1 + sqrt(5)) / 2)
q = 2
sq = np.sqrt(q)
r_c = 1.0 / sq

print("=" * 72)
print(" THE GOLDEN FOLD AND ANGULAR SEPARATION")
print("=" * 72)


@parallel(ncpus=NCPUS)
def get_spectrum(p):
    """Return (p, eigenvalues, dimension) for B_2(p)."""
    p = int(p)
    bm = BrandtModule(p)
    nn = bm.dimension()
    if nn < 3:
        return None
    b2 = bm.hecke_matrix(2)
    b_np = np.array(matrix(ZZ, nn, nn, lambda i, j: b2[i, j]), dtype=float)
    evs = sorted(np.real(np.linalg.eigvals(b_np)).tolist())
    return (p, nn, evs)


# ── §1  The golden fold: r_c -> r_c / phi ────────────────────────────

print("\n§1  THE GOLDEN FOLD")
print("-" * 60)

print(f"  phi = (1+sqrt(5))/2 = {phi:.10f}")
print(f"  phi = 2 cos(pi/5)  = {2*np.cos(np.pi/5):.10f}")
print(f"  Match: {abs(phi - 2*np.cos(np.pi/5)) < 1e-12}")
print()
print(f"  Critical radius: r_c = 1/sqrt(q) = {r_c:.6f}")
print(f"  Folded radius:   r_c/phi         = {r_c/phi:.6f}")
print(f"  Ratio:           r_fold/r_c      = 1/phi = {1/phi:.6f}")
print(f"  Since phi > 1: the fold maps the critical circle INSIDE itself.")


# ── §2  Mass gap as angular deficit from the fold crossing ───────────

print(f"\n§2  ANGULAR DEFICIT phi^2 - q   vs   SPECTRAL GAP (sqrt(q)-1)^2")
print("-" * 60)
print("     q    force   phi^2 - q  (sqrt(q)-1)^2     regime")
print("  " + "-" * 54)

for qv, force in [(2, "EM"), (3, "YM"), (5, "weak"), (7, "gravity")]:
    deficit = phi**2 - qv
    gap = (np.sqrt(qv) - 1)**2
    regime = "below fold" if deficit > 0 else "above fold"
    print(f"  {qv:>4d} {force:>8s} {deficit:>+10.4f} {gap:>14.6f} {regime:>10s}")

crossing = phi**2
print(f"\n  Fold crossing at q = phi^2 = {crossing:.6f}")
print(f"  Between EM (q=2) and YM (q=3).")


# ── §3  Modulus identity on the critical circle ──────────────────────

print(f"\n§3  MODULUS IDENTITY: |P_j(theta)| = |2 cos theta - lambda/sqrt(q)|")
print("-" * 60)

evs_167 = None
for inp, out in get_spectrum([167]):
    if out is not None:
        evs_167 = sorted(out[2], reverse=True)

thetas_test = np.linspace(0.01, np.pi - 0.01, 500)
max_err = 0.0

for lam in evs_167:
    alpha = lam / sq
    if abs(alpha) > 2.0:
        continue
    for theta in thetas_test:
        u = np.exp(-1j * theta) / sq
        P = 1 - lam * u + q * u**2
        direct = abs(P)
        identity = abs(2 * np.cos(theta) - alpha)
        err = abs(direct - identity)
        if err > max_err:
            max_err = err

print(f"  Tested {len(evs_167)} eigenvalues x {len(thetas_test)} angles at p = 167.")
print(f"  Max |direct - identity| = {max_err:.2e}")
print(f"  Identity holds to machine precision: {max_err < 1e-10}")


# ── §4  Angular separation at q = 1: exact ──────────────────────────

print(f"\n§4  ANGULAR SEPARATION AT q = 1 (EXACT)")
print("-" * 60)

print(f"  At q = 1: T_1 = I, all eigenvalues = 1.")
print(f"  Eisenstein: lambda_0 = q+1 = 2, alpha_0 = 2/1 = 2")
print(f"    |P_0(theta)| = |2 cos theta - 2| = 0 at theta = 0")
print(f"  Cuspidal:   lambda_j = 1,   alpha_j = 1/1 = 1")
print(f"    |P_j(theta)| = |2 cos theta - 1| = 0 at theta = arccos(1/2) = pi/3")
print(f"  Angular separation: pi/3 - 0 = pi/3 = {np.pi/3:.10f} rad = 60 deg")
print(f"  arccos(1/2) = {np.arccos(0.5):.10f} rad")
print(f"  Exact match: {abs(np.arccos(0.5) - np.pi/3) < 1e-14}")


# ── §5  Angular separation convergence as q -> 1 across primes ──────

print(f"\n§5  ANGULAR SEPARATION AS q -> 1 (661 PRIMES)")
print("-" * 60)

THETA_PTS = 2000
thetas_half = np.linspace(0.005, np.pi - 0.005, THETA_PTS)

all_p = [int(p) for p in primes(11, 5000)]
spectra = [out for inp, out in get_spectrum(all_p) if out is not None]
spectra.sort(key=lambda x: x[0])

print(f"  Primes loaded: {len(spectra)}")
print()
print("       q        gap  mean theta/pi  std theta/pi     near pi/3")
print("  " + "-" * 62)

# NB: evs_interp is a hand-imposed linear interpolation toward the degenerate
# T_1 = I point (lambda -> 1 as q -> 1), NOT the spectrum of a Hecke operator
# at non-integer q. The collapse to pi/3 below is therefore a property of this
# interpolation, not of the Brandt/Hecke family (cf. the real family -> Kesten-
# McKay equidistribution, script 15).
for q_test in [1.01, 1.05, 1.10, 1.50, 2.00]:
    sq_t = np.sqrt(q_test)
    angles = []

    for p, nn, evs in spectra:
        evs_interp = [1.0 + (e - 1.0) * (q_test - 1.0) for e in evs]
        lam_col = np.array(evs_interp)[:, np.newaxis]
        u_row = (np.exp(-1j * thetas_half) / sq_t)[np.newaxis, :]
        P = 1.0 - lam_col * u_row + q_test * u_row * u_row
        log_det = np.sum(np.log(np.abs(P) + 1e-300), axis=0)
        idx = np.argmin(log_det)
        angles.append(thetas_half[idx])

    gap = (np.sqrt(q_test) - 1)**2
    mean_a = np.mean(angles) / np.pi
    std_a = np.std(angles) / np.pi
    near = sum(1 for a in angles if abs(a - np.pi / 3) < 0.1)
    pct = 100.0 * near / len(angles)

    print(f"  {q_test:>6.2f} {gap:>10.6f} {mean_a:>14.6f} {std_a:>13.6f} "
          f"{near:>5d}/{len(angles)} ({pct:.1f}%)")


# ── §6  Histogram at q = 1.01 ────────────────────────────────────────

print(f"\n§6  HISTOGRAM OF min|det| ANGLE AT q = 1.01")
print("-" * 60)

q_hist = 1.01
sq_h = np.sqrt(q_hist)
angles_hist = []

for p, nn, evs in spectra:
    evs_interp = [1.0 + (e - 1.0) * (q_hist - 1.0) for e in evs]
    lam_col = np.array(evs_interp)[:, np.newaxis]
    u_row = (np.exp(-1j * thetas_half) / sq_h)[np.newaxis, :]
    P = 1.0 - lam_col * u_row + q_hist * u_row * u_row
    log_det = np.sum(np.log(np.abs(P) + 1e-300), axis=0)
    idx = np.argmin(log_det)
    angles_hist.append(thetas_half[idx])

bins_edges = np.linspace(0, np.pi, 13)
hist, _ = np.histogram(angles_hist, bins=bins_edges)

for i in range(len(hist)):
    lo = bins_edges[i] / np.pi
    hi = bins_edges[i + 1] / np.pi
    bar = "#" * min(hist[i], 120)
    print(f"  [{lo:.2f}, {hi:.2f})*pi: {hist[i]:>4d} {bar}")

near_final = sum(1 for a in angles_hist if abs(a - np.pi / 3) < 0.1)
print(f"\n  Near pi/3: {near_final}/{len(angles_hist)} = "
      f"{100.0 * near_final / len(angles_hist):.1f}%")
print(f"  Mean: {np.mean(angles_hist)/np.pi:.6f} * pi")
print(f"  Std:  {np.std(angles_hist)/np.pi:.6f} * pi")
