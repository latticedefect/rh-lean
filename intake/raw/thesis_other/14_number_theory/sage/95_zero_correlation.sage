"""
95_zero_correlation.sage
EXPERIMENT: Do the cuspidal L-function zeros at level 167 correlate
with the Riemann zeros? Is that WHY |zeta| > |L(f)| at the zeta zeros?

If L(f) has zeros NEAR the Riemann zeros, then |L(f,1/2+ig)| is small
at ζ-zeros — explaining the dominance. If the zeros DON'T correlate,
the dominance needs a different explanation.

DATE: 2026-06-26
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" EXPERIMENT: CUSPIDAL vs RIEMANN ZERO CORRELATION")
print("=" * 72)

# Riemann zeros
riemann_zeros = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062,
                 37.586178, 40.918719, 43.327073, 48.005151, 49.773832]

# ═══════════════════════════════════════════════════════════════════════
# §1 COMPUTE CUSPIDAL L-FUNCTION ZEROS AT LEVEL 167
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 CUSPIDAL L-FUNCTION ZEROS AT LEVEL 167")
print("-" * 60)

# Get the newforms at level 167
N = Newforms(167, names='a')

print(f"  Number of newform orbits: {len(N)}")
for i, f in enumerate(N):
    print(f"  Orbit {i}: coefficient field degree = {f.base_ring().degree()}, "
          f"a_2 = {f[2]}")

# Compute zeros of each newform's L-function
print(f"\n  Computing L-function zeros for each orbit...")
print()

all_cusp_zeros = []

for i, f in enumerate(N):
    try:
        L = f.lseries()
        # Get zeros up to height 60
        zeros_f = L.zeros(10)  # first 10 zeros
        all_cusp_zeros.extend([(float(z), i) for z in zeros_f])
        print(f"  Orbit {i} (a_2 = {f[2]}):")
        print(f"    First zeros: {[f'{float(z):.4f}' for z in zeros_f[:8]]}")
    except Exception as e:
        print(f"  Orbit {i}: could not compute zeros ({e})")

# ═══════════════════════════════════════════════════════════════════════
# §2 NEAREST-NEIGHBOR DISTANCES: CUSPIDAL ZEROS vs RIEMANN ZEROS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 NEAREST CUSPIDAL ZERO TO EACH RIEMANN ZERO")
print("-" * 60)

if all_cusp_zeros:
    cusp_z_vals = sorted(set([z for z, _ in all_cusp_zeros]))

    print(f"  {'Riemann zero':>14s} {'nearest cusp':>14s} {'distance':>10s} {'orbit':>6s}")
    print("  " + "-" * 48)

    distances = []
    for rz in riemann_zeros:
        min_dist = float('inf')
        min_cz = 0
        min_orbit = -1
        for cz, orb in all_cusp_zeros:
            d = abs(rz - cz)
            if d < min_dist:
                min_dist = d
                min_cz = cz
                min_orbit = orb
        distances.append(min_dist)
        print(f"  {rz:>14.6f} {min_cz:>14.6f} {min_dist:>10.4f} {min_orbit:>6d}")

    print(f"\n  Mean nearest distance: {np.mean(distances):.4f}")
    print(f"  Min nearest distance:  {min(distances):.4f}")
    print(f"  Max nearest distance:  {max(distances):.4f}")

    # Compare with expected spacing if zeros were independent
    # Average Riemann zero spacing near height T: 2π/log(T/2π)
    # At T ~ 30: spacing ~ 2π/log(30/6.28) ~ 4.0
    avg_riemann_spacing = 2*np.pi/np.log(30/(2*np.pi))
    print(f"\n  Expected Riemann zero spacing at T~30: {avg_riemann_spacing:.2f}")
    print(f"  If independent, expected nearest distance: ~{avg_riemann_spacing/2:.2f}")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE |L(f)| VALUES AT RIEMANN ZEROS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 |L(f, 1/2+ig)| AT RIEMANN ZEROS")
print("-" * 60)

for i, f in enumerate(N[:3]):  # first 3 orbits
    try:
        L = f.lseries()
        print(f"\n  Orbit {i} (a_2 = {f[2]}):")
        print(f"  {'gamma':>10s} {'|L(1/2+ig)|':>14s} {'near cusp zero?':>16s}")
        print("  " + "-" * 44)

        for rz in riemann_zeros[:6]:
            try:
                val = L(0.5 + rz*I)
                mod = abs(val)

                # Check if there's a cuspidal zero nearby
                near = "yes" if any(abs(rz - z) < 2.0 for z, orb in all_cusp_zeros if orb == i) else "no"
                print(f"  {rz:>10.4f} {mod:>14.6f} {near:>16s}")
            except:
                print(f"  {rz:>10.4f} {'error':>14s}")
    except Exception as e:
        print(f"  Orbit {i}: error ({e})")

# ═══════════════════════════════════════════════════════════════════════
# §4 |zeta(1/2+ig)| AT THE RIEMANN ZEROS (PARTIAL EULER PRODUCT)
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 PARTIAL |zeta| AND |L(f)| AT RIEMANN ZEROS")
print("-" * 60)

# Compare the PARTIAL Euler products (primes ≤ P) at the Riemann zeros
BM = BrandtModule(167)

for P_max in [20, 50, 97]:
    print(f"\n  Primes ≤ {P_max}:")
    print(f"  {'gamma':>10s} {'log|zeta_P|':>14s} {'log|L(f)_P|':>14s} {'zeta > L?':>10s}")
    print("  " + "-" * 52)

    for rz in riemann_zeros[:6]:
        t = rz
        log_z = 0.0
        log_c = 0.0

        for p in prime_range(2, P_max + 1):
            p_f = float(p)
            phase = t * float(log(RDF(p)))
            u_re = np.cos(phase) / np.sqrt(p_f)
            u_im = -np.sin(phase) / np.sqrt(p_f)

            # Zeta factor
            zeta_sq = (1 - u_re)**2 + u_im**2
            log_z -= 0.5 * np.log(zeta_sq)

            # Cuspidal factor
            try:
                T_p = BM.hecke_matrix(int(p))
                T_p_mat = matrix(ZZ, 15, 15, lambda i,j: T_p[i,j])
                evs_p = sorted(T_p_mat.change_ring(RDF).eigenvalues(), reverse=True)
                a_p = float(evs_p[1])
            except:
                a_p = 0.0

            u2_re = u_re**2 - u_im**2
            u2_im = 2*u_re*u_im
            re_P = 1 - a_p*u_re + p_f*u2_re
            im_P = -a_p*u_im + p_f*u2_im
            cusp_sq = re_P**2 + im_P**2
            if cusp_sq > 1e-30:
                log_c -= 0.5 * np.log(cusp_sq)

        dominant = "YES" if log_z > log_c else "no"
        print(f"  {rz:>10.4f} {log_z:>14.4f} {log_c:>14.4f} {dominant:>10s}")
