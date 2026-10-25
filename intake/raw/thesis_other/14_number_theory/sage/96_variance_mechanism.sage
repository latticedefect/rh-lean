"""
96_variance_mechanism.sage
EXPERIMENT: Test the variance mechanism for zeta's dominance.

Hypothesis: log|L(f)| has ~2x the variance of log|zeta| on the critical
line because L(f) has degree-2 Euler factors (two roots per prime) while
zeta has degree-1 (one root). Higher variance → deeper troughs → smaller
|L(f)| at typical points including the Riemann zeros.

DATE: 2026-06-26
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" EXPERIMENT: VARIANCE OF log|EULER PRODUCT| ON CRITICAL LINE")
print("=" * 72)

BM = BrandtModule(167)

# Sample the critical line at many t values
t_values = np.linspace(1, 200, 2000)
P_max = 50

log_zeta_vals = []
log_cusp_vals = []

for t in t_values:
    log_z = 0.0
    log_c = 0.0

    for p in prime_range(2, P_max + 1):
        p_f = float(p)
        phase = t * float(log(RDF(p)))
        u_re = np.cos(phase) / np.sqrt(p_f)
        u_im = -np.sin(phase) / np.sqrt(p_f)

        # Zeta: one factor per prime
        zeta_sq = (1 - u_re)**2 + u_im**2
        log_z -= 0.5 * np.log(max(zeta_sq, 1e-30))

        # Cuspidal: two factors per prime (via the quadratic)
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

    log_zeta_vals.append(log_z)
    log_cusp_vals.append(log_c)

log_zeta_arr = np.array(log_zeta_vals)
log_cusp_arr = np.array(log_cusp_vals)

# ═══════════════════════════════════════════════════════════════════════
# §1 STATISTICS
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 STATISTICS OF log|PARTIAL EULER PRODUCT| (primes ≤ 50, 2000 samples)")
print("-" * 60)

print(f"  {'':>20s} {'log|zeta|':>14s} {'log|L(f)|':>14s} {'ratio':>10s}")
print("  " + "-" * 62)
print(f"  {'mean':>20s} {np.mean(log_zeta_arr):>14.4f} {np.mean(log_cusp_arr):>14.4f} {np.mean(log_cusp_arr)/np.mean(log_zeta_arr):>10.4f}")
print(f"  {'std':>20s} {np.std(log_zeta_arr):>14.4f} {np.std(log_cusp_arr):>14.4f} {np.std(log_cusp_arr)/np.std(log_zeta_arr):>10.4f}")
print(f"  {'variance':>20s} {np.var(log_zeta_arr):>14.4f} {np.var(log_cusp_arr):>14.4f} {np.var(log_cusp_arr)/np.var(log_zeta_arr):>10.4f}")
print(f"  {'min':>20s} {np.min(log_zeta_arr):>14.4f} {np.min(log_cusp_arr):>14.4f}")
print(f"  {'max':>20s} {np.max(log_zeta_arr):>14.4f} {np.max(log_cusp_arr):>14.4f}")
print(f"  {'median':>20s} {np.median(log_zeta_arr):>14.4f} {np.median(log_cusp_arr):>14.4f}")

# §2 HOW OFTEN DOES ZETA DOMINATE?
print("\n\n§2 DOMINANCE FREQUENCY")
print("-" * 60)

zeta_larger = np.sum(log_zeta_arr > log_cusp_arr)
total = len(log_zeta_arr)
print(f"  |zeta| > |L(f)| at {int(zeta_larger)}/{total} = {float(100*zeta_larger/total):.1f}% of sampled t values")

# §3 DOMINANCE AT SPECIFIC HEIGHTS
print("\n\n§3 DOMINANCE BY HEIGHT BAND")
print("-" * 60)

for t_lo, t_hi in [(1, 20), (20, 50), (50, 100), (100, 150), (150, 200)]:
    mask = (t_values >= t_lo) & (t_values < t_hi)
    z_band = log_zeta_arr[mask]
    c_band = log_cusp_arr[mask]
    dom = np.sum(z_band > c_band)
    tot = len(z_band)
    print(f"  t in [{t_lo:>3d}, {t_hi:>3d}): zeta dominates {dom}/{tot} = {100*dom/tot:.1f}%"
          f"  mean(log|z|-log|c|) = {np.mean(z_band - c_band):>8.4f}")

# §4 VARIANCE RATIO vs THEORETICAL PREDICTION
print("\n\n§4 VARIANCE RATIO")
print("-" * 60)

var_ratio = np.var(log_cusp_arr) / np.var(log_zeta_arr)
print(f"  Var(log|L(f)|) / Var(log|zeta|) = {var_ratio:.4f}")
print(f"  Theoretical prediction (degree ratio): 2.0")
print(f"  The cuspidal has {var_ratio:.2f}x the variance of zeta")
print(f"  If the degree-counting argument is right, this should be ~2")
