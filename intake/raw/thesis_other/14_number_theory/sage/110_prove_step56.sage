"""
110_prove_step56.sage
Attempt to close steps 5-6: the Euler product inherits the angular structure.

The argument:
1. The Weil form W(f) at window lambda decomposes as boundary - primes - arch
2. The Schur complement S of the pole 2x2 (Eisenstein sector) measures
   the residual positivity after the cuspidal sector refunds
3. The cuspidal refund concentrates at angle pi/3 (Theorem 1)
4. The boundary (Eisenstein) is at angle 0
5. The refund and boundary are angularly separated by pi/3
6. Therefore the refund cannot cancel the boundary's positivity
7. Therefore S >= 0 => W >= 0 => RH

Test this by computing the ANGULAR DECOMPOSITION of the Schur complement
at level 167 and checking that the cuspidal contribution is concentrated
at pi/3 while the Eisenstein is at 0.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" STEP 5-6: ANGULAR DECOMPOSITION OF THE WEIL FORM")
print("=" * 72)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
n = 15
B = np.array(matrix(ZZ, n, n, lambda i,j: B2[i,j]), dtype=float)
evs_full = sorted(np.linalg.eigvalsh(B).tolist(), reverse=True)

q = 2
sq = np.sqrt(q)

# §1: The per-eigenvalue contribution to the Weil form
print("\n§1 PER-EIGENVALUE ANGULAR CONTRIBUTION")
print("-" * 60)

# The Weil form's explicit formula involves:
# W(f) = sum_j integral f(theta) * K_j(theta) dtheta
# where K_j(theta) is the kernel from eigenvalue j
# On the critical circle, K_j involves |P_j(theta)|^2 and its log-derivative

# The key object: for each eigenvalue lambda_j, the contribution to
# the log of the Ihara zeta is log|P_j(theta)| = log|2cos(theta) - lambda_j/sqrt(q)|
# This is NEGATIVE near the zero theta_j = arccos(lambda_j/(2sqrt(q)))
# and POSITIVE away from it.

print(f"  {'j':>4s} {'lambda':>8s} {'lam/sqrt(q)':>12s} {'theta_j/pi':>12s} {'type':>10s}")
print("  " + "-" * 50)

for j, lam in enumerate(evs_full):
    alpha = lam / sq
    if abs(alpha) <= 2:
        theta_j = np.arccos(alpha / 2)
        typ = "EISENSTEIN" if j == 0 else "cuspidal"
    else:
        theta_j = 0 if alpha > 2 else np.pi
        typ = "ABOVE BAND" if alpha > 2 else "BELOW BAND"
    print(f"  {j:>4d} {lam:>8.4f} {alpha:>12.4f} {theta_j/np.pi:>12.4f} {typ:>10s}")

# §2: The Ihara determinant as a function of theta
print("\n\n§2 log|det(theta)| DECOMPOSED INTO EISENSTEIN + CUSPIDAL")
print("-" * 60)

thetas = np.linspace(0.01, np.pi - 0.01, 500)

# At q = 2 (actual Hecke)
log_det_eis = np.zeros(len(thetas))
log_det_cusp = np.zeros(len(thetas))

for k, theta in enumerate(thetas):
    alpha_eis = evs_full[0] / sq
    log_det_eis[k] = np.log(abs(2*np.cos(theta) - alpha_eis))

    for lam in evs_full[1:]:
        alpha = lam / sq
        log_det_cusp[k] += np.log(abs(2*np.cos(theta) - alpha))

log_det_total = log_det_eis + log_det_cusp

# Find minima
idx_total = np.argmin(log_det_total)
idx_cusp = np.argmin(log_det_cusp)

print(f"  At q = {q}:")
print(f"  Total min at theta/pi = {thetas[idx_total]/np.pi:.4f}, log|det| = {log_det_total[idx_total]:.4f}")
print(f"  Cuspidal min at theta/pi = {thetas[idx_cusp]/np.pi:.4f}, log|det_cusp| = {log_det_cusp[idx_cusp]:.4f}")
print(f"  Eisenstein: monotone decreasing from theta=0 (alpha = {evs_full[0]/sq:.4f} > 2, ABOVE BAND)")

# §3: Same at q -> 1
print("\n\n§3 ANGULAR DECOMPOSITION AT q -> 1")
print("-" * 60)

for q_val in [1.01, 1.05, 1.1, 1.5, 2.0]:
    sq_v = np.sqrt(q_val)
    evs_interp = [1 + (e - 1) * (q_val - 1) for e in evs_full]

    log_eis = np.zeros(len(thetas))
    log_cusp = np.zeros(len(thetas))

    for k, theta in enumerate(thetas):
        alpha_e = evs_interp[0] / sq_v
        log_eis[k] = np.log(abs(2*np.cos(theta) - alpha_e))
        for lam in evs_interp[1:]:
            alpha = lam / sq_v
            log_cusp[k] += np.log(abs(2*np.cos(theta) - alpha))

    idx_e = np.argmin(log_eis)
    idx_c = np.argmin(log_cusp)
    idx_t = np.argmin(log_eis + log_cusp)

    sep = abs(thetas[idx_e] - thetas[idx_c]) / np.pi

    print(f"  q = {q_val:.2f}: Eis min at {thetas[idx_e]/np.pi:.4f}*pi, "
          f"Cusp min at {thetas[idx_c]/np.pi:.4f}*pi, "
          f"separation = {sep:.4f}*pi, "
          f"pi/3 = {float(1)/float(3):.4f}")

# §4: The Schur complement's angular structure
print("\n\n§4 THE SCHUR COMPLEMENT vs ANGLE")
print("-" * 60)

# The Weil explicit formula on the critical circle at level p:
# W(theta) = Eisenstein_contribution(theta) + Cuspidal_contribution(theta)
#
# The Eisenstein contribution is POSITIVE (it's the boundary/pole term)
# The Cuspidal contribution is NEGATIVE (it subtracts)
#
# The Schur complement S(theta) = Eis(theta) - |cross(theta)|^2 / Cusp(theta)
# S >= 0 iff |cross|^2 <= Eis * Cusp
#
# The angular separation says: Eis peaks at theta = 0, Cusp dips at theta = pi/3
# The cross term mixes the two angles
# If the angular separation is large enough, the cross term is small

# Compute: at each theta, what fraction of the total comes from Eisenstein?
print(f"  Eisenstein fraction of total log|det| at key angles:")
print(f"  {'theta/pi':>10s} {'log_eis':>10s} {'log_cusp':>10s} {'eis_frac':>10s}")
print("  " + "-" * 44)

for theta_val in [0.01, 0.1, 1.0/6, 1.0/4, 1.0/3, 0.4, 0.5, 2.0/3, 0.9]:
    k = int(theta_val * len(thetas) / 1.0)
    if k >= len(thetas):
        k = len(thetas) - 1
    theta = thetas[k]

    # At q = 1.01
    sq_v = np.sqrt(1.01)
    evs_interp = [1 + (e - 1) * 0.01 for e in evs_full]
    le = np.log(abs(2*np.cos(theta) - evs_interp[0]/sq_v))
    lc = sum(np.log(abs(2*np.cos(theta) - lam/sq_v)) for lam in evs_interp[1:])
    frac = le / (le + lc) if abs(le + lc) > 1e-10 else 0

    marker = ""
    if abs(theta_val - 1.0/3) < 0.02:
        marker = " <-- pi/3 (cuspidal zero)"
    if theta_val < 0.02:
        marker = " <-- 0 (Eisenstein zero)"
    print(f"  {theta/np.pi:>10.4f} {le:>10.4f} {lc:>10.4f} {frac:>10.4f}{marker}")

# §5: THE POSITIVITY TEST
print("\n\n§5 IS THE WEIL FORM POSITIVE? DIRECT TEST AT q -> 1")
print("-" * 60)

# At each theta, the Weil form's sign is determined by
# whether the Eisenstein contribution exceeds the cuspidal subtraction.
# On the critical circle at q near 1:
# W(theta) ~ log|2cos(theta) - 2| + (H-1)*log|2cos(theta) - 1|
# (at q = 1 exactly)

# W(theta) = log|2cos(theta) - 2| + 14*log|2cos(theta) - 1|

# At theta = 0: W = log|0| + 14*log|1| = -inf + 0 = -inf (the Eisenstein ZERO)
# At theta = pi/3: W = log|2*(1/2) - 2| + 14*log|0| = log|-1| + (-inf) = 0 + (-inf)
# At theta = pi/2: W = log|0 - 2| + 14*log|0 - 1| = log(2) + 14*log(1) = log(2) > 0 !!

# Between the two zeros (0 and pi/3), is W positive?

print(f"  W(theta) = log|2cos(theta)-2| + 14*log|2cos(theta)-1| at q=1:")
print(f"  {'theta/pi':>10s} {'W(theta)':>12s} {'sign':>6s}")
print("  " + "-" * 32)

for theta_val in np.linspace(0.02, 0.98, 30):
    theta = theta_val * np.pi
    c = 2*np.cos(theta)
    w_eis = np.log(abs(c - 2)) if abs(c - 2) > 1e-15 else -35
    w_cusp = 14 * np.log(abs(c - 1)) if abs(c - 1) > 1e-15 else -35 * 14
    w = w_eis + w_cusp
    sign = "+" if w > 0 else "-" if w < 0 else "0"
    marker = ""
    if abs(theta_val - 1.0/3) < 0.02:
        marker = " <-- pi/3"
    print(f"  {theta_val:>10.4f} {w:>12.4f} {sign:>6s}{marker}")

# §6: Where does W cross zero?
print("\n\n§6 W(theta) ZERO CROSSINGS AT q = 1")
print("-" * 60)

# W = log|2cos(theta)-2| + 14*log|2cos(theta)-1|
# W = 0 when |2cos(theta)-2| * |2cos(theta)-1|^14 = 1

thetas_fine = np.linspace(0.001, np.pi - 0.001, 10000)
W_vals = np.zeros(len(thetas_fine))
for k, theta in enumerate(thetas_fine):
    c = 2*np.cos(theta)
    w_e = np.log(abs(c - 2)) if abs(c - 2) > 1e-15 else -35
    w_c = 14 * np.log(abs(c - 1)) if abs(c - 1) > 1e-15 else -490
    W_vals[k] = w_e + w_c

# Find sign changes
crossings = []
for k in range(len(W_vals) - 1):
    if W_vals[k] * W_vals[k+1] < 0:
        crossings.append(thetas_fine[k] / np.pi)

print(f"  Zero crossings of W(theta) at q=1: {len(crossings)}")
for c in crossings:
    print(f"    theta/pi = {c:.6f}")

# Where is W positive?
pos_region = [(thetas_fine[k]/np.pi, W_vals[k]) for k in range(len(W_vals)) if W_vals[k] > 0]
if pos_region:
    print(f"\n  W > 0 region: theta/pi in [{pos_region[0][0]:.4f}, {pos_region[-1][0]:.4f}]")
    print(f"  Max W = {max(w for _, w in pos_region):.4f} at theta/pi = {pos_region[np.argmax([w for _, w in pos_region])][0]:.4f}")
