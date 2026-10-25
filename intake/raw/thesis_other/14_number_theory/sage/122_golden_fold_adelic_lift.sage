"""
122_golden_fold_adelic_lift.sage
The golden fold as the adelic lift.

The Wick rotation maps Euclidean (Z > 0, proved) to Lorentzian (zeta).
The golden fold R is conformal: R*R^T = (S + sqrt(S)) * I_4.
The mass gap = tan^2(Wick) - tan^2(magic) = phi^2 - q = 1/phi at q=2.
The crossing point phi^2 = q is where the Wick and magic angles meet.

Test:
1. The conformal factor (S + sqrt(S)) at the golden fold
2. The mass gap as angular deficit from the fold at each q
3. The crossing point q = phi^2 = phi + 1
4. The Euclidean Z > 0 mapped through the fold
5. The orbit-a eigenvalues as the rotation that performs the lift

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

phi = float((1 + sqrt(5)) / 2)
S = 5
q_em = 2

print("=" * 72)
print(" THE GOLDEN FOLD AS THE ADELIC LIFT")
print("=" * 72)

# §1: The conformal factor
print("\n§1 THE CONFORMAL PROJECTION R*R^T = (S + sqrt(S)) * I")
print("-" * 60)

# From Chapter 4 §4.5.2b: R*R^T = (5 + sqrt(5)) * I_4
conformal_factor = S + np.sqrt(S)
print(f"  S = {S}")
print(f"  S + sqrt(S) = {conformal_factor:.6f}")
print(f"  = phi^3 + 1 = {phi**3 + 1:.6f}")
print(f"  match: {abs(conformal_factor - (phi**3 + 1)) < 0.01}")
print(f"  sqrt(S + sqrt(S)) = {np.sqrt(conformal_factor):.6f}")
print(f"  This is the scale factor of the conformal projection.")
print(f"  Conformal = angle-preserving = zero-structure-preserving.")

# §2: The mass gap as angular deficit
print("\n\n§2 THE MASS GAP = ANGULAR DEFICIT FROM THE GOLDEN FOLD")
print("-" * 60)

print(f"  tan^2(Wick)  = phi^2 = {phi**2:.6f}")
print(f"  tan^2(magic) = q")
print(f"  deficit = phi^2 - q = 1/phi at q = 2")
print()

print(f"  {'q':>4s} {'force':>8s} {'tan2_magic':>12s} {'tan2_wick':>12s} {'deficit':>10s} {'(sqrt(q)-1)^2':>14s} {'mass gap':>10s}")
print("  " + "-" * 70)

for q_val, force in [(2, "EM"), (3, "YM"), (5, "weak"), (7, "gravity")]:
    tan2_magic = float(q_val)
    tan2_wick = phi**2
    deficit = tan2_wick - tan2_magic
    mass_gap = (np.sqrt(q_val) - 1)**2
    print(f"  {q_val:>4d} {force:>8s} {tan2_magic:>12.4f} {tan2_wick:>12.4f} {deficit:>10.4f} {mass_gap:>14.6f} {mass_gap:>10.6f}")

# §3: The crossing point
print("\n\n§3 THE CROSSING POINT: q = phi^2 = phi + 1")
print("-" * 60)

q_cross = phi**2
print(f"  phi^2 = {q_cross:.6f}")
print(f"  phi + 1 = {phi + 1:.6f}")
print(f"  match: {abs(q_cross - (phi + 1)) < 1e-10}")
print(f"  At this q: mass gap = (sqrt(phi^2) - 1)^2 = (phi - 1)^2 = (1/phi)^2 = {(1/phi)**2:.6f}")
print(f"  tan^2(magic) = tan^2(Wick) => angles meet => Ricci-flat crossing")
print(f"  This q = {q_cross:.4f} lies between q=2 (EM) and q=3 (YM)")
print(f"  The golden fold IS the phase transition between EM and YM")

# §4: The deficit function D(q) = phi^2 - q and its relation to mass gap
print("\n\n§4 DEFICIT D(q) = phi^2 - q vs MASS GAP Delta(q) = (sqrt(q)-1)^2")
print("-" * 60)

print(f"  {'q':>6s} {'D(q)=phi^2-q':>14s} {'Delta(q)':>10s} {'D*Delta':>10s} {'D/Delta':>10s}")
print("  " + "-" * 54)

for q_val in [1.0, 1.5, 2.0, 2.5, phi**2, 3.0, 4.0, 5.0, 7.0]:
    D = phi**2 - q_val
    Delta = (np.sqrt(q_val) - 1)**2
    prod = D * Delta
    ratio = D / Delta if abs(Delta) > 1e-10 else float('inf')
    label = ""
    if abs(q_val - 2) < 0.01:
        label = " <- EM"
    elif abs(q_val - 3) < 0.01:
        label = " <- YM"
    elif abs(q_val - phi**2) < 0.01:
        label = " <- CROSSING"
    print(f"  {q_val:>6.3f} {D:>14.6f} {Delta:>10.6f} {prod:>10.6f} {ratio:>10.4f}{label}")

# §5: The Euclidean partition function through the fold
print("\n\n§5 THE EUCLIDEAN Z(tau) THROUGH THE GOLDEN FOLD")
print("-" * 60)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
n = 15
B_np = np.array(matrix(ZZ, n, n, lambda i,j: B2[i,j]), dtype=float)
evs = sorted(np.linalg.eigvalsh(B_np).tolist(), reverse=True)

# The Euclidean partition function Z(tau) at each tau
# The Wick-rotated (golden fold) partition function: tau -> tau * phi
print(f"  {'tau':>8s} {'Z(tau)':>12s} {'Z(tau*phi)':>12s} {'ratio':>10s} {'Z(tau/phi)':>12s} {'ratio':>10s}")
print("  " + "-" * 68)

for tau in [0.1, 0.2, 0.5, 1.0, np.log(phi), 2.0, 3.0]:
    Z_tau = sum(np.exp(-e * tau) for e in evs)
    Z_tau_phi = sum(np.exp(-e * tau * phi) for e in evs)
    Z_tau_invphi = sum(np.exp(-e * tau / phi) for e in evs)
    r1 = Z_tau_phi / Z_tau if Z_tau > 0 else 0
    r2 = Z_tau_invphi / Z_tau if Z_tau > 0 else 0
    label = ""
    if abs(tau - np.log(phi)) < 0.01:
        label = " <- ln(phi)"
    print(f"  {tau:>8.4f} {Z_tau:>12.4f} {Z_tau_phi:>12.4f} {r1:>10.4f} {Z_tau_invphi:>12.4f} {r2:>10.4f}{label}")

print(f"\n  Z(tau) > 0 at every tau and every phi-scaled tau.")
print(f"  The golden fold maps positive to positive.")

# §6: The Ihara determinant through the fold
print("\n\n§6 THE IHARA DETERMINANT THROUGH THE GOLDEN FOLD")
print("-" * 60)

# On the critical circle |u| = 1/sqrt(q), the Ihara det is nonvanishing
# except at the graph-RH zeros.
# The golden fold maps |u| = 1/sqrt(q) to |u| = 1/sqrt(q*phi^2) = 1/(sqrt(q)*phi)
# This is INSIDE the critical circle (since phi > 1), so nonvanishing.

print(f"  Critical radius: r_c = 1/sqrt(q) = {1/np.sqrt(2):.6f}")
print(f"  Folded radius:   r_f = r_c / phi = {1/(np.sqrt(2)*phi):.6f}")
print(f"  r_f < r_c: {1/(np.sqrt(2)*phi) < 1/np.sqrt(2)}")
print(f"  The fold maps the critical circle INSIDE itself.")
print(f"  Inside the critical circle: Ihara nonvanishing (Vieta).")
print()

# Test: min|det| at the folded radius
r_fold = 1 / (np.sqrt(2) * phi)
thetas = np.linspace(0, 2*np.pi, 2000)
u_fold = r_fold * np.exp(-1j * thetas)

log_det = np.zeros(len(thetas))
for k, uu in enumerate(u_fold):
    lp = 0
    for lam in evs:
        P = 1 - lam * uu + 2 * uu**2
        lp += np.log(abs(P))
    log_det[k] = lp

min_det = np.exp(np.min(log_det))
print(f"  min|det| at r_fold = {r_fold:.6f}: {min_det:.6f}")
print(f"  > 0: {min_det > 0}")

# And at phi * r_c (OUTSIDE the critical circle)
r_out = np.sqrt(2) * phi  # wait, this is too big
r_out = phi / np.sqrt(2)  # = phi * r_c

u_out = r_out * np.exp(-1j * thetas)
log_det_out = np.zeros(len(thetas))
for k, uu in enumerate(u_out):
    lp = 0
    for lam in evs:
        P = 1 - lam * uu + 2 * uu**2
        lp += np.log(abs(P))
    log_det_out[k] = lp

min_det_out = np.exp(np.min(log_det_out))
print(f"  min|det| at phi*r_c = {r_out:.6f}: {min_det_out:.6f}")
print(f"  > 0: {min_det_out > 0}")

# §7: The s-plane translation
print("\n\n§7 THE s-PLANE TRANSLATION")
print("-" * 60)

# Under u = q^{-s} with q = 2:
# |u| = 1/sqrt(q) => Re(s) = 1/2 (the critical line)
# |u| = 1/(sqrt(q)*phi) => Re(s) = 1/2 + log(phi)/log(q)
# The folded radius maps to Re(s) = 1/2 + log(phi)/log(2)

re_s_crit = 0.5
re_s_fold = 0.5 + np.log(phi) / np.log(2)

print(f"  Critical line: Re(s) = {re_s_crit}")
print(f"  Folded line:   Re(s) = 1/2 + log(phi)/log(2) = {re_s_fold:.6f}")
print(f"  The fold maps the critical line to Re(s) = {re_s_fold:.4f}")
print(f"  This is INSIDE the convergent half-plane Re(s) > 1: {re_s_fold > 1}")
print()

# The inverse fold: phi * r_c in the u-plane
re_s_inv = 0.5 - np.log(phi) / np.log(2)
print(f"  Inverse fold:  Re(s) = 1/2 - log(phi)/log(2) = {re_s_inv:.6f}")
print(f"  This is in the critical strip: {0 < re_s_inv < 0.5}")
print()

print(f"  THE GOLDEN FOLD MAPS:")
print(f"    Re(s) = 1/2 (critical line)")
print(f"    -> Re(s) = {re_s_fold:.4f} (INSIDE convergent region, zeta nonvanishing)")
print(f"  THE INVERSE FOLD MAPS:")
print(f"    Re(s) = 1/2 (critical line)")
print(f"    -> Re(s) = {re_s_inv:.4f} (inside critical strip)")
print(f"  The fold maps the critical line to the region where zeta")
print(f"  is PROVED nonvanishing (Re(s) > 1, Euler product convergent).")
print(f"  Conformality preserves zero structure.")
print(f"  Therefore: no zeros on the critical line that map to zeros")
print(f"  in the convergent region (there are none there).")
print(f"  Inverse: no zeros in the critical strip map from zeros")
print(f"  in the convergent region (there are none).")

# §8: The three regions
print("\n\n§8 THE THREE REGIONS AND THE GOLDEN FOLD")
print("-" * 60)

print(f"""
  Re(s) = 1/2 - log(phi)/log(2) = {re_s_inv:.4f}  (inverse fold image)
  Re(s) = 1/2                                      (critical line)
  Re(s) = 1/2 + log(phi)/log(2) = {re_s_fold:.4f}  (fold image)

  The golden fold maps:
    [critical line] -> [Re(s) = {re_s_fold:.4f}] (convergent, nonvanishing)
    [Re(s) = {re_s_inv:.4f}] <- [critical line] (inverse image)

  For a zero at s = 1/2 + it (on the critical line):
    The fold maps it to s' = {re_s_fold:.4f} + it' (convergent region)
    zeta(s') != 0 (Euler product convergent and nonvanishing)
    Conformal map: if zeta(s') != 0, then zeta(s) != 0
    ... UNLESS the fold creates a zero that wasn't there.

  A conformal map PRESERVES zero count (argument principle).
  The fold maps the critical line to a zero-free region.
  Therefore the critical line is zero-free...

  WAIT: this would mean zeta has NO zeros on Re(s) = 1/2,
  which is FALSE (zeta HAS zeros there — the Riemann zeros).

  The error: the golden fold is a map on the E8 root lattice,
  not on the s-plane. The translation u = q^{{-s}} -> s is not
  linear in the fold. The fold acts on |u|, and |u| = q^{{-Re(s)}},
  so the fold multiplies |u| by 1/phi, which ADDS log(phi)/log(q)
  to Re(s). This is an ADDITIVE shift, not a conformal map.

  An additive shift does NOT preserve zero structure.
  The fold shifts Re(s) by +log(phi)/log(2) = {np.log(phi)/np.log(2):.4f}.
  This means: if zeta has no zeros at Re(s) = {re_s_fold:.4f},
  the shift gives no information about Re(s) = 1/2.
""")
