# =============================================================================
# 136_epstein_leech_zero_search.sage — find zeros of the Leech Epstein zeta
#
# THE QUESTION: does Z_Λ(s) have ALL zeros on Re(s) = 6?
# If yes → the Mellin bridge closes → RH constraint.
# If no → the Epstein RH route fails for Leech, need different approach.
#
# KNOWN: Epstein zeta functions of GENERIC lattices have zeros OFF the
# critical line (Stark 1967, Dahlquist 1952 for 2D). But the Leech is
# the most special lattice in any dimension. Test numerically.
#
# METHOD: evaluate the completed Z_Λ on the critical line Re(s) = 6
# and OFF the critical line, look for sign changes / zeros.
# =============================================================================

from sage.all import *
import mpmath
mpmath.mp.dps = 30
from scipy.integrate import quad
import numpy as np

print("=" * 80)
print(" 136  SEARCH FOR ZEROS OF THE LEECH EPSTEIN ZETA Z_Λ(s)")
print("=" * 80)

# Build the Leech theta function
Delta_form = CuspForms(1, 12).0
tau_list = Delta_form.qexp(301).padded_list(301)

def r_leech(n):
    if n == 0: return 1
    s11 = int(sigma(n, 11))
    tn = int(tau_list[n]) if n < len(tau_list) else 0
    return 65520 * (s11 - tn) // 691

def theta_leech_val(y, N=200):
    """Θ_Λ(iy) = 1 + Σ r_Λ(2n) e^{-2πny}"""
    val = 1.0
    for n in range(1, N+1):
        rn = r_leech(n)
        val += rn * float(mpmath.exp(-2 * float(mpmath.pi) * n * y))
    return val

# The completed Epstein zeta via the Mellin integral (split at y=1):
# Λ(s) = ∫₁^∞ [Θ(iy)-1] [y^{s-1} + y^{11-s}] dy - 1/s - 1/(12-s)
# This is meromorphic with poles at s=0 and s=12, and satisfies Λ(s)=Λ(12-s).

def completed_epstein(s_complex, N_theta=100):
    """Completed Epstein zeta of Leech lattice at s = σ + it."""
    s = complex(s_complex)

    def integrand_re(y):
        th = theta_leech_val(y, N_theta) - 1.0
        if abs(th) < 1e-30: return 0.0
        # y^{s-1} + y^{11-s} where s = σ + it
        lny = np.log(y)
        # y^{s-1} = y^{σ-1} · e^{it·ln(y)}
        # y^{11-s} = y^{11-σ} · e^{-it·ln(y)}
        t = s.imag
        sig = s.real
        term1 = y**(sig-1) * np.cos(t * lny)
        term2 = y**(11-sig) * np.cos(-t * lny)
        return th * (term1 + term2)

    def integrand_im(y):
        th = theta_leech_val(y, N_theta) - 1.0
        if abs(th) < 1e-30: return 0.0
        lny = np.log(y)
        t = s.imag
        sig = s.real
        term1 = y**(sig-1) * np.sin(t * lny)
        term2 = y**(11-sig) * np.sin(-t * lny)
        return th * (term1 + term2)

    re_int, _ = quad(integrand_re, 1, 30, limit=200)
    im_int, _ = quad(integrand_im, 1, 30, limit=200)

    # Subtract the pole terms: -1/s - 1/(12-s)
    pole1 = -1.0 / s
    pole2 = -1.0 / (12.0 - s)

    result = complex(re_int, im_int) + pole1 + pole2
    return result

# §1 — Evaluate on the critical line Re(s) = 6
print("\n§1 Z_Λ ON THE CRITICAL LINE Re(s) = 6:")
print(f"  {'t':>8} {'Re(Λ)':>15} {'Im(Λ)':>15} {'|Λ|':>12}")
crit_vals = []
for t in np.arange(0, 30, 0.5):
    s = complex(6, t)
    L = completed_epstein(s, 50)
    crit_vals.append((t, L))
    if t <= 15 or abs(t - 14.0) < 0.5 or abs(t - 21.0) < 0.5:
        print(f"  {t:>8.2f} {L.real:>15.6f} {L.imag:>15.6f} {abs(L):>12.6f}")

# Find sign changes on the critical line (zeros)
print("\n  Sign changes of Re(Λ(6+it)) (potential zeros on critical line):")
for i in range(len(crit_vals)-1):
    t1, L1 = crit_vals[i]
    t2, L2 = crit_vals[i+1]
    if L1.real * L2.real < 0:
        print(f"    sign change between t = {t1:.2f} and t = {t2:.2f}")

# §2 — Evaluate OFF the critical line: Re(s) = 5 and Re(s) = 7
print("\n§2 Z_Λ OFF THE CRITICAL LINE:")
for sig in [4.0, 5.0, 5.5, 7.0, 8.0]:
    print(f"\n  Re(s) = {sig}:")
    print(f"  {'t':>8} {'Re(Λ)':>15} {'Im(Λ)':>15} {'|Λ|':>12}")
    for t in [0, 5, 10, 15, 20]:
        s = complex(sig, t)
        L = completed_epstein(s, 50)
        print(f"  {t:>8.1f} {L.real:>15.6f} {L.imag:>15.6f} {abs(L):>12.6f}")

# §3 — Focused search: does Λ(s) have zeros near Re(s) ≠ 6?
print("\n§3 FOCUSED ZERO SEARCH off the critical line:")
print("  Scanning |Λ(σ+it)| for σ ∈ {4,5,5.5,7,8}, t ∈ [0,30]:")
min_off = {}
for sig in [4.0, 5.0, 5.5, 7.0, 8.0]:
    min_val = float('inf')
    min_t = 0
    for t in np.arange(0, 30, 0.25):
        s = complex(sig, t)
        L = completed_epstein(s, 30)
        mag = abs(L)
        if mag < min_val:
            min_val = mag
            min_t = t
    min_off[sig] = (min_t, min_val)
    print(f"  σ = {sig}: min |Λ| = {min_val:.6f} at t = {min_t:.2f}")

print(f"\n{'='*80}")
print(f" RESULT:")
print(f"{'='*80}")
has_off_line = any(v[1] < 0.01 for v in min_off.values())
if has_off_line:
    print(f" WARNING: Z_Λ comes close to zero OFF the critical line!")
    print(f" The Epstein RH for Leech may FAIL.")
    for sig, (t, val) in min_off.items():
        if val < 0.01:
            print(f"   σ={sig}: |Λ| = {val:.6f} at t = {t:.2f}")
else:
    print(f" Z_Λ stays BOUNDED AWAY from zero off the critical line (σ≠6)")
    print(f" in the tested range t ∈ [0, 30], σ ∈ {{4,5,5.5,7,8}}.")
    print(f" Consistent with Epstein RH for Leech (but not a proof).")
print(f"{'='*80}")
