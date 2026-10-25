"""
116_691_lock_phase.sage
The 691-lock phase test.

At zeta's zeros: L(rho, Delta) / Z_Lambda(rho) = -691/65520.
This ratio is REAL NEGATIVE => arg = pi.

Test: what is arg(L/Z_Lambda) ON vs OFF the critical line?
Does the angular separation pi/3 prevent arg = pi off the line?

OUTPUT: data only.
"""

from sage.all import *
import mpmath
mpmath.mp.dps = 25

print("=" * 72)
print(" THE 691-LOCK PHASE TEST")
print("=" * 72)

# The Ramanujan tau function (first 30 values)
def tau(n):
    """Ramanujan tau function via Sage."""
    if n == 0:
        return 0
    R = PowerSeriesRing(ZZ, 'q', default_prec=n+5)
    q = R.gen()
    delta = (q * prod([(1-q**k)**24 for k in range(1, n+5)])).add_bigoh(n+1)
    if n < len(list(delta)):
        return int(list(delta)[n])
    return 0

# Precompute tau values
print("\n  Computing tau(n) for n = 1..200...")
tau_vals = {}
R = PowerSeriesRing(ZZ, 'q', default_prec=205)
q_var = R.gen()
delta_series = q_var * prod([(1-q_var**k)**24 for k in range(1, 205)])
delta_coeffs = list(delta_series)
for n in range(1, 201):
    if n < len(delta_coeffs):
        tau_vals[n] = int(delta_coeffs[n])
    else:
        tau_vals[n] = 0

print(f"  tau(1) = {tau_vals[1]}, tau(2) = {tau_vals[2]}, tau(3) = {tau_vals[3]}")
print(f"  tau(5) = {tau_vals[5]}, tau(7) = {tau_vals[7]}, tau(11) = {tau_vals[11]}")

# L(s, Delta) = sum tau(n) / n^s
def L_delta(s, N=200):
    """Partial L-function of Delta, N terms."""
    s = mpmath.mpc(s)
    return sum(tau_vals.get(n, 0) / mpmath.power(n, s) for n in range(1, N+1))

# Z_Lambda(s) = Epstein zeta of Leech = sum r_Lambda(n) / n^s
# The Leech theta coefficients: Theta_Lambda(q) = 1 + 196560*q^2 + 16773120*q^3 + ...
# Z_Lambda(s) = sum_{n>=1} r_Lambda(n) / n^s where r_Lambda(n) = Leech shell count at norm 2n
leech_coeffs = {
    1: 0,      # norm 2: rootless!
    2: 196560, # norm 4
    3: 16773120, # norm 6
    4: 398034000, # norm 8
    5: 4629381120, # norm 10
    6: 34417656000, # norm 12
    7: 187489935360, # norm 14
    8: 814218382080, # norm 16
}

def Z_leech(s, N=8):
    """Partial Epstein zeta of Leech lattice."""
    s = mpmath.mpc(s)
    return sum(leech_coeffs.get(n, 0) / mpmath.power(n, s) for n in range(1, N+1))

# The 691 lock: zeta(s)*zeta(s-11) = L(s,Delta) + (691/65520)*Z_Lambda(s)
# At zeta's zeros: L(rho,Delta) = -(691/65520)*Z_Lambda(rho)
# So F(rho) = L(rho,Delta) / Z_Lambda(rho) = -691/65520 = -0.010544...

target = mpmath.mpf(-691) / mpmath.mpf(65520)
print(f"\n  Target ratio: -691/65520 = {float(target):.10f}")
print(f"  arg(target) = pi = {float(mpmath.pi):.6f}")

# §1: Verify the 691-lock at zeta's first zeros ON the critical line
print("\n\n§1 THE 691-LOCK AT ZETA'S ZEROS (ON THE CRITICAL LINE)")
print("-" * 60)

zeros_t = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062]

print(f"  {'t':>10s} {'|L/Z|':>14s} {'arg(L/Z)/pi':>14s} {'target':>14s} {'match?':>8s}")
print("  " + "-" * 64)

for t in zeros_t:
    s = mpmath.mpc(0.5, t)
    L_val = L_delta(s, 200)
    Z_val = Z_leech(s, 8)
    if abs(Z_val) > 1e-20:
        ratio = L_val / Z_val
        arg_ratio = float(mpmath.arg(ratio)) / float(mpmath.pi)
        mod_ratio = float(abs(ratio))
        match = abs(abs(arg_ratio) - 1.0) < 0.1 and abs(mod_ratio - abs(float(target))) / abs(float(target)) < 0.5
        print(f"  {t:>10.4f} {mod_ratio:>14.6f} {arg_ratio:>14.4f} {float(abs(target)):>14.6f} {'~YES' if match else 'no':>8s}")

# §2: The phase OFF the critical line
print("\n\n§2 THE PHASE OFF THE CRITICAL LINE")
print("-" * 60)

# At the first zero height t = 14.134725, vary sigma from 0.1 to 0.9
t0 = 14.134725

print(f"  t = {t0} (first zero height)")
print(f"  {'sigma':>8s} {'|L/Z|':>14s} {'arg(L/Z)/pi':>14s} {'= pi?':>8s} {'|arg - pi|':>12s}")
print("  " + "-" * 60)

for sigma in [0.1, 0.2, 0.3, 0.4, 0.45, 0.48, 0.49, 0.50, 0.51, 0.52, 0.55, 0.6, 0.7, 0.8, 0.9]:
    s = mpmath.mpc(sigma, t0)
    L_val = L_delta(s, 200)
    Z_val = Z_leech(s, 8)
    if abs(Z_val) > 1e-20:
        ratio = L_val / Z_val
        arg_r = float(mpmath.arg(ratio)) / float(mpmath.pi)
        dev = abs(abs(arg_r) - 1.0)
        is_pi = dev < 0.05
        marker = " <-- CRITICAL LINE" if abs(sigma - 0.5) < 0.005 else ""
        print(f"  {sigma:>8.2f} {float(abs(ratio)):>14.6f} {arg_r:>14.4f} {'YES' if is_pi else 'no':>8s} {dev:>12.4f}{marker}")

# §3: The phase as a function of displacement from the critical line
print("\n\n§3 PHASE DEFICIT vs DISPLACEMENT FROM Re(s) = 1/2")
print("-" * 60)

print(f"  {'delta':>8s} {'arg(F)/pi at 1/2+d':>18s} {'arg(F)/pi at 1/2-d':>18s} {'mean |arg-pi|/pi':>18s}")
print("  " + "-" * 66)

for delta in [0.001, 0.005, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.3, 0.4]:
    s_plus = mpmath.mpc(0.5 + delta, t0)
    s_minus = mpmath.mpc(0.5 - delta, t0)

    L_p = L_delta(s_plus, 200)
    Z_p = Z_leech(s_plus, 8)
    L_m = L_delta(s_minus, 200)
    Z_m = Z_leech(s_minus, 8)

    if abs(Z_p) > 1e-20 and abs(Z_m) > 1e-20:
        arg_p = float(mpmath.arg(L_p / Z_p)) / float(mpmath.pi)
        arg_m = float(mpmath.arg(L_m / Z_m)) / float(mpmath.pi)
        dev_p = abs(abs(arg_p) - 1.0)
        dev_m = abs(abs(arg_m) - 1.0)
        mean_dev = (dev_p + dev_m) / 2
        print(f"  {delta:>8.3f} {arg_p:>18.6f} {arg_m:>18.6f} {mean_dev:>18.6f}")

# §4: Test at multiple zero heights
print("\n\n§4 PHASE DEFICIT AT delta = 0.1 ACROSS MULTIPLE ZEROS")
print("-" * 60)

delta_test = 0.1
print(f"  delta = {delta_test}")
print(f"  {'t':>10s} {'arg ON line':>14s} {'arg OFF (+d)':>14s} {'deficit/pi':>12s}")
print("  " + "-" * 54)

for t in zeros_t:
    s_on = mpmath.mpc(0.5, t)
    s_off = mpmath.mpc(0.5 + delta_test, t)

    L_on = L_delta(s_on, 200)
    Z_on = Z_leech(s_on, 8)
    L_off = L_delta(s_off, 200)
    Z_off = Z_leech(s_off, 8)

    if abs(Z_on) > 1e-20 and abs(Z_off) > 1e-20:
        arg_on = float(mpmath.arg(L_on / Z_on)) / float(mpmath.pi)
        arg_off = float(mpmath.arg(L_off / Z_off)) / float(mpmath.pi)
        deficit = abs(arg_off) - abs(arg_on)
        print(f"  {t:>10.4f} {arg_on:>14.4f} {arg_off:>14.4f} {deficit:>12.6f}")
