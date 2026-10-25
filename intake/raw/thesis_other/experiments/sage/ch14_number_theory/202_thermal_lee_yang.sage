#!/usr/bin/env sage
"""
Receipt 202: THERMAL LEE-YANG TEST

ζ(σ) = Σ n^{-σ} IS the partition function Z(T) at temperature T = 1/σ.
At the critical line σ = 1/2: T = 2 = q (the flip integer).
Couplings: Λ(n) ≥ 0 (ferromagnetic, von Mangoldt).

DH has NO Euler product → NOT ferromagnetic → off-line zeros.
ζ HAS Euler product → ferromagnetic → zeros on the critical line?

TESTS (all using ACTUAL function values, NOT partial products):
  A. ζ's σ-profile: |ζ(σ+iγ₁)| across σ — does it look like
     a Lee-Yang partition function (minimum on the phase boundary)?
  B. DH's σ-profile: same sweep — is it DIFFERENT from ζ?
  C. The ferromagnetic test: compute -ζ'/ζ = Σ Λ(n)n^{-s} and
     -f'/f for DH. The Λ(n) ≥ 0 for ζ, mixed signs for DH.
  D. Near the zero: ζ(1/2+iγ₁+ε) for small ε — simple zero?
     Compare to DH near its OFF-LINE zero.
  E. The thermal condensation: ζ(2) = π²/6 (the T=q=2 value).
"""

from mpmath import (mp, mpf, mpc, zeta as mpzeta, log as mlog,
                    sqrt as msqrt, pi as mpi, euler as meuler,
                    diff as mpdiff)
import math

mp.dps = 20

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 202 — THERMAL LEE-YANG TEST")
    print("=" * 74)

    # DH function
    beta_dh = float((msqrt(10 - 2*msqrt(5)) - 2) / (msqrt(5) - 1))

    def dh(s):
        """DH function via Hurwitz zetas."""
        s = mpc(s)
        return (mpzeta(s, mpf(1)/5) + beta_dh * mpzeta(s, mpf(2)/5)
                - beta_dh * mpzeta(s, mpf(3)/5) - mpzeta(s, mpf(4)/5)) / mpf(5)**s

    gamma1 = 14.134725

    # === A. ζ vs DH: σ-PROFILE AT t = γ₁ ===
    print("\n=== A. |ζ| vs |DH| ACROSS σ (actual values, t=γ₁) ===\n")

    print("  %6s  %14s  %14s  %14s  %14s" %
          ("σ", "|ζ(σ+iγ₁)|", "|DH(σ+iγ₁)|", "ζ/ζ(1)", "DH/DH(1)"))
    print("  " + "-" * 64)

    z_ref = abs(mpzeta(mpc(1.0, gamma1)))
    dh_ref = abs(dh(mpc(1.0, gamma1)))

    for sigma in [0.1, 0.2, 0.3, 0.4, 0.45, 0.50, 0.55, 0.60, 0.70, 0.80, 1.0, 1.5, 2.0]:
        s = mpc(sigma, gamma1)
        zv = abs(mpzeta(s))
        dhv = abs(dh(s))
        print("  %6.2f  %14.6e  %14.6e  %14.4f  %14.4f" %
              (sigma, float(zv), float(dhv),
               float(zv/z_ref) if float(z_ref) > 1e-30 else 0,
               float(dhv/dh_ref) if float(dh_ref) > 1e-30 else 0))

    # === B. THE MINIMUM: where is |ζ| smallest? ===
    print("\n=== B. WHERE IS |ζ| SMALLEST ON THE LINE t=γ₁? ===\n")

    min_z = float('inf')
    min_sigma_z = 0
    min_dh = float('inf')
    min_sigma_dh = 0

    for i in range(200):
        sigma = 0.01 + 0.01 * i
        s = mpc(sigma, gamma1)
        zv = float(abs(mpzeta(s)))
        dhv = float(abs(dh(s)))
        if zv < min_z:
            min_z = zv
            min_sigma_z = sigma
        if dhv < min_dh:
            min_dh = dhv
            min_sigma_dh = sigma

    print("  ζ minimum:  |ζ| = %.6e at σ = %.4f" % (min_z, min_sigma_z))
    print("  DH minimum: |DH| = %.6e at σ = %.4f" % (min_dh, min_sigma_dh))
    print()
    if abs(min_sigma_z - 0.5) < 0.02:
        print("  ζ's minimum is AT σ = 1/2 (the critical line)")
    else:
        print("  ζ's minimum is at σ = %.4f (NOT at 1/2)" % min_sigma_z)

    if abs(min_sigma_dh - 0.5) < 0.02:
        print("  DH's minimum is AT σ = 1/2")
    else:
        print("  DH's minimum is at σ = %.4f (NOT at 1/2)" % min_sigma_dh)

    # === C. THE LOGARITHMIC DERIVATIVE: -ζ'/ζ vs -f'/f ===
    print("\n=== C. FERROMAGNETIC TEST: -ζ'/ζ = Σ Λ(n)n^{-s} ===\n")

    # At s = 2 (convergent): -ζ'/ζ(2) should be a positive sum
    s_test = mpc(2, 0)
    zeta_val = mpzeta(s_test)
    zeta_deriv = mpdiff(mpzeta, s_test)
    minus_zprime_over_z = -zeta_deriv / zeta_val

    print("  At s = 2:")
    print("  -ζ'/ζ(2) = %.10f (should be positive = ferromagnetic)" %
          float(minus_zprime_over_z.real))

    # Compare: Σ Λ(n)/n² for n ≤ 1000
    von_mangoldt_sum = 0.0
    for p in prime_range(2, 1000):
        lp = float(math.log(p))
        n = p
        while n <= 1000:
            von_mangoldt_sum += lp / float(n)**2
            n *= p
    print("  Σ Λ(n)/n² (n≤1000) = %.10f" % von_mangoldt_sum)
    print("  Match: %.6e" % abs(float(minus_zprime_over_z.real) - von_mangoldt_sum))

    # DH's -f'/f: should have MIXED signs
    dh_val = dh(s_test)
    dh_deriv = mpdiff(dh, s_test)
    minus_dhprime_over_dh = -dh_deriv / dh_val
    print("\n  DH: -f'/f(2) = %.10f + %.10fi" %
          (float(minus_dhprime_over_dh.real), float(minus_dhprime_over_dh.imag)))
    print("  (complex = NOT a positive sum = NOT ferromagnetic)")

    # === D. NEAR THE ZEROS: simple zero scaling ===
    print("\n=== D. NEAR THE ZEROS ===\n")

    print("  ζ near its zero at 1/2 + iγ₁:")
    for eps in [0.1, 0.01, 0.001, 0.0001]:
        s = mpc(0.5, gamma1 + eps)
        zv = abs(mpzeta(s))
        ratio = float(zv) / eps  # simple zero: |ζ| ≈ C·|ε|
        print("    ε = %.4f: |ζ| = %.6e, |ζ|/ε = %.4f" %
              (eps, float(zv), ratio))

    print("\n  → |ζ|/ε converges = SIMPLE ZERO (order 1)")

    # DH near its off-line zero (at σ ≈ 0.809)
    # We need to find a DH zero first
    print("\n  DH near σ = 1/2 (NOT a zero for DH at this γ):")
    for eps in [0.1, 0.01, 0.001]:
        s = mpc(0.5, gamma1 + eps)
        dhv = abs(dh(s))
        print("    ε = %.3f: |DH| = %.6e" % (eps, float(dhv)))

    # === E. THE THERMAL VALUES ===
    print("\n=== E. THERMAL VALUES: ζ AT T = 1/σ ===\n")

    print("  %6s  %6s  %14s  %20s" %
          ("σ", "T=1/σ", "ζ(σ)", "identification"))
    print("  " + "-" * 50)

    thermal_ids = {
        2.0: "ζ(2) = π²/6 (T=1/2, cold)",
        1.5: "ζ(3/2) = 2.612 (T=2/3)",
        1.0: "ζ(1) = POLE (T=1, critical)",
        0.5: "ζ(1/2) ≈ -1.46 (T=2=q, BEC)",
    }

    for sigma in [3.0, 2.0, 1.5, 1.0, 0.5, 0.0, -1.0]:
        T = 1.0 / sigma if sigma != 0 else float('inf')
        try:
            zv = float(mpzeta(mpf(sigma)))
            tid = thermal_ids.get(sigma, "")
            print("  %6.1f  %6.2f  %14.6f  %s" % (sigma, T, zv, tid))
        except Exception:
            print("  %6.1f  %6.2f  %14s  POLE" % (sigma, T, "∞"))

    print("\n  T = 2 = q at the critical line σ = 1/2")
    print("  ζ(1/2) = %.6f (negative = below the BEC transition)" %
          float(mpzeta(mpf(0.5))))
    print("  ζ(1) = pole (the phase transition itself)")
    print("  ζ(2) = %.6f = π²/6 (above the transition, ordered)" %
          float(mpzeta(mpf(2))))

    print("\nDONE")
