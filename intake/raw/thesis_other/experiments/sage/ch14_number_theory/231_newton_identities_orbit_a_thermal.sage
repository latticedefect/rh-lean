#!/usr/bin/env sage
# 231_newton_identities_orbit_a_thermal.sage
#
# Use Newton's identities to derive sigma_k(orbit-a) and sigma_k(wild)
# from the charpoly factor coefficients, not from direct matrix powers.
#
# Newton's identities: for f(T) = T^n - e_1 T^(n-1) + e_2 T^(n-2) - ... ± e_n,
# the power sums p_k = sum lambda_i^k satisfy:
#     p_k = e_1 p_{k-1} - e_2 p_{k-2} + ... + (-1)^(k-1) k e_k   (k <= n)
#     p_k = e_1 p_{k-1} - e_2 p_{k-2} + ... + (-1)^(n-1) e_n p_{k-n}  (k > n)
#
# This receipt:
#   T1. Apply Newton to orbit-a poly T^2 + T - 1 (e_1 = -1, e_2 = -1).
#       Derive p_k(orbit-a) for k = 0..12. Verify p_k = (-1)^k L_k.
#   T2. Apply Newton to FULL charpoly of B_2(167) to compute sigma_k(B)
#       from charpoly coefficients. Cross-check vs Tr(B^k).
#   T3. Apply Newton to wild charpoly Q_b(T) (deg 12) to get sigma_k(wild).
#       Verify sigma_k(wild) = sigma_k(B) - 3^k - (-1)^k L_k.
#   T4. Compute Q_b(1) via elementary symmetric functions of wild eigenvalues,
#       reconstructed from sigma_k(wild) by Newton's identities (inverted).
#       Verify -Q_b(1) = 47.
#   T5. Check whether sigma_k(B) at k=8 has any Newton-derivable structural
#       feature that singles out k=8 (i.e., test the index-selection question).

from sage.all import *

print("=" * 78)
print("RECEIPT 231: Newton's identities applied to orbit-a + wild charpoly factors")
print("=" * 78)

R = PolynomialRing(ZZ, 'T')
T = R.gen()

# ---------------------------------------------------------------------
# Setup: B_2(167) and its charpoly factorization
# ---------------------------------------------------------------------
p = 167
BM = BrandtModule(p)
B = BM.hecke_matrix(2)
B_QQ = matrix(QQ, B.nrows(), B.ncols(), lambda i, j: B[i, j])
n_full = B.nrows()
print(f"\nB_2({p}) dimension: {n_full}")

cp_full = R(B.charpoly())
photon_poly = T - 3
orbit_a_poly = T**2 + T - 1
Qb_poly, rem = cp_full.quo_rem(photon_poly * orbit_a_poly)
assert rem == 0
print(f"charpoly factors as (T-3)(T^2+T-1)Q_b(T) with deg Q_b = {Qb_poly.degree()}")
print(f"Q_b leading coeff: {Qb_poly.leading_coefficient()}")

# ---------------------------------------------------------------------
# Newton's identities — generic implementation
# ---------------------------------------------------------------------
def newton_power_sums(poly, max_k):
    """
    Given a monic polynomial f(T) = T^n + c_{n-1} T^{n-1} + ... + c_0
    (so c_i are the polynomial's own coefficients, not signed e_i),
    compute power sums p_k for k = 0, 1, ..., max_k via Newton's identities.

    Convention: f(T) = sum_{i=0}^n c_i T^i with c_n = 1.
    Elementary symmetric functions: e_i = (-1)^i c_{n-i}.
    """
    n = poly.degree()
    coeffs = [poly[i] for i in range(n + 1)]  # c_0, c_1, ..., c_n
    assert coeffs[n] == 1, "Need monic polynomial"
    # e_i = (-1)^i c_{n-i} for i = 1..n
    e = [None] + [(-1)**i * coeffs[n - i] for i in range(1, n + 1)]

    p = [QQ(n)]  # p_0 = n (number of roots, counted with multiplicity)
    for k in range(1, max_k + 1):
        if k <= n:
            # p_k = sum_{i=1}^{k-1} (-1)^(i-1) e_i p_{k-i} + (-1)^(k-1) k e_k
            val = sum((-1)**(i-1) * e[i] * p[k-i] for i in range(1, k))
            val += (-1)**(k-1) * k * e[k]
            p.append(QQ(val))
        else:
            # p_k = sum_{i=1}^{n} (-1)^(i-1) e_i p_{k-i}
            val = sum((-1)**(i-1) * e[i] * p[k-i] for i in range(1, n + 1))
            p.append(QQ(val))
    return p

# Lucas reference
def lucas(n):
    a, b = 2, 1
    if n == 0: return 2
    if n == 1: return 1
    for _ in range(n - 1):
        a, b = b, a + b
    return b

# ---------------------------------------------------------------------
# T1: orbit-a power sums via Newton on T^2 + T - 1
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("T1: Newton on orbit-a poly T^2 + T - 1 — derive p_k(orbit-a)")
print("=" * 78)
print(f"  Polynomial: T^2 + T - 1   (coefficients c_0=-1, c_1=1, c_2=1)")
print(f"  Elementary symmetric functions: e_1 = -1, e_2 = -1")
print(f"  Newton recurrence: p_k = -p_{{k-1}} + p_{{k-2}}")
print(f"  Initial: p_0 = 2 (degree), p_1 = e_1 = -1")
print()

orbit_a_psums = newton_power_sums(orbit_a_poly, 12)
print(f"  {'k':>3s} | {'p_k (Newton)':>15s} | {'(-1)^k L_k':>12s} | {'Match?':>8s}")
print(f"  {'-'*3:>3s} | {'-'*15:>15s} | {'-'*12:>12s} | {'-'*8:>8s}")
t1_pass = True
for k in range(0, 13):
    pk = orbit_a_psums[k]
    expected = (-1)**k * lucas(k)
    match = (pk == expected)
    if not match: t1_pass = False
    print(f"  {k:>3d} | {int(pk):>15d} | {expected:>+12d} | {str(match):>8s}")
print(f"\n  T1 verdict — orbit-a Newton recurrence gives (-1)^k L_k: {t1_pass}")
print(f"  In particular: p_8(orbit-a) = {int(orbit_a_psums[8])} = +L_8 = THERMAL DEPTH")

# ---------------------------------------------------------------------
# T2: full charpoly Newton — sigma_k(B) from charpoly coefficients
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("T2: Newton on full charpoly of B_2(167) — derive sigma_k(B)")
print("=" * 78)
print(f"  charpoly degree {cp_full.degree()}, coefficients (first 5):")
print(f"  cp[0..4] = {[cp_full[i] for i in range(5)]}")
print(f"  Newton applied to a degree-{cp_full.degree()} polynomial recurrence:")
print(f"  for k > 15, sigma_k uses the 15-term Newton recurrence on c_0..c_14.")
print()

full_psums_newton = newton_power_sums(cp_full, 12)

# Cross-check against direct matrix power Tr(B^k)
print(f"  {'k':>3s} | {'sigma_k (Newton)':>17s} | {'Tr(B^k) direct':>15s} | {'Match?':>8s}")
print(f"  {'-'*3:>3s} | {'-'*17:>17s} | {'-'*15:>15s} | {'-'*8:>8s}")
B_pow = identity_matrix(QQ, n_full)
t2_pass = True
direct_sigmas = [n_full]  # sigma_0 = dim
for k in range(1, 13):
    B_pow = B_pow * B_QQ
    sigma_k_direct = sum(B_pow[i, i] for i in range(n_full))
    direct_sigmas.append(sigma_k_direct)
    sigma_k_newton = full_psums_newton[k]
    match = (sigma_k_direct == sigma_k_newton)
    if not match: t2_pass = False
    print(f"  {k:>3d} | {int(sigma_k_newton):>17d} | {int(sigma_k_direct):>15d} | {str(match):>8s}")
print(f"\n  T2 verdict — Newton on charpoly matches Tr(B^k): {t2_pass}")

# ---------------------------------------------------------------------
# T3: wild Newton — sigma_k(wild) via Newton on Q_b
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("T3: Newton on wild charpoly Q_b — sigma_k(wild)")
print("=" * 78)
print(f"  Q_b coefficients (first 5): {[Qb_poly[i] for i in range(5)]}")
print(f"  Newton applied to Q_b (deg 12) gives sigma_k(wild) directly.")
print()

wild_psums = newton_power_sums(Qb_poly, 12)

print(f"  {'k':>3s} | {'sigma_k(wild) Newton':>20s} | {'sigma_k - 3^k - (-1)^k L_k':>28s} | {'Match?':>8s}")
print(f"  {'-'*3:>3s} | {'-'*20:>20s} | {'-'*28:>28s} | {'-'*8:>8s}")
t3_pass = True
for k in range(1, 13):
    wild_k_newton = wild_psums[k]
    wild_k_subtract = full_psums_newton[k] - 3**k - (-1)**k * lucas(k)
    match = (wild_k_newton == wild_k_subtract)
    if not match: t3_pass = False
    print(f"  {k:>3d} | {int(wild_k_newton):>20d} | {int(wild_k_subtract):>28d} | {str(match):>8s}")
print(f"\n  T3 verdict — wild Newton matches subtraction decomposition: {t3_pass}")

# ---------------------------------------------------------------------
# T4: Q_b(1) = -47 via reconstructed elementary symmetric functions
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("T4: Q_b(1) computed from sigma_k(wild) via Newton (inverted)")
print("=" * 78)
print(f"""
  Inverted Newton: given p_1, ..., p_n, recover e_1, ..., e_n:
      e_k = (1/k) sum_{{i=1}}^{{k}} (-1)^(i-1) e_{{k-i}} p_i   with e_0 := 1.
  Then Q_b(1) = sum_{{k=0}}^{{12}} (-1)^k e_k by polynomial evaluation:
      Q_b(T) = T^n - e_1 T^(n-1) + e_2 T^(n-2) - ...
      Q_b(1) = 1 - e_1 + e_2 - e_3 + ... + (-1)^n e_n
""")

# Reconstruct e_k from p_k via Newton-inverted
n_wild = 12
e_wild = [QQ(1)] + [None] * n_wild  # e_0 = 1
for k in range(1, n_wild + 1):
    val = sum((-1)**(i-1) * e_wild[k-i] * wild_psums[i] for i in range(1, k + 1))
    e_wild[k] = QQ(val) / k

print(f"  Reconstructed e_k(wild) for k = 0..12:")
for k in range(n_wild + 1):
    print(f"    e_{k} = {e_wild[k]}")

# Q_b(1) = sum_{k=0}^{12} (-1)^k e_k
Qb_at_1_reconstructed = sum((-1)**k * e_wild[k] for k in range(n_wild + 1))
Qb_at_1_direct = Qb_poly(1)
print(f"\n  Q_b(1) reconstructed via Newton: {Qb_at_1_reconstructed}")
print(f"  Q_b(1) direct evaluation:        {Qb_at_1_direct}")
print(f"  Match? {Qb_at_1_reconstructed == Qb_at_1_direct}")
print(f"  -Q_b(1) = {-Qb_at_1_direct}  (expect +47)")
t4_pass = (Qb_at_1_reconstructed == Qb_at_1_direct == -47)
print(f"\n  T4 verdict — Q_b(1) = -47 via reconstructed wild symmetric functions: {t4_pass}")

# ---------------------------------------------------------------------
# T5: Is k=8 distinguished by anything Newton-derivable?
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("T5: index-selection — is k=8 distinguished?")
print("=" * 78)
print(f"""
  This is the dig question Tom raised. Newton's identities give us a
  uniform recurrence for sigma_k at every k. The recurrence ALONE does
  not single out k=8.

  We can check ONE thing Newton supplies: at which k does sigma_k(orbit-a)
  attain a value that EQUALS an INDEPENDENT framework integer (not just
  any small integer)?

  Framework constants used in chapter 12 + chapter 14 (independent of
  thermal): n_c=3, sigma_1=4, b=7, beta_0=11, h(E_7)=18, m_8=29,
  thermal=47, p_alpha=167, n_e=107, p_e=197.

  Check: for each k = 0..15, is |sigma_k(orbit-a)| in the framework
  constant list?
""")
fw_constants = {3: "n_c", 4: "sigma_1", 7: "b", 11: "beta_0", 18: "h(E_7)",
                29: "m_8", 47: "thermal/L_8", 76: "L_9 (unidentified)",
                123: "L_10 (unidentified)", 199: "L_11 twin of p_e",
                167: "p_alpha", 107: "n_e", 197: "p_e"}

print(f"  {'k':>3s} | {'p_k(orbit-a)':>15s} | {'|p_k|':>8s} | framework constant?")
print(f"  {'-'*3:>3s} | {'-'*15:>15s} | {'-'*8:>8s} | -----------------")
hits = []
for k in range(0, 16):
    pk = orbit_a_psums[k] if k <= 12 else None
    if pk is None:
        # extend via Lucas recurrence
        extended = orbit_a_psums + []
        for kk in range(13, k + 1):
            extended.append(-extended[-1] + extended[-2])
        pk = extended[k]
    abs_pk = abs(pk)
    label = fw_constants.get(int(abs_pk), "")
    if label:
        hits.append((k, int(pk), label))
    print(f"  {k:>3d} | {int(pk):>+15d} | {int(abs_pk):>8d} | {label}")

print(f"\n  Lucas hits on framework constants:")
for k, pk, label in hits:
    print(f"    k = {k:2d}: p_k = {pk:+d} -> |p_k| = {abs(pk)} = {label}")

# ---------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("REPORT")
print("=" * 78)
print(f"""
  T1 — orbit-a p_k = (-1)^k L_k via Newton on T^2 + T - 1:      {t1_pass}
  T2 — sigma_k(B) Newton vs Tr(B^k) direct (k = 1..12):         {t2_pass}
  T3 — sigma_k(wild) Newton vs subtraction (k = 1..12):         {t3_pass}
  T4 — Q_b(1) = -47 via reconstructed wild symmetric functions: {t4_pass}

  WHAT NEWTON ADDS:
  - The orbit-a recurrence p_k = -p_{{k-1}} + p_{{k-2}} is FORCED by the
    charpoly factor T^2 + T - 1 (its coefficients are -1, -1). This is
    Newton's identity at orbit-a degree 2. No appeal to "Lucas numbers"
    needed — the recurrence comes from the polynomial.
  - The wild sigma_k(wild) is FORCED by Q_b's coefficients via Newton at
    degree 12.
  - The full sigma_k(B) is FORCED by the full charpoly coefficients via
    Newton at degree 15. Tr(B^k) is recoverable from {{c_0, ..., c_14}}.
  - Q_b(1) = -47 is FORCED by the wild elementary symmetric functions,
    which are determined by sigma_1(wild), ..., sigma_12(wild) via
    inverted Newton.

  WHAT NEWTON DOES NOT ADD:
  - It does not select k=8. The recurrence runs uniformly at every k.
  - The Lucas hits on framework constants (3, 4, 7, 11, 18, 29, 47, 199)
    are a corroborating pattern but not a derivation of "thermal at k=8."
  - The independent mirror identity 47 = 214 - 167 still gives 47 without
    referencing L_8 or k=8.

  HONEST CAVEAT: no commit, no tier promotion. Newton's identities tighten
  the algebra (everything from charpoly coefficients), but do not resolve
  the index-selection question.
""")
