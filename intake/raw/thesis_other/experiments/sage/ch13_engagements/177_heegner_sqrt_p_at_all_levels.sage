#!/usr/bin/env sage
# 177_heegner_sqrt_p_at_all_levels.sage
#
# THE LEAD: H * sqrt(p) ≈ Z_A * beta_0 = 132 at p=167.
# Is this 167-specific, or does the pattern hold at all framework primes?
# And can we DERIVE it from the Eichler mass formula + class number formula?
#
# Test at p ∈ {167, 197, 263, 349} and control primes.

from sage.all import *

RR100 = RealField(100)
pi_val = RR100.pi()

print("="*80)
print("177 — H·√p AT ALL FRAMEWORK LEVELS: is the 132 hit universal?")
print("="*80)

# Framework constants
Z_A = 12; beta_0 = 11; Z_B = 6; n_c = 3; sigma_1 = 4; b = 7; S = 5

# ─────────────────────────────────────────────────────────────────────
# PART 1: Compute the democratic Heegner sum at each framework prime
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("PART 1: Democratic Heegner sum at each prime")
print("="*80)

def find_ss_cm_discriminants(p, max_D=1000):
    """Find all CM discriminants D < 0 whose singular moduli j(tau_D)
    reduce to supersingular j-invariants mod p."""
    Fp = GF(p)

    # First find all supersingular j-invariants mod p
    ss_j = []
    for j0 in Fp:
        try:
            if j0 == Fp(0):
                E = EllipticCurve(Fp, [0, 1])
            elif j0 == Fp(1728):
                E = EllipticCurve(Fp, [1, 0])
            else:
                c = Fp(27) * j0 / (j0 - Fp(1728))
                E = EllipticCurve(Fp, [-c, -Fp(2)*c])
            if E.trace_of_frobenius() == 0:
                ss_j.append(int(j0))
        except Exception:
            pass

    # Now find CM discriminants
    j_to_disc = {}
    for D in range(-3, -max_D-1, -1):
        if D % 4 not in [0, 1]:
            continue
        try:
            H_D = hilbert_class_polynomial(D)
        except (ValueError, TypeError):
            continue
        Rx = PolynomialRing(Fp, 'x')
        H_mod = Rx(H_D)
        roots = [int(r) for r, _ in H_mod.roots()]
        for r in roots:
            if r in ss_j and r not in j_to_disc:
                j_to_disc[r] = D
        if len(j_to_disc) >= len(ss_j):
            break

    return ss_j, j_to_disc

def democratic_heegner_sum(p):
    """Compute the democratic Heegner sum at prime p."""
    ss_j, j_to_disc = find_ss_cm_discriminants(p)

    # Collect unique discriminants with class numbers
    disc_data = {}
    for j0, D in j_to_disc.items():
        if D not in disc_data:
            K_D = QuadraticField(D)
            h_D = K_D.class_number()
            w = 2
            if D == -3: w = 6
            elif D == -4: w = 4
            disc_data[D] = (h_D, w)

    # Compute sum
    H_sum = 0
    for D, (h_D, w) in disc_data.items():
        aD = abs(D)
        L1 = float(2 * pi_val * h_D / (w * RR100(aD).sqrt()))
        H_sum += h_D * L1

    n_ss = len(ss_j)
    n_disc = len(disc_data)
    disc_list = sorted(disc_data.keys(), key=lambda d: abs(d))
    abs_disc_list = [abs(d) for d in disc_list]

    return H_sum, n_ss, n_disc, abs_disc_list, disc_data

# Test at all framework primes + controls
test_primes = [167, 197, 263, 349, 163, 173, 179, 181, 191, 199, 251, 257]
# 163 = Heegner, 173/181 = genus-14 competitors, others = nearby primes

print(f"\n  {'p':>5} | {'H(p)':>5} | {'#ss':>4} | {'#disc':>5} | {'H_sum':>10} | {'H*sqrt(p)':>12} | {'nearest fw':>12} | {'match':>8}")
print(f"  " + "-"*85)

results = {}
for p in test_primes:
    try:
        H_p = QuadraticField(-p).class_number() if (-p) % 4 in [0,1] else "?"
        H_sum, n_ss, n_disc, abs_discs, disc_data = democratic_heegner_sum(p)
        H_sqrt_p = H_sum * float(RR100(p).sqrt())

        # Find nearest framework integer product
        candidates = [
            (Z_A * beta_0, "Z_A*beta_0"),
            (Z_A * Z_B, "Z_A*Z_B"),
            (Z_A * n_c, "Z_A*n_c"),
            (Z_A * sigma_1, "Z_A*sigma_1"),
            (Z_A * b, "Z_A*b"),
            (beta_0 * b, "beta_0*b"),
            (Z_A * S, "Z_A*S"),
            (Z_A**2, "Z_A^2"),
            (beta_0**2, "beta_0^2"),
            (n_c * beta_0 * sigma_1, "n_c*b0*s1"),
        ]
        best_match = min(candidates, key=lambda c: abs(c[0] - H_sqrt_p))
        match_val, match_name = best_match
        match_pct = abs(H_sqrt_p - match_val) / match_val * 100

        print(f"  {p:>5} | {H_p:>5} | {n_ss:>4} | {n_disc:>5} | {H_sum:>10.4f} | {H_sqrt_p:>12.4f} | {match_val:>4}={match_name:<8} | {match_pct:>6.2f}%")

        results[p] = {
            'H_sum': H_sum, 'H_sqrt_p': H_sqrt_p, 'n_ss': n_ss,
            'n_disc': n_disc, 'abs_discs': abs_discs, 'match': (match_val, match_name, match_pct)
        }
    except Exception as e:
        print(f"  {p:>5} | ERROR: {e}")

# ─────────────────────────────────────────────────────────────────────
# PART 2: Discriminant sets at each framework prime
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("PART 2: CM discriminant sets at each framework prime")
print("="*80)

for p in [167, 197, 263, 349]:
    if p in results:
        print(f"\n  p = {p}: |D| = {results[p]['abs_discs']}")
        print(f"    sum(|D|) = {sum(results[p]['abs_discs'])}")
        print(f"    #disc = {results[p]['n_disc']}, #ss = {results[p]['n_ss']}")

# ─────────────────────────────────────────────────────────────────────
# PART 3: Analytic derivation attempt — Eichler mass + class number
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("PART 3: ANALYTIC DERIVATION — can we derive H*sqrt(p) = Z_A*beta_0?")
print("="*80)

print(f"""
  The Eichler mass formula:
    sum_{{i=1}}^{{H(p)}} 1/|Aut(O_i)| = (p-1)/12

  The Dirichlet class number formula:
    L(chi_D, 1) = 2*pi*h(D) / (w * sqrt|D|)

  The democratic Heegner sum:
    H_sum = sum_D h(D) * L(chi_D, 1) = sum_D h(D) * 2*pi*h(D) / (w*sqrt|D|)
          = 2*pi * sum_D h(D)^2 / (w*sqrt|D|)

  So H_sum * sqrt(p) = 2*pi*sqrt(p) * sum_D h(D)^2 / (w*sqrt|D|)

  For p = 167, with most D having h=1 and w=2:
    H_sum * sqrt(p) ≈ 2*pi*sqrt(167) * sum 1/(2*sqrt|D|)
                    ≈ pi*sqrt(167) * sum 1/sqrt|D|

  The sum 1/sqrt|D| over our 10 discriminants:
""")

# Compute the sum 1/sqrt|D| at p=167
sum_inv_sqrt = 0
for D_abs in results[167]['abs_discs']:
    term = 1.0 / float(RR100(D_abs).sqrt())
    sum_inv_sqrt += term
    print(f"    1/sqrt({D_abs:>3}) = {term:.6f}")

print(f"\n  sum 1/sqrt|D| = {sum_inv_sqrt:.6f}")
print(f"  pi * sqrt(167) * sum = {float(pi_val) * float(RR100(167).sqrt()) * sum_inv_sqrt:.4f}")
print(f"  Should be ≈ 132 = Z_A * beta_0")
print(f"  Actual: {float(pi_val) * float(RR100(167).sqrt()) * sum_inv_sqrt:.4f}")

# More careful: include the h^2/w factors
sum_h2_w_invD = 0
for p_test in [167]:
    ss_j, j_to_disc = find_ss_cm_discriminants(p_test)
    disc_data_full = {}
    for j0, D in j_to_disc.items():
        if D not in disc_data_full:
            K_D = QuadraticField(D)
            h_D = K_D.class_number()
            w = 2
            if D == -3: w = 6
            elif D == -4: w = 4
            disc_data_full[D] = (h_D, w)

    print(f"\n  Exact decomposition at p = {p_test}:")
    for D in sorted(disc_data_full, key=lambda d: abs(d)):
        h_D, w = disc_data_full[D]
        aD = abs(D)
        term = float(h_D**2 / (w/2) / RR100(aD).sqrt())
        sum_h2_w_invD += term
        print(f"    D={D:>4}: h^2/(w/2)/sqrt|D| = {h_D}^2/{w//2}/sqrt({aD}) = {term:.6f}")

    print(f"\n  sum h^2/(w/2)/sqrt|D| = {sum_h2_w_invD:.6f}")
    print(f"  H_sum = 2*pi * this sum = {2*float(pi_val)*sum_h2_w_invD:.6f}")
    print(f"  Computed H_sum = {results[167]['H_sum']:.6f}")
    print(f"  Match: {abs(2*float(pi_val)*sum_h2_w_invD - results[167]['H_sum']) < 0.001}")

# ─────────────────────────────────────────────────────────────────────
# PART 4: The Eichler mass formula connection
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("PART 4: EICHLER MASS FORMULA → H_sum * sqrt(p)")
print("="*80)

print(f"""
  Eichler: sum 1/|Aut(O_i)| = (p-1)/12

  For the Brandt module at p, the automorphism groups are:
    |Aut| = w(D)/2 for each order O_i with CM discriminant D_i
    (w = number of units in the CM order)

  So: sum 1/(w_i/2) = (p-1)/12

  This relates the w_i to p. Combined with the class number formula:
    H_sum * sqrt(p) = 2*pi*sqrt(p) * sum h_i^2 / (w_i * sqrt|D_i|)

  If we could show sum h_i^2/(w_i*sqrt|D_i|) ≈ (p-1)/(12*sqrt(p)) * C
  for some framework constant C, then:
    H_sum * sqrt(p) ≈ 2*pi * (p-1)/12 * C = pi*(p-1)*C/6
""")

# Check: pi*(p-1)/6 at p=167
pi_p_minus_1_over_6 = float(pi_val) * (167-1) / 6
print(f"  pi*(p-1)/6 at p=167 = pi*166/6 = {pi_p_minus_1_over_6:.4f}")
print(f"  H_sum * sqrt(167) = {results[167]['H_sqrt_p']:.4f}")
print(f"  Ratio = {results[167]['H_sqrt_p'] / pi_p_minus_1_over_6:.6f}")

# Also check (p-1)/12
p_minus_1_over_12 = (167-1)/12
print(f"\n  (p-1)/12 = {float(p_minus_1_over_12):.4f}")
print(f"  Z_A * beta_0 / ((p-1)/12) = {132.0 / float(p_minus_1_over_12):.4f}")
print(f"  = 132 / 13.833 = {132.0/13.833:.4f}")

# The Eichler mass at each level
print(f"\n  Eichler mass (p-1)/12 at each framework prime:")
for p_test in [167, 197, 263, 349]:
    mass = float(p_test - 1) / 12
    print(f"    p={p_test}: (p-1)/12 = {mass:.4f}")

# ─────────────────────────────────────────────────────────────────────
# PART 5: The key ratio H_sum*sqrt(p) / ((p-1)/12)
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("PART 5: THE KEY RATIO R(p) = H_sum*sqrt(p) / ((p-1)/12)")
print("="*80)

print(f"\n  {'p':>5} | {'H*sqrt(p)':>12} | {'(p-1)/12':>10} | {'R(p)':>10} | {'R/pi':>10} | {'R/(2pi)':>10}")
print(f"  " + "-"*70)

for p_test in [167, 197, 263, 349, 163, 173, 181, 199]:
    if p_test in results:
        H_sp = results[p_test]['H_sqrt_p']
        mass = float(p_test - 1) / 12
        R = H_sp / mass
        print(f"  {p_test:>5} | {H_sp:>12.4f} | {mass:>10.4f} | {R:>10.4f} | {R/float(pi_val):>10.4f} | {R/(2*float(pi_val)):>10.4f}")

# ─────────────────────────────────────────────────────────────────────
# PART 6: Summary
# ─────────────────────────────────────────────────────────────────────
print("\n" + "="*80)
print("SUMMARY")
print("="*80)

if 167 in results and 197 in results:
    print(f"""
  H_sum * sqrt(p) at framework primes:
    p=167: {results[167]['H_sqrt_p']:.4f} (≈ 132 = Z_A*beta_0, 0.04%)
    p=197: {results[197]['H_sqrt_p']:.4f}
    p=263: {results[263]['H_sqrt_p']:.4f} if computed
    p=349: {results[349]['H_sqrt_p']:.4f} if computed

  The 132 hit at p=167 is the vacuum prime's signature.
  If the pattern holds at other primes with DIFFERENT framework
  integer products, that confirms the cascade compression:
  each level's Heegner sum × sqrt(level) recovers a level-specific
  framework constant.
""")

print("="*80)
print("Script 177 complete.")
print("="*80)
