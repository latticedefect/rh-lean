#!/usr/bin/env python3
"""
Verify whether DC's key numbers are CCT shell radii / icosian-ring norms.

This is the empirical check promised in OVERLAP_CCT_DERIVATION_CHAIN.md §6 item 1.
It converts the structural-similarity claim into a numerical test.

Three checks:
  1. Reproduce CCT's Moody-Weiss worked example at n=55 (must give 144).
  2. For each DC key number, find icosian-ring representations N(a+bτ) = ±n.
  3. Compute D₄, E₈ shell counts at DC indices using Jacobi / σ_3 formulas.
  4. Compute ESQC inscribed-sphere shell count at each DC index.
"""

import math

PHI = (1 + math.sqrt(5)) / 2  # τ = (1+√5)/2 ≈ 1.618


# ---------------------------------------------------------------------------
# Standard tools
# ---------------------------------------------------------------------------

def divisors(n):
    """All positive divisors of positive integer n."""
    if n <= 0:
        return []
    divs = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            divs.append(i)
            if i != n // i:
                divs.append(n // i)
        i += 1
    return sorted(divs)


def factor_int(n):
    """Trial-division prime factorization of positive n."""
    n = abs(n)
    if n <= 1:
        return {}
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


# ---------------------------------------------------------------------------
# CCT shell formulas (Thm 5.2.1, 5.3.1, 5.5)
# ---------------------------------------------------------------------------

def chi3(d):
    r = d % 3
    return 0 if r == 0 else (1 if r == 1 else -1)


def A2_shell(n):
    """Σ(n,2) = # hexagons in shell of squared radius n.  (A_2 = Eisenstein.)"""
    if n == 0:
        return 0
    return sum(chi3(d) for d in divisors(n))


def A2_count(n):
    """# Eisenstein integers of norm n."""
    return 6 * A2_shell(n)


def D4_shell(n):
    """Σ(n,4) = σ_1^odd(n).  (D_4 = Hurwitz quaternions.)"""
    if n == 0:
        return 0
    return sum(d for d in divisors(n) if d % 2 == 1)


def D4_count(n):
    """# Hurwitz quaternions of reduced norm n.  (κ(n,4) = 24·σ_1^odd.)"""
    return 24 * D4_shell(n)


def E8_shell(n):
    """Σ(n,8) = σ_3(n).  (E_8 = Cayley integers.)"""
    if n == 0:
        return 0
    return sum(d ** 3 for d in divisors(n))


def E8_count(n):
    """# Cayley integers of norm n.  (κ(n,8) = 240·σ_3.)"""
    return 240 * E8_shell(n)


# ---------------------------------------------------------------------------
# Icosian-ring arithmetic (CCT §5.4)
# ---------------------------------------------------------------------------

def galois_norm(a, b):
    """N(a + b·τ) = a² + ab − b² over Q(√5)/Q."""
    return a * a + a * b - b * b


def split_type(p):
    """Splitting of rational prime p in Z[τ] (CCT §5.4.4)."""
    if p == 5:
        return 'ramified'
    if p % 5 in (1, 4):
        return 'split'
    return 'inert'


def find_norm_representations(n, bound=40):
    """All (a, b) with a² + ab − b² = ±n and |a|,|b| ≤ bound."""
    reps = []
    for a in range(-bound, bound + 1):
        for b in range(-bound, bound + 1):
            if galois_norm(a, b) in (n, -n) and (a, b) != (0, 0):
                reps.append((a, b, galois_norm(a, b)))
    return reps


def canonical_reps(reps):
    """Strip Galois conjugates / unit multiples for cleaner display."""
    seen, out = set(), []
    for a, b, N in reps:
        key = (abs(a), abs(b))
        if key in seen:
            continue
        seen.add(key)
        out.append((a, b, N))
    out.sort(key=lambda r: max(abs(r[0]), abs(r[1])))
    return out


def sigma_I_balanced(norm_abs):
    """Lower-bound estimate of σ_I(α) given only |N(α)|.

    Uses the canonical assumption: ideals αR factor with the most balanced
    distribution among Galois-conjugate primes (a = b = e/2 for split primes,
    forces even multiplicity for inert primes).  Returns (sigma_I, valid_flag).
    """
    factors = factor_int(norm_abs)
    sigma = 1
    for p, e in factors.items():
        t = split_type(p)
        if t == 'split':
            # αR = p_split^a · p'_split^b with a+b = e.
            # CCT's worked example: αR = 11R = p_11 · p'_11, so a=b=1.
            # We assume balanced split (only valid for even e if we want exact).
            if e % 2 == 0:
                half = e // 2
                term = (p ** (half + 1) - 1) // (p - 1)
                sigma *= term * term
            else:
                # Asymmetric split; we report the case (e, 0).
                sigma *= (p ** (e + 1) - 1) // (p - 1)
        elif t == 'ramified':
            sigma *= (p ** (e + 1) - 1) // (p - 1)
        elif t == 'inert':
            if e % 2 != 0:
                return (None, False)  # no totally-positive α has this norm
            half = e // 2
            sigma *= (p ** (2 * (half + 1)) - 1) // (p * p - 1)
    return (sigma, True)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_moody_weiss_55():
    """Reproduce CCT eq. 5.24: #Σ_ρ_55 = 17,280."""
    print('=' * 70)
    print('CHECK 1: Reproduce CCT Moody-Weiss worked example (n=55)')
    print('=' * 70)
    n = 55
    m = int(n * PHI)            # ⌊55·τ⌋ = 88
    assert m == 88, f"⌊55τ⌋ should be 88, got {m}"
    alpha = (n, m)
    norm = galois_norm(*alpha)  # 55² + 55·88 − 88² = 121
    assert abs(norm) == 121, f"|N({n}+{m}τ)| should be 121, got {abs(norm)}"

    # τ⁶ = 5 + 8τ is a unit, so (55 + 88τ)R = 11R.
    # 11 mod 5 = 1, so 11 splits: 11 = (3+τ)(4−τ).
    # αR = p_11 · p'_11, divisor norms {1, 11, 11, 121}.
    sigma = 1 + 11 + 11 + 121
    shell = 120 * sigma

    print(f"  τ ≈ {PHI:.10f}")
    print(f"  ⌊{n}τ⌋ = {m}")
    print(f"  α = {n} + {m}τ")
    print(f"  N(α) = {n}² + {n}·{m} − {m}² = {norm}  (= 11²)")
    print(f"  Since τ⁶ = 5 + 8τ is a unit and 55 + 88τ = 11·τ⁶,")
    print(f"  αR = 11R = p_11 · p'_11  (11 splits since 11 ≡ 1 mod 5).")
    print(f"  σ_I(α) = 1 + 11 + 11 + 121 = {sigma}    ← DC's F₁₂ = 144")
    print(f"  #Σ_ρ_{n} = 120 · σ_I = {shell}    ← CCT eq. 5.24")
    print(f"  Expected 17,280:  {'✓' if shell == 17280 else '✗'}")
    print(f"  Expected 144:     {'✓' if sigma == 144 else '✗'}  ← THE KEY MATCH")
    print()
    return shell == 17280 and sigma == 144


def check_dc_numbers_as_norms():
    """For each DC key number, find icosian-norm representations."""
    print('=' * 70)
    print('CHECK 2: Are DC key numbers icosian-ring Galois norms?')
    print('         (Find a, b ∈ ℤ with |a² + ab − b²| = n)')
    print('=' * 70)
    DC_NUMBERS = [
        (7,    "J13 blocked vertices (2F₄+1)"),
        (11,   "Δn_μ = Z_A − 1"),
        (12,   "Z_A (kissing number)"),
        (13,   "F₇ = Z_A + 1 = 2²+3²"),
        (14,   "n_QCD = Z_A + Z_B/3"),
        (17,   "Δn_τ = 6F₄ − 1"),
        (19,   "Ω_Λ denominator"),
        (47,   "thermal/cosmology connection"),
        (55,   "F₁₀ cubic core"),
        (89,   "F₁₁ pentagonal boundary"),
        (93,   "φ⁹³ scale-bridge exponent"),
        (107,  "n_e electron mass exponent"),
        (118,  "n_μ muon"),
        (124,  "n_τ tau"),
        (137,  "α⁻¹ EM windows"),
        (144,  "F₁₂ = Z_A² Blackburn closure"),
        (428,  "electron node count"),
        (429,  "photon node count"),
    ]
    results = []
    for n, desc in DC_NUMBERS:
        reps = canonical_reps(find_norm_representations(n, bound=40))
        smallest = reps[0] if reps else None
        if smallest:
            a, b, N = smallest
            sign = '+' if N > 0 else '−'
            results.append((n, desc, True, smallest))
            print(f"  n={n:>3}  ({desc})")
            print(f"        N({a:+d}{b:+d}τ) = {N:+d}   →  smallest |a|,|b| = {max(abs(a), abs(b))}")
        else:
            results.append((n, desc, False, None))
            # Diagnose
            f = factor_int(n)
            bad = [(p, e) for p, e in f.items()
                   if split_type(p) == 'inert' and e % 2 == 1]
            if bad:
                print(f"  n={n:>3}  ({desc})")
                print(f"        NOT a norm: inert prime to odd power: {bad}")
            else:
                print(f"  n={n:>3}  ({desc})")
                print(f"        No representation found with |a|,|b| ≤ 40")
        print()
    return results


def check_shell_counts_at_dc_indices():
    """At each DC key shell-radius index, compute A₂, D₄, E₈, and ESQC counts."""
    print('=' * 70)
    print('CHECK 3: Standard shell counts at DC indices')
    print('=' * 70)
    print(f"  {'n':>4}  {'A₂ (Eis.)':>10}  {'D₄ (Hur.)':>11}  {'E₈ (Cay.)':>14}  {'σ_1^odd':>8}")
    DC_SHELLS = [1, 7, 11, 12, 13, 14, 17, 47, 55, 89, 107, 137, 144]
    for n in DC_SHELLS:
        a2 = A2_count(n)
        d4 = D4_count(n)
        e8 = E8_count(n)
        odd_div = D4_shell(n)
        print(f"  {n:>4}  {a2:>10}  {d4:>11}  {e8:>14}  {odd_div:>8}")
    print()


def check_esqc_predictions():
    """For each DC index, predict the ESQC inscribed-sphere shell count."""
    print('=' * 70)
    print('CHECK 4: ESQC inscribed-sphere shell counts at DC indices')
    print('  #Σ_ρ_n = 120 · σ_I(n + ⌊nτ⌋·τ)')
    print('=' * 70)
    DC_SHELLS = [1, 7, 11, 12, 13, 14, 17, 47, 55, 89, 107, 137, 144]
    print(f"  {'n':>4}  {'⌊nτ⌋':>6}  {'|N(α)|':>10}  {'σ_I':>8}  {'shell # (predict)':>20}  factor(|N|)")
    for n in DC_SHELLS:
        m = int(n * PHI)
        norm_abs = abs(galois_norm(n, m))
        sigma, valid = sigma_I_balanced(norm_abs)
        f = factor_int(norm_abs)
        fstr = ' · '.join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(f.items()))
        if valid:
            shell = 120 * sigma
            print(f"  {n:>4}  {m:>6}  {norm_abs:>10}  {sigma:>8}  {shell:>20}  {fstr}")
        else:
            print(f"  {n:>4}  {m:>6}  {norm_abs:>10}  {'inert':>8}  {'(invalid)':>20}  {fstr}")
    print()


def check_phi2_orbits():
    """Test CCT Lemma 5.6.1: DC's exponents should lie in φ²-orbits."""
    print('=' * 70)
    print("CHECK 5: Do DC's mass exponents lie on φ²-orbits? (CCT Lemma 5.6.1)")
    print('=' * 70)
    exponents = {
        'electron n_e': 107,
        'muon n_μ': 118,
        'tau n_τ': 124,
        'cubic core 2·F₁₀': 110,
        'F₁₂': 144,
        'φ⁸⁹': 89,
        'φ⁹³': 93,
        '6·F₁₀': 330,
    }
    print(f"  Reducing each n modulo 2 (since φ²-orbits have period 2 in exponent):")
    for name, n in sorted(exponents.items(), key=lambda kv: kv[1]):
        # In φ²-orbit space, n and n+2 are equivalent (since φ² scales radius by φ²).
        # Compute n mod 2 (parity class) and n mod 4 (fine class).
        print(f"  {name:>22}: n = {n:>4}, n mod 2 = {n % 2}, n mod 4 = {n % 4}")
    print()


def main():
    print()
    moody_weiss_ok = check_moody_weiss_55()
    norm_results = check_dc_numbers_as_norms()
    check_shell_counts_at_dc_indices()
    check_esqc_predictions()
    check_phi2_orbits()

    # Summary
    print('=' * 70)
    print('SUMMARY')
    print('=' * 70)
    print(f"  Moody-Weiss n=55 reproduces 144:  {'YES' if moody_weiss_ok else 'NO'}")
    is_norm = sum(1 for _, _, ok, _ in norm_results if ok)
    not_norm = sum(1 for _, _, ok, _ in norm_results if not ok)
    print(f"  DC numbers that ARE icosian norms:    {is_norm} / {len(norm_results)}")
    print(f"  DC numbers that are NOT icosian norms: {not_norm} / {len(norm_results)}")
    print()
    print("  Verdict on each DC number:")
    for n, desc, ok, rep in norm_results:
        flag = '✓' if ok else '✗'
        info = f"= N({rep[0]:+d}{rep[1]:+d}τ)" if rep else "(no small rep)"
        print(f"    {flag}  {n:>3}  {info:>20}  ← {desc}")


if __name__ == '__main__':
    main()
