#!/usr/bin/env sage
# 193_walk_ratio_running.sage
# Does N_{B_k}/240 at different k trace the RG flow?
# Test at k ∈ {2,3,5,6,7,10,11,13,15,30} as suggested.
# If 3/5 = GUT unification, other k should give the RUNNING couplings.

from sage.all import *

p = 167; q = 2; H = 15
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
eigs = [float(e) for e in B.eigenvalues()]

# Bass-Hashimoto Chebyshev polynomials
Rx = PolynomialRing(QQ, 'x')
x = Rx.gen()
p_cheb = [Rx(1), x]
for k in range(2, 35):
    p_cheb.append(x * p_cheb[-1] - q * p_cheb[-2])

NB = {}
for k in range(35):
    NB[k] = int(round(sum(float(p_cheb[k](e)) for e in eigs)))

print("="*72)
print("193 — WALK RATIO RUNNING: does N_{B_k}/240 trace the RG flow?")
print("="*72)

# Full table
test_k = [2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 20, 24, 30]
print(f"\n{'k':>4} | {'N_{{B_k}}':>10} | {'N/240':>12} | {'decimal':>10} | notes")
print("-"*65)
for k in test_k:
    nbk = NB[k]
    frac = QQ(nbk) / 240
    dec = float(frac)
    notes = ""
    if dec == 0.6: notes = "3/5 = n_c/S = GUT hypercharge⁻¹"
    elif abs(dec - 1.0/12) < 0.001: notes = "≈ 1/Z_A"
    elif abs(dec - 1.0/4) < 0.001: notes = "≈ 1/σ₁"
    print(f"{k:>4} | {nbk:>10} | {str(frac):>12} | {dec:>10.6f} | {notes}")

# The ratio at squarefree k vs prime-power k
print(f"\nSquarefree k:")
for k in [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 30]:
    print(f"  k={k:>2}: N/240 = {float(QQ(NB[k])/240):>10.6f} ({QQ(NB[k])/240})")

print(f"\nPrime power k:")
for k in [4, 8, 9]:
    print(f"  k={k:>2}: N/240 = {float(QQ(NB[k])/240):>10.6f} ({QQ(NB[k])/240})")

# The prediction: does the ratio RUN like a coupling constant?
# At GUT (k=6): 3/5 = 0.600
# At lower k: should approach α_em(M_Z) ~ 1/137 / (something)
# At higher k: should approach α_em(0) ~ 1/137

# Plot the trend
print(f"\nRatio trend (does it run?):")
print(f"{'k':>4} | {'N/240':>10} | bar")
print("-"*40)
for k in range(2, 16):
    nbk = NB[k]
    ratio = float(QQ(nbk) / 240)
    bar_len = int(abs(ratio) * 20) if abs(ratio) < 5 else 99
    bar = "+" * bar_len if ratio > 0 else "-" * bar_len
    print(f"{k:>4} | {ratio:>10.4f} | {bar}")

# Key question: is k=6 a FIXED POINT of some operation?
# k=6 = Z_B = FCC interface coordination.
# k=6 = lcm(2,3) = the first composite of the two smallest primes.
# At k=6: the Hecke operator T_6 = T_2 · T_3 - T_1 (Hecke multiplicativity)
# Wait: for weight 2 Hecke operators, T_6 ≠ T_2·T_3 (that's T_6 = T_2·T_3 only
# if gcd(2,3) = 1, which it is). So T_6 = T_2·T_3 for the Hecke algebra at level 167.
# This means N_{B_6} comes from the PRODUCT of T_2 and T_3 actions.

# Verify: does Tr(p_6(B)) = some function of Tr(p_2(B)) and Tr(p_3(B))?
print(f"\nHecke multiplicativity at k=6:")
print(f"  N_{{B_2}} = {NB[2]}, N_{{B_3}} = {NB[3]}")
print(f"  N_{{B_6}} = {NB[6]}")
print(f"  N_{{B_2}} · N_{{B_3}} = {NB[2] * NB[3]}")
print(f"  (N_2·N_3 = {NB[2]*NB[3]} ≠ N_6 = {NB[6]})")
print(f"  BUT: Hecke multiplicativity is about eigenvalues, not traces.")
print(f"  For each eigenvalue λ: p_6(λ) = p_2(λ)·p_3(λ) - q·p_1(λ)")
# Actually p_6(x) = p_2(x)·p_3(x) - q^something... no.
# The Chebyshev recursion: p_k = x·p_{k-1} - q·p_{k-2}
# p_6 = x·p_5 - q·p_4. Not p_2·p_3.
# The Hecke relation for coprime m,n: T_{mn} = T_m · T_n
# But p_{mn}(x) ≠ p_m(x)·p_n(x) in general (these are Chebyshev, not multiplicative).

# Check: p_2(x) = x^2 - 2q = x^2 - 4
# p_3(x) = x^3 - 3qx = x^3 - 6x
# p_2·p_3 = (x^2-4)(x^3-6x) = x^5 - 6x^3 - 4x^3 + 24x = x^5 - 10x^3 + 24x
# p_6 = x·p_5 - 2·p_4
# p_4 = x·p_3 - 2·p_2 = x(x^3-6x) - 2(x^2-4) = x^4-6x^2-2x^2+8 = x^4-8x^2+8
# p_5 = x·p_4 - 2·p_3 = x(x^4-8x^2+8)-2(x^3-6x) = x^5-8x^3+8x-2x^3+12x = x^5-10x^3+20x
# p_6 = x(x^5-10x^3+20x)-2(x^4-8x^2+8) = x^6-10x^4+20x^2-2x^4+16x^2-16
#      = x^6-12x^4+36x^2-16
# But p_2·p_3 = x^5-10x^3+24x ≠ p_6.
# So p_6 ≠ p_2·p_3. The Chebyshev polynomials are NOT multiplicative.

# What IS multiplicative: the Hecke eigenvalues a_n(f) for a newform f.
# a_6(f) = a_2(f)·a_3(f) for gcd(2,3)=1.
# But N_{B_6} = Tr(p_6(B)) = sum p_6(λ_i), summed over ALL eigenvalues.
# This is not the product of a_2 and a_3 for individual eigenforms.

# The 3/5 ratio is specific to the TRACE of p_6 over the full spectrum,
# not to individual eigenforms.
print(f"\n  p_6(x) = {p_cheb[6]}")
print(f"  p_2(x)·p_3(x) = {p_cheb[2]*p_cheb[3]}")
print(f"  These are different polynomials.")
print(f"  The 3/5 ratio is a property of the TRACE of p_6 over the full")
print(f"  B_2(167) spectrum, not of individual Hecke eigenvalues.")
