# =============================================================================
# 140_geodesic_selection_all_levels.sage
# Does the BLOCKED/PRESENT partition generalize beyond level 167?
#
# At N=167, the geodesic selection rule partitions framework constants into
# BLOCKED (disc D is QNR mod 167) and PRESENT (D is QR mod 167).
# Question: is this partition SPECIFIC to 167, or does it appear at other
# framework-relevant levels? And what happens at ALL primes?
#
# The geodesic with trace t exists on X₀(N) iff (t²-4 | N) ≠ -1.
# We test: for each framework constant t, at which primes N is the
# geodesic blocked? What's the density? And crucially: does the
# BLOCKED/PRESENT partition at 167 match a structural pattern?
# =============================================================================

from sage.all import *

print("=" * 88)
print(" 140  GEODESIC SELECTION RULE — ALL LEVELS")
print("      Does the BLOCKED/PRESENT partition generalize beyond N=167?")
print("=" * 88)

# Framework trace-constants
fw = {
    3: 'n_c', 4: 'σ₁', 5: 'S', 6: 'Z_B', 7: 'b', 8: 'rank',
    12: 'Z_A', 13: 'N₊', 15: 'H(167)', 17: 'H(197)',
    23: 'H(263)', 29: 'H(349)', 34: 'σ₃', 137: 'α⁻¹', 144: 'NB₆', 167: 'p'
}

# §1 — The discriminants D = t² - 4 and their factorizations
print("\n§1 DISCRIMINANTS D = t² − 4:")
print(f"  {'t':>5} {'name':>8} {'D':>8} {'factored':>25} {'(D mod 4)':>10}")
for t in sorted(fw.keys()):
    D = t**2 - 4
    print(f"  {t:>5} {fw[t]:>8} {D:>8} {str(factor(D)):>25} {D % 4:>10}")

# §2 — At N=167: the selection rule
print(f"\n§2 AT N=167 (the framework level):")
blocked_167 = []
present_167 = []
for t in sorted(fw.keys()):
    D = t**2 - 4
    ks = kronecker_symbol(D, Integer(167))
    if ks == -1:
        blocked_167.append(t)
    else:
        present_167.append(t)
print(f"  BLOCKED: {blocked_167}")
print(f"  PRESENT: {present_167}")

# §3 — For each framework t, at which primes is the geodesic blocked?
print(f"\n§3 BLOCKING PRIMES — for each t, which primes N block geodesic(t)?")
print(f"  (primes up to 500 where (t²-4 | N) = -1)")
for t in [3, 7, 137]:
    D = t**2 - 4
    blocking = [p for p in primes(Integer(500)) if kronecker_symbol(D, p) == -1]
    density = len(blocking) / len(list(primes(Integer(500))))
    print(f"\n  t = {t:>3} ({fw[t]}), D = {D}:")
    print(f"    blocking primes (≤500): {blocking[:20]}{'...' if len(blocking)>20 else ''}")
    print(f"    count = {len(blocking)} / {len(list(primes(Integer(500))))} = {density:.3f}")
    print(f"    167 blocks? {Integer(167) in blocking}")

# §4 — The KEY question: is 167 special?
# Count how many primes N ≤ 1000 give the EXACT same BLOCKED/PRESENT partition
print(f"\n§4 UNIQUENESS — which primes N give the SAME partition as 167?")
target_blocked = set(blocked_167)
matches = []
for N in primes(Integer(1000)):
    bl = set()
    for t in sorted(fw.keys()):
        D = t**2 - 4
        if kronecker_symbol(D, N) == -1:
            bl.add(t)
    if bl == target_blocked:
        matches.append(int(N))

print(f"  Primes N ≤ 1000 with SAME blocked set as 167: {matches}")
print(f"  Count: {len(matches)}")

# §5 — What DEFINES the 167 partition? The discriminants are:
# blocked: D = 5(t=3), 45(t=7), 60(t=8), 140(t=12), 165(t=13), 285(t=17), 27885(t=167)
# present: D = 12(t=4), 21(t=5), 32(t=6), 221(t=15), 525(t=23), 837(t=29), 18765(t=137)
# For a prime N, t is blocked iff D = t²-4 is a QNR mod N
# This depends on D's prime factorization and quadratic reciprocity
print(f"\n§5 WHY THIS PARTITION — the quadratic character of D mod 167:")
for t in sorted(fw.keys()):
    D = t**2 - 4
    ks = kronecker_symbol(D, Integer(167))
    # Factor D and show the individual Legendre symbols
    D_factors = list(factor(D))
    individual = [(int(p), int(e), kronecker_symbol(p, Integer(167))) for p, e in D_factors]
    product = prod(pow(k, e % 2) for _, e, k in individual)
    status = "BLOCKED" if ks == -1 else "PRESENT"
    print(f"  t={t:>3}: D={D:>6} = {str(factor(D)):>20}, "
          f"(D|167) = {ks:>2} [{status}]")
    if len(D_factors) > 1 or D_factors[0][1] > 1:
        parts = " × ".join([f"({p}|167)^{e}={kronecker_symbol(p,Integer(167))}^{e}" for p, e, _ in individual])
        print(f"         decomposed: {parts}")

# §6 — The Legendre symbols of small primes mod 167
print(f"\n§6 LEGENDRE SYMBOLS OF SMALL PRIMES MOD 167:")
print(f"  (These determine ALL the blocking patterns)")
for p in primes(Integer(50)):
    ls = kronecker_symbol(p, Integer(167))
    qr = "QR" if ls == 1 else ("QNR" if ls == -1 else "0")
    fw_note = ""
    if p == 2: fw_note = " = q (isogeny prime)"
    elif p == 3: fw_note = " = n_c"
    elif p == 5: fw_note = " = S (golden disc)"
    elif p == 7: fw_note = " = b"
    elif p == 11: fw_note = " = β₀"
    elif p == 13: fw_note = " = N₊"
    elif p == 17: fw_note = " = H(197)"
    elif p == 29: fw_note = " = H(349)"
    elif p == 41: fw_note = " = σ₁²+S²"
    elif p == 47: fw_note = " = L₈"
    print(f"  ({p:>3}|167) = {ls:>2} [{qr:>3}]{fw_note}")

# §7 — Density of blocked primes for the GOLDEN discriminant D=5
print(f"\n§7 THE GOLDEN DISCRIMINANT D=5:")
print(f"  A prime N blocks the golden geodesic iff (5|N) = -1")
print(f"  By QR, (5|N) depends on N mod 5:")
print(f"    N ≡ 1,4 (mod 5): (5|N) = +1 → PRESENT")
print(f"    N ≡ 2,3 (mod 5): (5|N) = -1 → BLOCKED")
print(f"    N ≡ 0   (mod 5): (5|N) =  0 → ramified")
print(f"  167 mod 5 = {167 % 5} → BLOCKED")
print(f"  Density of golden-blocked primes: 2/4 = 1/2 (by Dirichlet)")

# §8 — The FRUSTRATION discriminant D=45=5×3²
print(f"\n§8 THE FRUSTRATION DISCRIMINANT D=45 (t=b=7):")
D7 = 45
print(f"  D = 7² - 4 = {D7} = {factor(D7)}")
print(f"  (45|N) = (5|N) × (3²|N) = (5|N) × (3|N)² = (5|N) × 1 = (5|N)")
print(f"  Wait — (3²|N) = (3|N)² = 1 always (squares are QR).")
print(f"  So (45|N) = (5|N) for all odd N not dividing 45.")
print(f"  CONSEQUENCE: b=7 is blocked EXACTLY when the golden geodesic is blocked!")
print(f"  (45|167) = (5|167) = {kronecker_symbol(Integer(5), Integer(167))}")
print(f"  b=7 and n_c=3 are blocked by the SAME congruence: (5|167)=-1")

# §9 — Which framework constants share the golden blocking?
print(f"\n§9 SHARED GOLDEN BLOCKING — which constants are blocked for the SAME reason?")
for t in sorted(fw.keys()):
    D = t**2 - 4
    # Check if (D|N) = -1 iff (5|N) = -1 for the first 100 primes
    same_as_golden = True
    for N in primes(Integer(200)):
        if N == 5 or N == 3 or D % N == 0:
            continue
        if kronecker_symbol(D, N) != kronecker_symbol(Integer(5), N):
            same_as_golden = False
            break
    golden_factor = (D % 5 == 0) or (D == 5)
    print(f"  t={t:>3} ({fw[t]:>8}): D={D:>6}, "
          f"same blocking as golden? {same_as_golden}, "
          f"5|D? {D % 5 == 0 or D == 5}")

print(f"\n{'='*88}")
print(f" SYNTHESIS")
print(f"{'='*88}")
