# =============================================================================
# Chapter 13 §13.6.3 — Erdős-Kac prime-richness: where the framework's
# arithmetic exceptionality lives (and where it does NOT).
# =============================================================================
#
# THE FIRST-PRINCIPLES ANTI-"VOCABULARY-DENSITY" POINT
# ----------------------------------------------------
# A skeptic worries the framework's integer matches are an artifact of dense
# small-integer vocabulary. The Erdős-Kac statistic answers precisely WHERE the
# framework's arithmetic is exceptional and where it is generic:
#   - The 15 Monster supersingular primes (= the framework's prime ceiling, by
#     Ogg's genus-0 theorem, Chapter 13 §13.1.4) make |M| sit +4.64σ above the
#     Erdős-Kac mean ω(N) ~ ln ln N — a genuine outlier, a property of the
#     Monster (and the prime SELECTION) alone.
#   - The framework's WALK COUNTS σ_k(167) = Tr(B_2(167)^k) — which determine
#     every particle backbone — are arithmetically GENERIC (mean σ-distance
#     ≈ 0.5, several near 0 or negative). They are NOT prime-rich outliers.
# Conclusion: the framework's arithmetic exceptionality lives ONLY at the
# prime-selection level (Ogg-forced), NOT in the integer combinations (walk
# counts / composites). There is no hidden small-prime fitting in the backbones;
# they are generic integers in their size range. This is the first-principles
# defeater of the vocabulary-density criticism.
#
# TIER: computation-grade (exact ω; Erdős-Kac is the classical CLT for ω).
# =============================================================================

def omega(n):
    return len(factor(n))

def sigma_dist(n):
    N = RR(abs(n)); lnln = log(log(N))
    return float((omega(abs(n)) - lnln) / sqrt(lnln))

# --- The Monster: +4.64σ, the prime-selection outlier ----------------------
M = 2^46*3^20*5^9*7^6*11^2*13^3*17*19*23*29*31*41*47*59*71
print("Monster |M|: omega = %d, log10 = %.2f, sigma-distance = %+.2f"
      % (omega(M), float(log(RR(M),10)), sigma_dist(M)))
assert omega(M) == 15
assert abs(sigma_dist(M) - 4.64) < 0.05

# Baby Monster: the next-richest sporadic; the gap measures Monster uniqueness
Bb = 2^41*3^13*5^6*7^2*11*13*17*19*23*31*47
print("Baby Monster:  omega = %d, sigma-distance = %+.2f  (gap to Monster = %.2fσ)"
      % (omega(Bb), sigma_dist(Bb), sigma_dist(M) - sigma_dist(Bb)))

# --- The framework walk counts: GENERIC (not prime-rich) -------------------
B = BrandtModule(167).hecke_matrix(2)
sk = [ZZ((B^k).trace()) for k in range(1, 9)]
ds = [sigma_dist(s) for s in sk if abs(s) > 2]
print("\nwalk counts sigma_1..8(167) =", sk)
print("their sigma-distances       =", [round(d, 2) for d in ds])
print("mean walk-count sigma-distance = %+.3f  (generic; cf. Monster +4.64)"
      % (sum(ds)/len(ds)))
assert sum(ds)/len(ds) < 1.0, "walk counts should be arithmetically generic"

print("\n-> Exceptionality is at the Ogg-forced PRIME level (+4.64σ), not in the")
print("   walk counts (generic). No hidden small-prime fitting in the backbones.")
