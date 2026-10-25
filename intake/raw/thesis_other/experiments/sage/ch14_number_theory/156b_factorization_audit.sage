#!/usr/bin/env sage
# =============================================================================
# 156b: THE AUDIT OF 156 (Tom: "did you do it right or sloppy") — adversarial
# self-check of the factorization shot's central claim. VERDICT: SLOPPY on the
# headline; the factorization-per-harmonic is real but the "single-pair product
# bound / Baker monster dead" claim DOES NOT HOLD — the simultaneous structure
# re-enters through the harmonic sum, and the naive Fourier bound DIVERGES.
#
# THE CLAIM UNDER AUDIT (156): |D_box| <= prod_i 1/||gamma_i/2|| (single-pair,
# no simultaneous Baker), justified by D_box = sum_{j odd}(4/pi j) sin(pi j w)
# prod_i Dirichlet(j gamma_i/2, N) and triangle inequality.
#
# THE BUG (re-derived): the square wave's Fourier coeffs decay like 1/j, so the
# triangle-inequality bound sum_{j}(4/pi j) prod_i |Dirichlet| has terms that,
# at RESONANT harmonics j (where all j*gamma_i/2 are simultaneously near
# integers = a SIMULTANEOUS approximation denominator), are large — and the
# sum over j DIVERGES (harmonic tail with O(1) products). So:
#   (a) the "Fourier bound" 156 printed was the j<=41 TRUNCATION, not a bound;
#   (b) the resonant harmonics ARE the simultaneous-Baker structure, so
#       "no simultaneous Baker anywhere" is FALSE;
#   (c) |D_box| <= truncated sum held numerically only because D_box is small.
#
# TESTS:
#   A. B_full(J) = sum_{j<=J odd}(4/pi j) prod_i min(2N+1, 1/(2||j gamma_i/2||))
#      as J grows: does it converge (156 right) or grow/diverge (156 sloppy)?
#   B. the RESONANT harmonics: find j with prod_i ||j gamma_i/2|| small (the
#      simultaneous denominators) and show they contribute large terms — the
#      simultaneous structure, re-entered.
#   C. what SURVIVES: the truth D_box is small (measurement, real); the
#      LEGITIMATE provable bound is 154's Koksma-Hlawka (WITH the simultaneous
#      Baker constant); 156 did NOT improve it. State the honest correction.
# =============================================================================
import functools, os, json, math
print = functools.partial(print, flush=True)
import itertools
OUT = os.path.join(os.path.dirname(__file__), "_out")
print("=" * 76)
print("156b: AUDIT OF THE FACTORIZATION SHOT — right or sloppy?")
print("=" * 76)
results = {}
U = 0.5

def fracdist(x):
    return abs(x - round(x))

def dirichlet_abs(beta, N):
    sb = math.sin(math.pi*beta)
    if abs(sb) < 1e-15:
        return 2*N+1
    return abs(math.sin((2*N+1)*math.pi*beta)/sb)

# -------------------------------------------------------------------------
# A. does B_full(J) converge or grow?
# -------------------------------------------------------------------------
print("\n[A] B_full(J) as J grows — converge (156 right) or grow (156 sloppy)?")
print("-" * 76)
for k in [2, 3, 4]:
    pl = [nth_prime(i+1) for i in range(k)]
    pk = pl[-1]; Lpk = math.log(pk)
    gammas = [math.log(pk/pl[i])/Lpk for i in range(k-1)]
    N = 200
    Pk = 1.0
    for g in gammas:
        Pk *= 1.0/(2*fracdist(g/2.0))   # the j=1 single-pair envelope
    print("  k=%d  P(k)=j=1 envelope = %.2f" % (k, Pk))
    print("     J        B_full(J)     B_full/P(k)")
    row = []
    for J in [1, 11, 101, 1001, 5001, 20001]:
        B = 0.0
        for j in range(1, J+1, 2):
            prod = 1.0
            for g in gammas:
                prod *= min(2*N+1, 1.0/(2*fracdist(j*g/2.0)))
            B += (4.0/(math.pi*j))*prod
        print("     %-8d %-13.2f %.2f" % (J, B, B/Pk))
        row.append([int(J), float(B), float(B/Pk)])
    results.setdefault("A", {})[str(k)] = row
print("  => if B_full keeps GROWING with J, the 'Fourier bound' was a")
print("     truncation, not a bound; the single-pair product P(k) is only the")
print("     j=1 term, NOT a valid upper bound. (156's printed bound was j<=41.)")

# -------------------------------------------------------------------------
# B. the resonant harmonics = the simultaneous structure
# -------------------------------------------------------------------------
print("\n[B] RESONANT HARMONICS: j with all ||j gamma_i/2|| small (simultaneous")
print("    denominators) — do they contribute large terms?")
print("-" * 76)
for k in [3, 4]:
    pl = [nth_prime(i+1) for i in range(k)]
    pk = pl[-1]; Lpk = math.log(pk)
    gammas = [math.log(pk/pl[i])/Lpk for i in range(k-1)]
    N = 200
    # scan j, record the product of distances (small = resonant)
    best = []
    for j in range(1, 20002, 2):
        pd = 1.0
        for g in gammas:
            pd *= fracdist(j*g/2.0)
        best.append((pd, j))
    best.sort()
    print("  k=%d: most resonant odd j<=20001 (smallest prod ||j g_i/2||):" % k)
    for (pd, j) in best[:5]:
        term = (4.0/(math.pi*j))
        for g in gammas:
            term *= min(2*N+1, 1.0/(2*fracdist(j*g/2.0)))
        print("     j=%-6d prod||.||=%.2e  term in B_full = %.2f" % (j, pd, term))
    results.setdefault("B", {})[str(k)] = [[float(pd), int(j)] for (pd, j) in best[:5]]
print("  => these are SIMULTANEOUS approximation denominators of (gamma_i/2);")
print("     they carry large terms => the simultaneous structure is BACK IN")
print("     the bound. '156: no simultaneous Baker anywhere' is FALSE.")

# -------------------------------------------------------------------------
# C. what survives
# -------------------------------------------------------------------------
print("\n[C] WHAT SURVIVES THE AUDIT (the honest correction)")
print("-" * 76)
print("""  RETRACTED (156 headline): 'the Baker monster is dead; box sum bounded
    by the single-pair product P(k) = exp(1.8k).' The factorization is real
    PER HARMONIC, but summing the square wave's 1/j-decaying series gives a
    DIVERGENT triangle bound, and the resonant harmonics ([B]) re-inject the
    simultaneous-approximation (Baker) structure. P(k) is the j=1 term, not a
    valid upper bound. The '1.8 vs 1.745 hair' was comparing a NON-bound to
    the threshold — meaningless as stated.
  STANDS (real):
    - the Beatty reduction (154 Thm 1): exact, verified.
    - the fixed-S theorem (154 Thm 3): Koksma-Hlawka + Skriganov + Baker --
      this is the LEGITIMATE provable bound, and it DOES carry the
      simultaneous-Baker constant C(S). 156 did NOT improve it.
    - the reduction soundness (155): finite-Euler-product blindness, the
      Littlewood equivalence -- solid.
    - the BRS miss: solid clean negative (window fails Hecke).
    - the TRUTH is small (D_box = 1/5/1; C(S) bounded, 150f) -- MEASUREMENT,
      real; but a valid PROVABLE bound matching it is NOT in hand.
  THE CORRECTED RESIDUAL: the provable bound is still 154's (simultaneous
    Baker, exp(O(k log k))); the truth is far smaller (polylog); the gap is
    the genuine open problem and 156 did NOT narrow the PROVABLE side. The
    honest distance-to-unconditional is still 078's, unchanged.""")
results["verdict"] = "156 headline RETRACTED (sloppy); 154/155/BRS stand"

with open(os.path.join(OUT, "156b_factorization_audit.json"), "w") as fh:
    json.dump(results, fh, indent=1, default=str)
print("\n[saved] _out/156b_factorization_audit.json")
print("=" * 76)
