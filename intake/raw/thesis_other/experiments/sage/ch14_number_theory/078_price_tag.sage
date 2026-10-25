#!/usr/bin/env sage
# =============================================================================
# 078: THE PRICE TAG — §20's inequality computed: the comma population's
# growth rate vs the rung margin's decay, along admissible schedules.
# The mm gets its number.
#
# THE DERIVATION (the walk through the door; status marks inline):
#   At rung nu (cap nu, margin m(nu) ~ c_m/nu^2 [073/074b measured]),
#   place set S = primes <= P, cutoff Lam, the S-local trace formula is
#   EXACT (Thm 4 [proven]; engine instances railed). The global limit's
#   obstruction is the S-unit COMMA terms (mixed orbits near lag 0).
#   Per comma q = A/B (lowest terms, S-smooth), lag d = |log q|:
#   (a) its atom telescopes to zero identically [058A, all real q];
#   (b) its finite-Lam residual obeys the EFFECTIVE bound
#       |R_q| <= C polylog/(Lam^2 hw T_min), T_min ~ its ladder floor
#       (height-exponential protection) [Thm 15.7];
#   (c) RESOLVED commas (separation > 1/nu ~ the capped class's
#       resolution) have Farey-gap structure: gap ~ 1/(B B') > 1/nu
#       forces B B' < nu — O(nu) of them, denominators <~ sqrt(nu),
#       each individually bounded: their total closes at a POLYNOMIAL
#       schedule Lam >~ nu^2 [resolved part: EFFECTIVE, no obstruction];
#   (d) UNRESOLVED commas (separation < 1/nu): the 066b structural
#       finding governs — NO atom/background scale separation at the
#       diagonal: their Si-tails overlap and the per-comma Lam-decay is
#       LOST (hw ~ local spacing, not 1/nu): each enters at O(1/B_q)
#       with NO Lam help; only their SIGNED AGGREGATE is controllable,
#       and the signs are the E-product/Moebius structure [034d].
#   THE COUNT: the unresolved population N(S) in a fixed window grows
#   MULTIPLICATIVELY per place (measured below); the margin shrinks
#   polynomially (1/nu^2). Hence the closure condition is
#       |signed aggregate over N(S) terms| <= c_m/nu^2,
#   i.e. the cancellation must compress an exp(c|S|)-grade population
#   to a poly(1/nu) target UNIFORMLY along the schedule — square-root
#   cancellation of mu-signed S-unit sums uniform in |S|, which is
#   RH's own strength (the circle, now with its constant).
#   THE PRICE TAG := the measured population rate c (per place) and
#   the gap factor exp(c|S(nu)|)/poly(nu) along schedules — the first
#   quantitative distance-to-unconditional for the mm.
#   STRUCTURAL COROLLARY: no per-comma (additive) accounting survives
#   an exponential population; the only compressor is EXACT
#   multiplicativity — the orbit-sum/Euler factorization itself ("held
#   by the universe") — consistent with and explaining every kill
#   (033/040/075/076).
#
# REGISTERED:
#   P-1: the S-unit window population extends 059's table one place
#        (meet-in-the-middle; window |log q| <= 1.10, log-heights
#        {20, 40}): the per-place growth factor stabilizes at
#        ~x8-x16 (c = ln factor ~ 2.1-2.8/place); per-log-height
#        scaling reported.
#   P-2: the unresolved fraction at caps nu in {18, 50, 150} is ~100%
#        (the resolved set is O(nu) of an exploding population).
#   P-3: THE TABLE: along schedules P(nu) = nu^A (A = 1, 2, 3): the
#        population/margin gap factor at nu = 18, 50, 150 — the
#        required cancellation depth in digits.
# TIER: the derivation chain is theorem/effective at every step except
# the aggregate-cancellation requirement, which is THE open statement
# (the mm) — this receipt prices it; nothing here claims RH evidence.
# =============================================================================
import numpy as np
import json, os
from bisect import bisect_left, bisect_right

OUT = os.path.join(os.path.dirname(__file__), "_out")
W = 1.10          # the window in |log q| (= 059's convention)

print("="*74)
print("078: THE PRICE TAG — population vs margin, the mm's number")
print("="*74)

def side_values(primes, caps):
    """all values sum_a a_p log p with |a_p| <= cap_p, as a sorted array."""
    vals = np.array([0.0])
    for p, c in zip(primes, caps):
        lp = float(np.log(p))
        ks = np.arange(-c, c+1, dtype=float)*lp
        vals = (vals[:, None] + ks[None, :]).ravel()
    return np.sort(vals)

def sunit_count(primes, LH):
    """# S-units q = prod p^a, |log q| <= W, log-height sum |a_p| log p <= LH
    (meet-in-the-middle on a split of the prime list; the height cap is
    enforced per-side as sum|a| log p <= LH — a slight overcount of the
    joint cap, stated; consistent across rows so the GROWTH LAW is clean)."""
    caps = [int(np.floor(LH/np.log(p))) for p in primes]
    k = len(primes)//2 if len(primes) > 2 else 1
    A = side_values(primes[:k], caps[:k])
    B = side_values(primes[k:], caps[k:])
    # count pairs with |a + b| <= W  (excluding the trivial unit q = 1? keep
    # all, subtract 1 at the end for q = 1)
    total = 0
    for a in A:
        lo = bisect_left(B, -W - a)
        hi = bisect_right(B, W - a)
        total += hi - lo
    return total - 1   # remove q = 1

print("\n[P-1] the S-unit window population (|log q| <= %.2f):" % W)
print("   S                LH=20      LH=40     growth factor (LH=40)")
SETS = [(2,), (2, 3), (2, 3, 5), (2, 3, 5, 7), (2, 3, 5, 7, 11)]
POP = {}
prev = None
for S in SETS:
    n20 = sunit_count(list(S), 20.0)
    n40 = sunit_count(list(S), 40.0)
    POP[S] = (n20, n40)
    g = ("x%.1f" % (n40/prev)) if prev else "  --"
    print("   %-14s %8d   %8d      %s" % (str(S), n20, n40, g))
    prev = n40 if n40 > 0 else 1
# the per-place rate c from the last two factors at LH=40
f1 = POP[SETS[-2]][1]/max(POP[SETS[-3]][1], 1)
f2 = POP[SETS[-1]][1]/max(POP[SETS[-2]][1], 1)
c_rate = float(np.log(np.sqrt(f1*f2)))
print("   => per-place growth ~ x%.1f, x%.1f ; c = ln(geo-mean) = %.2f/place"
      % (f1, f2, c_rate))

print("\n[P-2] the unresolved fraction at caps:")
for nu in (18.0, 50.0, 150.0):
    resolved = int(nu)        # the Farey-gap bound: O(nu) resolved commas
    Ntot = POP[SETS[-1]][1]
    print("   nu = %5.0f : resolved O(nu) = %5d of %8d at 5 places"
          "  -> unresolved %.4f" % (nu, resolved, Ntot,
                                    1.0 - resolved/max(Ntot, 1)))

print("\n[P-3] THE PRICE TAG along schedules P(nu) = nu^A:")
print("   (margin c_m/nu^2 with c_m ~ 1.5 [073/074b]; population at")
print("    |S(nu)| = pi(P(nu)) places, rate c = %.2f/place)" % c_rate)
print("   nu     A=1: |S|, gap-digits     A=2: |S|, gap-digits     A=3: |S|, gap-digits")
def pi_(x):
    return len(prime_range(2, int(x)+1))
ROWS = {}
for nu in (18.0, 50.0, 150.0):
    row = []
    for A in (1, 2, 3):
        P = nu**A
        nS = pi_(P)
        # gap factor = exp(c |S|) * nu^2 / c_m ; digits = log10
        digits = (c_rate*nS + 2.0*np.log(nu) - np.log(1.5))/np.log(10.0)
        row.append((nS, digits))
    ROWS[nu] = row
    print("   %4.0f      %3d, %7.1f            %3d, %7.1f            %3d, %7.1f"
          % (nu, row[0][0], row[0][1], row[1][0], row[1][1], row[2][0], row[2][1]))
print("""
   READING: the gap-digits column = how many DECIMAL DIGITS of
   cancellation the signed comma aggregate must supply at that rung
   beyond per-term bounds — growing EXPONENTIALLY with the place count
   along every admissible schedule, while every effective tool
   (telescope, Thm 15.7, Baker, resolved-Farey) supplies polynomial
   control. THE PRICE TAG: the mm = square-root cancellation of
   mu-signed S-unit sums UNIFORM in |S| — RH's own strength, now with
   its measured constant c = %.2f/place and its digit ledger above.
   STRUCTURAL COROLLARY (the door's yield): nothing additive survives
   an exponential population; the ONLY compressor of exp(c|S|) terms
   to a polynomial target is exact multiplicativity — the Euler/orbit
   factorization, i.e. the certificate must BE the global object it
   certifies. The physics said it first: the photon is held by the
   whole universe at once, or not at all.""" % c_rate)

json.dump(dict(window=W, population={str(k): v for k, v in POP.items()},
               c_per_place=c_rate,
               price={str(k): v for k, v in ROWS.items()}),
          open(os.path.join(OUT, "078_price_tag.json"), "w"),
          indent=1, default=float)
print("[JSON -> _out/078_price_tag.json]")
