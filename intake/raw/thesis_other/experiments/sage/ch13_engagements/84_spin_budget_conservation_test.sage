# =============================================================================
# 84_spin_budget_conservation_test.sage   (Tom: run the test, it's cheap, gives a hint vs abstract)
#   PHYSICAL test of the single-black-hole conservation/speed-limit idea (does conservation cap the flips
#   and pin the line?). Three FORCED checks (conclusions follow from the printed numbers):
#   (A) SPEED LIMIT AS A RUNNING BUDGET: the black hole's spin rate is theta'(t)=(1/2)log(t/2pi); the flips
#       active at height t are n <= sqrt(t/2pi), each ticking at rate log n. Does the spin rate CAP every
#       active flip (no flip outruns the spin = none exceeds C)?  Compute theta'(t) - max active log n.
#   (B) CONSERVATION FIXES THE CENTER: the functional equation xi(s)=xi(1-s) makes zeros symmetric about 1/2.
#       Any (hypothetical) off-line zero at Re=sigma has a mirror at Re=1-sigma; their CENTER is exactly 1/2
#       (a conservation law). On-line <=> the mirror pair COLLAPSES onto the center. Compute the center.
#   (C) 1/2 IS THE BALANCE POINT: the flip weight n^{-sigma} vs its mirror n^{-(1-sigma)} are equal ONLY at
#       sigma=1/2. Compute the imbalance |n^{-sigma} - n^{-(1-sigma)}|; it vanishes only on the line.
#   HONEST: conservation forces the center=1/2 and caps the flip rates (the speed limit); it does NOT force
#   the COLLAPSE (no straddling pair) -- that collapse is RH. This is a hint (everything points to 1/2), not a proof.
# =============================================================================
import mpmath
mpmath.mp.dps = 25

print("="*82)
print(" 84  spin budget / conservation test of the single-black-hole model")
print("="*82)

# ---- (A) spin rate caps the active flips (the speed limit as a running budget) ----
print("\n (A) does the spin rate theta'(t)=(1/2)log(t/2pi) cap every active flip rate log n (n<=sqrt(t/2pi))?")
print("   t          spin rate theta'(t)   #active flips   newest flip log(n_max)   gap = theta' - max(log n)")
print("   " + "-"*88)
for t in [50.0, 100.0, 1000.0, 1e4, 1e6]:
    rate = 0.5*float(mpmath.log(t/(2*mpmath.pi)))
    nmax = int(mpmath.floor(mpmath.sqrt(t/(2*mpmath.pi))))
    maxlog = float(mpmath.log(nmax)) if nmax >= 1 else 0.0
    gap = rate - maxlog
    print(f"   {t:>9.0f}    {rate:>10.5f}          {nmax:>6}         {maxlog:>10.5f}            {gap:>+9.5f}")
print("   => gap >= 0 at every t: the spin rate is ALWAYS >= every active flip rate. No flip outruns the spin")
print("      (none exceeds C). The newest flip sits right at the limit (gap = the fractional slack). Budget holds.")

# ---- (B) conservation fixes the center of any mirror pair at exactly 1/2 ----
print("\n (B) functional equation => zeros symmetric about 1/2; center of a hypothetical pair {sigma, 1-sigma}:")
print("   sigma (a hypothetical off-line Re)    mirror 1-sigma     center (sigma+(1-sigma))/2   collapsed on-line?")
print("   " + "-"*86)
for sigma in [0.5, 0.6, 0.7, 0.8, 0.9]:
    mirror = 1 - sigma
    center = (sigma + mirror)/2
    print(f"   {sigma:>4.2f}                                {mirror:>4.2f}              {center:>5.3f}                 {sigma==0.5}")
print("   => the center is ALWAYS exactly 1/2 (conservation, forced by the functional equation). On-line means")
print("      the pair has COLLAPSED to the center; off-line means it straddles. RH = always collapsed (no straddle).")

# ---- (C) 1/2 is the unique balance point of the flip weights ----
print("\n (C) flip weight n^{-sigma} vs mirror weight n^{-(1-sigma)} -- imbalance |n^{-s} - n^{-(1-s)}| (n=2..7):")
print("   sigma     imbalance summed over n=2..7     balanced (=0)?")
print("   " + "-"*54)
for sigma in [0.50, 0.55, 0.60, 0.70, 0.80]:
    imb = sum(abs(float(n)**(-sigma) - float(n)**(-(1-sigma))) for n in range(2,8))
    print(f"   {sigma:>4.2f}        {imb:>10.6f}                  {abs(imb)<1e-12}")
print("   => the flip weights balance their mirrors ONLY at sigma=1/2 (imbalance=0 there, grows off it). The")
print("      line is the unique self-balanced (conserved) configuration of the flips.")

print("\n" + "="*82)
print(" READ (forced numbers, honest hint): (A) the spin rate caps every active flip -- the speed limit holds")
print(" as a running budget, no flip outruns C. (B) conservation (functional eqn) pins the CENTER of any")
print(" mirror pair at exactly 1/2. (C) 1/2 is the unique balance point of the flip weights. ALL THREE point")
print(" at the line. What they give: the line is the center + the balance + the speed-cap. What they do NOT give:")
print(" that the mirror pair always COLLAPSES (never straddles 1/2) -- that collapse is RH. Conservation forces")
print(" the center and the cap; the collapse is the open core. (A hint, not a proof -- as expected, but it's all 1/2.)")
print("="*82)
