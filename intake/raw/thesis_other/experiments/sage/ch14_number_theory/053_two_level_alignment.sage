#!/usr/bin/env sage
# =============================================================================
# 053: THE TWO-LEVEL ALIGNMENT — does the electron level (197) re-phase with
# the vacuum level (167) at 1/alpha cycles?
#
# TOM'S CLAIM (2026-06-10, registered before the run): "alpha shows when and
# where the jump can happen — the duty cycle of the vacuum. When does the
# electron at 197 align with 167 perfectly? It should be 1/alpha times."
#
# FORMALIZATION. For a clock-ratio r between the two levels, the phase error
# after n cycles is ||n*r|| (distance to the nearest integer). "Perfect
# alignment at 1/alpha times" <=> n = 137 is a RECORD minimum of ||n*r||,
# i.e. a continued-fraction convergent denominator of r. CF locks are FORCED
# (no fitting freedom) — the 048 commensuration machinery applied to the
# level pair instead of the flip octave.
#
# CLOCK CANDIDATES (each canonical, defined before computing):
#   r1 = log 197 / log 167          (geodesic/length clocks)
#   r2 = log(197/167) / log 2       (the beat, referenced to the flip octave)
#   r3 = log(197/167) / log phi     (the beat in golden-unit/regulator time)
#   r4 = phi(197)/2 : phi(167)/2 = 98 : 83   (totient/primitive-flip clocks)
#   r5 = NB6(197) : NB6(167)        (cavity-echo clocks, computed in-run)
#   r6 = log 197 / log phi, log 167 / log phi  (each level vs the phi-tower)
#
# ALSO IN-RUN (exact integer layer):
#   (a) the ch8 SS8.5 cross-level identity verified from scratch:
#       sigma_2(p) := Tr(B_2(p)^2) (the closed 2-walk count);
#       alpha^{-1} = sigma_2(197) + sigma_2(167) + L_8 - N_+ = 53+50+47-13
#   (b) golden split: T^2+T-1 | charpoly at 167 (yes) vs 197 (no, per 051)
#   (c) the level-pair integers: 197-167 = 30; phi-ledgers 98/83 (diff 15 =
#       dim B = H(167)); NB6 pair (144 vs 85, diff 59)
#
# READING RULE (registered): the claim survives iff 137 (or the NB6 - b
# = 144 - 7 structure) appears as a forced lock denominator (CF convergent
# or record of ||n*r||, n <= 500) in at least one canonical clock pair.
# Otherwise the 1/alpha alignment is INTERNAL to level 167 (ch6's duty
# cycle: 144 modes, 7 blocked, one [111] alignment per 137 hops) and the
# cross-level relation lives at the integer-identity level (ch8), not as
# a two-clock beat — an honest kill that sharpens where alpha lives.
# =============================================================================
import numpy as np

RF = RealField(300)
PHI = (1 + RF(5).sqrt())/2

print("="*74)
print("053: THE TWO-LEVEL ALIGNMENT — electron (197) vs vacuum (167)")
print("="*74)

# ---------------- (a) the exact integer layer -------------------------------
print("\n(a) the ch8 cross-level identity, from scratch:")
s2 = {}
B2m = {}
for p in [167, 197]:
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    s2[p] = (T2*T2).trace()
    B2m[p] = T2
    print("   sigma_2(%d) = Tr(B_2(%d)^2) = %d" % (p, p, s2[p]))
L8 = lucas_number2(8, 1, -1)        # Lucas L_8
print("   L_8 = %d ;  N_+ = 13 (Atkin-Lehner bosonic count, ch8)" % L8)
total = s2[197] + s2[167] + L8 - 13
print("   sigma_2(197) + sigma_2(167) + L_8 - N_+ = %d + %d + %d - 13 = %d"
      % (s2[197], s2[167], L8, total))
assert s2[167] == 50 and s2[197] == 53 and L8 == 47 and total == 137

# ---------------- (b) golden split + cavity counts --------------------------
print("\n(b) golden split + cavity echo counts:")
nb6 = {}
for p in [167, 197]:
    Bq = B2m[p]
    cp = Bq.charpoly()
    xv = cp.parent().gen()
    golden = (xv**2 + xv - 1).divides(cp)
    # Bass closed form NB6 = tr(B^6 - 10 B^4 + 24 B^2 - 8 I)  (052 convention)
    M = Bq
    nb6[p] = (M**6 - 10*M**4 + 24*M**2 - 8*M.parent().one()).trace()
    print("   p=%d: golden split %s ;  NB6 = %d" % (p, golden, nb6[p]))
assert nb6[167] == 144
print("   pair integers: 197-167 = 30 ;  phi-ledgers (p-1)/2 = 98 vs 83 "
      "(diff 15 = dim B) ;  NB6 diff = %d" % (nb6[167]-nb6[197]))

# ---------------- (c) the beat — CF locks per clock pair --------------------
print("\n(c) THE BEAT — forced CF locks (convergent denominators <= 1e4),")
print("    plus the record check at n = 137 (||n*r|| record <=> aligned):")

def lock_report(name, r):
    r = RF(r)
    cf = continued_fraction(r)
    dens = []
    k = 1
    while k < 40:
        try:
            q = cf.denominator(k)
        except Exception:
            break
        if q > 10**4:
            break
        dens.append(int(q)); k += 1
    # records of ||n r|| for n <= 500
    best = RF(1); records = []
    for n in range(1, 501):
        d = abs(r*n - (r*n).round())
        if d < best:
            best = d; records.append(int(n))
    r137 = abs(r*137 - (r*137).round())
    in_locks = 137 in dens or 137 in records
    near = [v for v in dens + records if abs(v - 137) <= 3 or abs(v - 144) <= 3]
    print("   %-28s locks: %s" % (name, dens[:12]))
    print("   %-28s records(n<=500): %s ;  ||137 r|| = %.4f  -> %s"
          % ("", records, float(r137),
             "LOCK AT 137" if in_locks else
             ("near-miss %s" % sorted(set(near)) if near else "no 137/144 lock")))
    return dens, records, float(r137)

res = {}
res["log197/log167"] = lock_report("log197/log167",
                                   RF(197).log()/RF(167).log())
res["beat/octave"]   = lock_report("log(197/167)/log 2",
                                   (RF(197)/167).log()/RF(2).log())
res["beat/golden"]   = lock_report("log(197/167)/log phi",
                                   (RF(197)/167).log()/PHI.log())
res["totient 98:83"] = lock_report("98/83 (totient clocks)", RF(98)/83)
res["cavity NB6"]    = lock_report("NB6 ratio %d/%d" % (nb6[197], nb6[167]),
                                   RF(nb6[197])/nb6[167])
res["167/logphi"]    = lock_report("log167/log phi", RF(167).log()/PHI.log())
res["197/logphi"]    = lock_report("log197/log phi", RF(197).log()/PHI.log())

print("""
VERDICT (vs the registered rule in the header): see the lock lines above.
If no canonical clock pair locks at 137/144: the 1/alpha duty cycle is
INTERNAL to the vacuum level (ch6: 144 cavity modes, 7 blocked, one [111]
alignment per 137 hops) and the electron level couples through the ch8
INTEGER identity (the 2-walk ledgers: 53 + 50 + 47 - 13 = 137, verified
exact above) — alpha is set by walk counting at 167, not by a 167-197
beat frequency. A lock at 137 would instead give the duty cycle a
two-level dynamical mechanism. Either way the question Tom posed is now
answered by forced arithmetic, no fitting.""")
