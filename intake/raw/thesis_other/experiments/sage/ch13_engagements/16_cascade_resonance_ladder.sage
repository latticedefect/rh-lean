# =============================================================================
# 16_cascade_resonance_ladder.sage — the dimensional cascade as a resonance ladder:
#   where matter (rough/cuspidal) lives, and why classical RH is the residue.
#
# WHY: the cascade d4 -> d8 -> d16 -> d24 (quaternion/Brandt -> E8 -> E8xE8 -> Leech) lifts
#   by climbing the theta weight k = d/2 = 2,4,8,12. Split each rung's modular form into
#   SMOOTH (Eisenstein = the vacuum / photon / zeta-value spine) and ROUGH (cuspidal =
#   matter). The finding sorts the cascade cleanly:
#     d4  (wt 2, Brandt@167): SMOOTH 1 (photon lambda=3) + ROUGH 14 (orbit-a golden +
#                             orbit-b S12 wild) -- the rich matter spectrum (receipt 15:
#                             all 14 on |u|=1/sqrt2).
#     d8  (wt 4, E8):         SMOOTH 1 (E4, q^1=240=|Phi(E8)|=zeta(-7)^-1) + ROUGH 0 -- pure vacuum.
#     d16 (wt 8, E8xE8/D16+): SMOOTH 1 (E4^2; Milnor: both 16D lattices share this theta) +
#                             ROUGH 0 -- pure vacuum.
#     d24 (wt 12, Leech):     SMOOTH 1 (E12) + ROUGH 1 (Delta) -- matter REAPPEARS; all Monster primes.
#   So matter (rough) lives only at the two ENDS (d4, d24); the middle (d8, d16) is pure
#   photon-vacuum; and the Eisenstein SMOOTH spine = zeta threads EVERY rung.
#
#   THE RESIDUE. The cuspidal/rough sector phase-closes by Deligne (Ramanujan: the normalized
#   Hecke eigenvalues are pure phases on the resonance circle) at every rung where it appears
#   -- graph-RH for the rough sector. But the Eisenstein/zeta spine has NO Ramanujan bound
#   (the Eisenstein eigenvalue sigma_{k-1}(p) ~ p^{k-1} is unbounded), so the phase-closure
#   tool cannot pin it. That spine is exactly classical RH -- the one line in the cascade with
#   no rough partner to lend it a bound. (The d24 691 congruence sigma_11 = tau mod 691 links
#   smooth<->rough at the VALUE level -- Herbrand-Ribet / Iwasawa -- NOT at the zero level, so
#   it does not transfer the bound; see issue 0006.)
#
# TIER: [theorem] for the dimensions (dim cusp forms, Milnor d16, Delta at d24) and the
#   Deligne bound; [identification] for the smooth=zeta / rough=matter and "matter at the
#   ends, vacuum in the middle" readings.
# =============================================================================

from sage.all import (ModularForms, CuspForms, EisensteinForms, BrandtModule,
                      delta_qexp, prime_range, RR)

print("=" * 72)
print(" CASCADE RESONANCE LADDER  (lift = climb weight 2->4->8->12 = d4->d8->d16->d24)")
print("=" * 72)
for d, k, name in [(4,2,"D4 / quaternion-Brandt @167"), (8,4,"E8"),
                   (16,8,"E8xE8 / D16+"), (24,12,"Leech")]:
    if k == 2:
        n = BrandtModule(167).hecke_matrix(2).nrows()
        print(f"\n d{d:<2} (wt {k:<2}, {name}): dim {n} -> SMOOTH(Eis) 1, ROUGH(cusp) {n-1}")
        print(f"      ROUGH = orbit-a(2, golden) + orbit-b(12, S12 wild) = the matter spectrum")
        print(f"      all {n-1} cuspidal on |u|=1/sqrt(2) (receipt 15): phase closure = critical line")
    else:
        eis, cusp = EisensteinForms(1,k).dimension(), CuspForms(1,k).dimension()
        print(f"\n d{d:<2} (wt {k:<2}, {name}): dim M_{k} {ModularForms(1,k).dimension()} -> "
              f"SMOOTH(Eis) {eis}, ROUGH(cusp) {cusp}")
        if cusp == 0:
            note = "E4, q^1=240=zeta(-7)^-1 (photon base)" if k == 4 else "E4^2 (Milnor: same theta)"
            print(f"      pure vacuum -- {note}")
        else:
            print(f"      ROUGH APPEARS: {cusp} cusp form (Delta) -- matter reappears at d{d}")

print("\n" + "-" * 72)
print(" ROUGH sector phase-closes (Deligne): Delta at d24, tau(p)/p^(11/2) in [-2,2]")
D = delta_qexp(40)
for p in prime_range(2, 18):
    nrm = RR(D[p]) / RR(p)**RR(5.5)
    print(f"   p={p:2d}: tau(p)/p^(11/2) = {float(nrm):+.5f}  pure phase: {abs(nrm) <= 2}")
print("\n => SMOOTH(Eisenstein)=zeta spine threads every rung but has NO Ramanujan bound;")
print("    ROUGH(cuspidal)=matter phase-closes by Deligne at d4 and d24. The zeta spine is")
print("    the RH residue: the only line with no rough partner to bound it. See issue 0006.")
