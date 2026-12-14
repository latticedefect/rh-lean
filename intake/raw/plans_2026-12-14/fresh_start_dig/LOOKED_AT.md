# new-physics/fresh_start against the proved tree (2026-12-14)

Tom: "can you look at https://github.com/latticedefect/new-physics/tree/master/fresh_start earlier work but maybe fits now".
`fresh_start` is 87 notes of May–June 2026, before the thesis (new-physics @ master, read 2026-12-14). Five readers, each with the
list of what the tree proves and what is settled. Corrected for Tom's ruling the same day: the α digits are not fitted (they are the
unique integer solution of A·c = rhs, det A = −768, every rhs entry a named B₂(167) invariant from LMFDB 167.2.a.a + 167.2.a.b;
`thesis_dig/LOOKED_AT.md`).

## What fits now, ranked

| # | item | notes | meets | verdict |
|---|---|---|---|---|
| 1 | α as the Banach fixed point, with the digits: 137 + Tr[B(β − B)⁻¹] + δ = 137.035999084 (equals CODATA 2018 to the digit; 4.4σ from CODATA 2022) | 06, 15, 20, 22, 24, 51, 54, notes_summary | `GapSurvival.alpha_fixed_point_167` (δ = 0 only), `alphaMap_lipschitz`, `banach_Icc`, `resolvent_boost` | confirmed at δ = 0; **new and provable** with the digits, written fresh in the tree: the eight rhs invariants computed from the tree's `B167`, det A = −768, the unique integer solution, and the window extended to the full δ. The older thesis Lean (`alpha_digits_unique` in intake `thesis_lean_framework/Framework/Alpha/DetAForcedMatrix.lean`, by `native_decide`) is not to be trusted or vendored (Tom, 2026-12-14: "we don't trust the lean its older"). Correction: the series is finite because β is above the vacuum (ratio 3/137), not because of Deligne |
| 2 | the defect trapping threshold | 37 l.98–102, 40, 51 l.175–177 | `BoostRotation` (rapidity) | **corrected, new and provable**: on the (q+1)-regular tree a root defect V binds a state iff V > 2 sinh η = (q − 1)/√q, at E = 2√q cosh ξ with V = 2 sinh(η + ξ); 1/√q only at q = 2 (q = 3: 1.155). Checked numerically at q = 2, 3, 5 by two readers. Also the thesis's "Kerr trapping threshold 2 sinh η" |
| 3 | the walk counts at a vertex of B₂(167) | 67–70 | `heckePow_rotation`, `clebschGordan`, `GapSurvival.heckeMat`, `Exchange167.eichler_mass` | **corrected, new and provable**: (Bᵏ)₀₀ = Σ_j ballot(k, j)·2^{(k−j)/2}·T_{2^j}(0,0), so 1, 1, 3, 5, 15, 29, 87, … at every level until T_{2^j}(0,0) > 1 (167 departs at k = 6); the photon part is 3ᵏ·π₀ with π₀ = 3/83, and matter over photon is at most (80/3)·sech^k η. "15 = H(167)" is wrong (15 at levels with class numbers 15, 17, 23, 29); H(263) is 23, not 13 |
| 4 | the ζ ladder and the regular rungs | 47, 48, 51 | `Rank24Ladder` (691, 3617, 43867 as gap divisors), `E4_coeff_one` | **corrected, new and provable**: the regular rungs are exactly the weights 2, 4, 6, 8, 10, 14 with no cusp form for SL₂(ℤ); each break is an Eisenstein congruence prime (691 at 12, 3617 at 16, 43867 at 18); "numerator of ζ(1 − k) is ±1 iff no cusp form of weight k" is a finite check from Mathlib's Bernoulli numbers. 196560 = (65520/691)(1 + 2¹¹ − τ(2)); 240 = 2/ζ(−3); the "matter prime 11" is 12 − 1 |
| 5 | the Hecke trace ladder ("NB₆ = 144") | 01, 02, 15, 20, 25–26, 37, 40, 46, 48, 51, 53, notes_fano_feynman, insights | `GapSurvival.trace_heckeMat_split`, `alpha_backbone_split`, `trace_p4_two`, `vacuum_eq_boostChar` | confirmed as the Hecke traces Tr T_{2^k} = 15, 4, 20, 18, 38, 60, 144 (vacuum 2^{k+1} − 1 + cusp); corrected: the non-backtracking counts are 15, 4, 5, 14, 18, 42, 106, so NB₆ is 106. "Lock at 167" is "the cusp trace of T₆₄ at 167 is 17" |
| 6 | the Ramanujan circle and the local factor at 2 | 08, 09, 12, 55, 56, 72 | `HorizonHecke.horizon_is_hecke_factor`, `hecke_exchange`, `GapSurvival.matter_colder_two`, `Fabric.hole_frobenius_meet` | confirmed: each factor 1 − λu + 2u² is the AdS₅ horizon equation (roots 1 and ½ are Hawking–Page and its mirror); every cusp root is on |u| = 1/√2. Refuted: Koide √2 and "163 past the coherence bound" (B₂(163) has all 26 cusp roots on the circle); the Fano drawing's circle is this circle, the golden pair not singled out; 168 = 167 + 1 is chance (168 = |PSL(2, F₇)| belongs to rung 8) |
| 7 | the rungs 3, 7, 11, 15 | 00, 18, 27, 29–30, 35, 42, 50, 51, 77, notes_fano_feynman, insights | `ShtukaRungs.photon_ladders_horizons`, `photon_centre_rotationPlanes`, `ShtukaFamily`, `rank32_rung_on_genus`, `Rank24Ladder` | confirmed: the rotation planes r₊ − r₋ at ranks 8, 16, 24, 32 (7, 15, 31 are 2r₊). Refuted: a cap at 24, three generations from it, "EM dies at 24D" (23 of 24 rank-24 classes have roots), 24D integers as Monster primes. Labels {n_c, b, β₀, H(167)} are numerology |
| 8 | the golden pair as Frobenius −1 at 167; Ogg | 25–27, 48, 50–53, 55, notes, insights | `BrandtGolden.frob_minus_space_vendored`, `Flip167.golden_two` (ym_gap), `level23_golden` | confirmed: the golden span is the Frobenius −1 space, a 13/2 split. Refuted: "golden only at 167" (also 23, 67, 107, 191, 199, 251, 383), "Monster primes have no golden sector" (23 has one), "framework primes are Ogg primes": 167 has its golden sector because it is not an Ogg prime |
| 9 | the Yang–Mills gap "as a corollary of Deligne" | 41, 43, 45, 51 | `BoostRotation.gap_ge`, `GapSurvival.ramanujan_three`; ym_gap `HeckeStep.exists_isHeckeStep_iff`, `ConstructedHeckeStep 3` | refuted as a reduction: "the transfer step is a Hecke step" is the gap statement itself; a gap fixed in lattice units gives no continuum limit. Feeds `ConstructedHeckeStep 3`, `ClassTimeInput167`, `ClassBlockInput167` only with a Wilson-to-Brandt map, which `ClassDefect.no_model_of_fast` rules out at their coupling |
| 10 | gauge readings: q = 3 is SU(3); Ihara = lattice gauge; unitarity = Ramanujan; the B₂ asymmetry as an arrow of time | 13, 14, 22, 41, 43, 45, 48, 51, 53, 55, 59 | `HeckeAngleLaw`, `HeckeGauge.law_eq_km_loop`, `rank2_vacuum`, `Exchange167.chiral_iff` | corrected: the angle law is SU(2) at every q; Ihara is Kazakov–Migdal (an SO(3) weight); colour comes from the Hecke algebra's rank; e^{−iBt} is unitary only after mass-symmetrisation, which is reciprocity; the asymmetry is the Eichler weights 2, 3 (detailed balance), so no arrow; "2/3" is w(1728)/w(0) |
| 11 | φ-shells as renormalization; φⁿ masses; gravity φ⁻²¹⁴ | 00, 26, 33, 54, 56, notes_summary | `BoostRotation.rapidity_up_eight`, `DoubleCopy`, `GapSurvival` | refuted: φⁿ is a boost (q = φ² is no Hecke degree); at 167 φ is matter (a rotation); the real Banach contraction is 2.5×10⁻⁴ per step; φ⁻²¹⁴ is 7.9 % off α_G; masses settled negative |
| 12 | κ_c, the primon gas, the Bekenstein 1/4, the Bruhat–Tits energy | 01, 02, 05, 35, 38, 71 | `HorizonFreeEnergy.critical_hopping`, `PrimonAverage`, `FabricEntropy.cardy_eq_area`, `HorizonHecke.hecke_spectral` | corrected: κ_c = 1/(q + 1) (1/3, not 1/24); Hartnoll–Yang only inside 1/√q, kink at T_min; 1/4 is Cardy = area/4; the Bruhat–Tits "σ = ½" is the vacuum q + 1, not the critical line (refuted) |

## Every file looked at

Status: **fits** (meets the tree), **corrected**, **superseded**, **refuted**, **numerology**, **not relevant**.

### 00–22 and the loose notes (reader A)
- 00 complete journey: 8D cell, E8 projection, the cascade, φⁿ masses, cosmology → ladder fits; cap and Monster primes refuted; masses and Ω numerology
- 01 dimensional reduction: jitterbug = gravity, the trace ladder, 167 from the Voronoi cell → ladder fits (corrected); rest numerology
- 01 next steps: plan, outreach, primon theorem, κ_c → superseded (corrected)
- 01 night work plan → numerology
- 02 session discoveries → ladder and gap floor fit; rest not relevant
- 03 CM–E8 bridge → superseded
- 04 derivation roadmap → superseded
- 05 insights: Kerr crystal, bridge formula → bridge refuted; rest numerology
- 06 α chain → fits (item 1); plaquette numerology
- 07 why 167 not 163 → numerology
- 08 Koide = Hashimoto √2 → refuted (pole part fits)
- 09 letter to Timmerman → refuted claim; not to be sent as written
- 10 T1 status, Borcherds paths → superseded
- 11 harmonic theta "F₄(26)" → numerology
- 12 session synthesis → numerology; Koide refuted
- 13 emergence of time, chiral arrow → refuted
- 14 time quasicrystal → refuted / numerology
- 15 α hopping → fits (item 1); NB misnamed
- 16 jitterbug 137 golden 8D → not relevant
- 17 α from the E8 projection → graph readings numerology; rhs values as item 1
- 18 15 cells, 8D Kerr → ladder fits; "15 = 15" numerology
- 19 grand capstone → mostly numerology; fits as above
- 20 α geometric proof → links 4–6 fit or new and provable (item 1); shell links refuted
- 21 jitterbug crystallographic → fits (self-loops are the automorphism weights); d = 5 value wrong
- 22 α construction complete → α fits; spin lock refuted; rest numerology
- important.md → numerology
- todo.md → not relevant
- todo_insight.md → gap floor fits; rest numerology
- notes_summary.md → Banach part fits (the Deligne claim is wrong); φ-shells numerology

### 23–40 and insights.md (reader B)
- 23 Hecke bridge wild sector → superseded (the bijection was dropped in 37)
- 24 α closed form → fits (item 1)
- 25 163 vs 167 → superseded; golden-only refuted
- 26 α as shear, gravity path → force readings numerology; √q waves fit, corrected (a rapidity)
- 27 dimensional tower, Ogg → refuted
- 28 the geometry built → numerology
- 29 world crystal synthesis → superseded (items 5–8)
- 30 Rosetta chart → superseded; "roots only at 8D" refuted
- 31 collapse picture → not relevant
- 32 loop quantum gravity → not relevant (its "is B₂(167) Ramanujan?" is yes in the tree)
- 33 golden spectrum, mass and gravity → refuted (settled negatives)
- 34 Immirzi from horizon entropy → not relevant
- 35 vacuum digits, g−2 → structural asides as items 1, 5, 7, 12; the rest is digit and g−2 work not judged here
- 36 matter bridge → the weight-4 theta correspondence is classical (Eichler); 26/14 labels numerology
- 37 bridge completed → fits (items 2, 5); meson masses numerology
- 38 continuum limit, Dirac is hopping → fits, corrected (κ_c)
- 39 QM beachhead → spin-½ fits; Born and unitarity claims unsupported
- 40 integers axiom → not relevant
- insights.md → superseded

### 41–51 and notes.md (reader C)
- 41 Yang–Mills gap via Deligne; glueballs → existence refuted (item 9); spectrum numerology
- 42 lepton ↔ glueball → numerology
- 43 Millennium status → superseded
- 44 eleven is the propagator → numerology
- 45 continuum-limit proof → refuted
- 46 7 and 11 harmonic cap → numerology
- 47 Navier–Stokes in 24D → not relevant / numerology; 196560 corrected (item 4)
- 48 ζ ladder, Ogg, graph-RH → ladder corrected (item 4), Monster refuted, graph-RH confirmed as Ramanujan
- 49 Hilbert–Pólya on V♮ → not relevant (withdrawn in 50)
- 50 Riemann at every rung → superseded
- 51 complete synthesis → mixed: items 1–12 cover its joins; r₊/a = 1/√5 is correct arithmetic, not built
- notes.md → the weight-4 span is real (15-dim sign −1 and 26-dim sign +1 orbits); "26 = F₄" a coincidence

### 52–60 (reader D1)
- 52 C₅ mechanism → numerology (withdrawn in 55)
- 53 octonions → Schwinger → α backbone item 1; "SU(3) gap at q = 3" refuted
- 54 φ-shells and renormalization → refuted as renormalization (item 11); Banach map confirmed
- 55 the proof assembled → superseded; per-prime pieces in the tree
- 56 Fano as Kerr projection → refuted as stated; corrected into the per-prime Kerr picture (item 6)
- 57 72-diagram plan → not relevant
- 58 C₃ master integrals → numerology (its own header withdraws "CLEAN")
- 59 what C₃ reveals → numerology
- 60 session insights → numerology

### 61–77 and notes_fano_feynman.md (reader D2)
- 61 polylog arguments → numerology
- 62 C₄ period plan → superseded
- 63 C₄ PF operator → refuted (z = 1/16384 is not singular)
- 64 C₄ variety as Fano/Kerr cell → numerology
- 65 C₅ PF → numerology
- 66 session C₅ → numerology
- 67 kinematic in the Lagrangian → corrected (item 3)
- 68 session synthesis → corrected (item 3); H(263) is 23
- 69 loop hierarchy → refuted
- 70 final synthesis → numerology
- 71 Bruhat–Tits energy → refuted (item 12)
- 72 the M3 wall → the local factor fits (item 6); the RH-equivalence claim wrong
- 73 Riemann session → not relevant
- 74 Coxeter exponents vs irregular primes → corrected (the primes it hit are the rank-24 mass primes)
- 75 GUE test → superseded (the right null is Kesten–McKay and GOE)
- 76 Weyl vectors, Heegner discriminants → refuted (the "167-only" set is the Legendre symbol)
- 77 the pincer and flip audit → RH history; physics entries in items 3, 5, 7
- notes_fano_feynman.md → items 5, 7, 10; the rest interpretation

## New and provable (not built)
1. The full α, written fresh (not from the older thesis Lean): the rhs invariants from `B167`, det A = −768, the unique digits, and a kernel-checked enclosure of 137.035999084 (item 1).
2. The trapping threshold 2 sinh η on the (q + 1)-regular tree (item 2).
3. The vertex walk counts as a ballot expansion in the Hecke basis, and matter over photon ≤ (80/3)·sech^k η (item 3).
4. The ζ ladder: the numerator of ζ(1 − k) is ±1 exactly at the weights with no cusp form (item 4).
