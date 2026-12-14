# Everything the thesis readers looked at (2026-12-14)

**Correction (2026-12-14, Tom: "its not fited the resolvent is from lfmdb", "astra posioned it I coorected it").** The
readers called the α digits fitted because two thesis lines said so ("digits calibrated per Ch9 §9.5.1", THE_PICTURE l.461's
"14 admissible alternatives"). Those lines were wrong insertions by another tool and Tom has corrected them. The thesis's own
Ch 6 §6.4.5 proves the digits are the unique integer solution of a system whose right-hand side is eight named B₂(167)
invariants, from LMFDB Hecke data. The two rows below are corrected in place.

Tom: "I would like an actual list of stuff looked at". Source: `new-physics/thesis_final` (latest push 2026-11-28).
Eight readers in two rounds. Status words: **built** (in the tree), **building** (a module agent is on it now),
**not built**, **negative**, **fitted** (the thesis tuned it), **dropped**.

## Round 1 (all chapters except 1, 2, 3, 16)

### Reader A: Ch 9, 12, 13, 15
| # | item | where | status |
|---|---|---|---|
| 1 | AdS horizon equation is a Hecke factor | Ch12 §12.4.1d l.2677–2685, 2737; Ch9 §9.3.7 l.993–1009 | built: `RH.HorizonHecke` |
| 2 | Serre/Kesten–McKay limit is an SU(2) class law | Ch9 §9.1.3 l.275 | built: `RH.HeckeAngleLaw` |
| 3 | deconfinement surface, Frobenius traces as couplings | Ch9 §9.3.7 l.899–919 | built: `RH.FrobeniusCouplings` |
| 4 | Kazakov–Migdal = matrix-weighted Ihara zeta | Ch9 §9.6 l.3926–3933 | building: `HeckeGauge` |
| 5 | double copy doubles the rapidity | Ch12 §12.1.3 l.339 | built: `RH.DoubleCopy` |
| 6 | 8D extremal cell = vacuum boost at q = φ² | Ch12 §12.4.1e l.2981–3044 | not built |
| 7 | irregular primes 691, 3617 | Ch13 l.3049 | 691 built (`ExchangeCoupling`); 3617 building (`Rank24Ladder`) |
| 8 | Kerr trapping threshold = 2 sinh η | Ch15 §15.7.3 l.808 | not built |
| 9 | Lee–Yang for every Hecke operator | Ch15 §15.10.3 l.1157 | built: `RH.HeckeLeeYang` |
| 10 | concentration bound (H−1)e^{−dt} | Ch15 §15.10.9 l.1450 | building: `GapSurvival` |
| – | glueball ratios 11/8, 12/8 vs lattice 1.437, 1.549 | Ch9 l.319 | negative |
| – | β_eff = 30.9 vs 11 | Ch9 l.552 | negative |
| – | α_G with 25/27 | Ch15 l.1700, Ch12 l.112 | negative (−611 ppm, −27σ) |
| – | colour factor 1.76 ≈ √3 | Ch9 | dropped (1.7% match) |

### Reader B: Ch 7, 8, 10
| # | item | where | status |
|---|---|---|---|
| 1 | E8 anisotropy at degree 8 is τ(n) | Ch8 §8.3.7 l.1317–1345, 1361 | building: `E8Anisotropy` |
| 2 | "chirality" is detailed balance | Ch7 §7.4.1 l.2501–2523; Ch10 §10.5 l.2552–2580 | built: `RH.Exchange167` (`chiral_iff`) |
| 3 | quaternion genus as rank-4 rung (Frobenius of X₀(167)) | Ch10 §10.1.4 l.480–530; Ch7 §7.7.1d l.3741–3757 | not built (needs Eichler–Shimura, Jacquet–Langlands) |
| 4 | golden unit as a boost on Heegner heights | Ch7 l.1233–1300, 1936–1940 | not built; physics side refuted by the thesis |
| 5 | weight-4 harmonic image = 26-dim constituent | Ch8 §8.6.2 l.1897–1956 | not built (heavy) |
| 6 | tau g−2 prediction | Ch7 §7.5.4 l.2642–2660 | negative (about 1.3% low, SM value from memory) |
| 7 | PMNS determinant-ratio rule | Ch7 §7.6.1 l.2994–3000 | negative (1 angle of 3) |
| 8 | CKM angle β | Ch7 l.3127–3140 | negative (2.6σ, the thesis's own) |
| 9 | α_s = 1/√72 | Ch7 l.3060–3071 | fitted |
| – | hadron masses, lepton masses and Koide, quark formulas, Z-pole corrections, corrected Weinberg | Ch7, Ch10 l.2893 | fitted |

### Reader C: Ch 5, 6, 11, 14
| # | item | where | status |
|---|---|---|---|
| 1 | Hecke-angle law = SU(2) with one adjoint letter | Ch5 §5.5.5 (xxvi) l.4570–4606 | built: `RH.HeckeAngleLaw` |
| 2 | gap pinned from above, falls to (√2−1)² | Ch14 §14.4.3 l.455–500 | not built |
| 3 | 83 at level 167 as 691 at rank 16 | Ch5 §5.5.6 l.5461 | built: `RH.Exchange167` (8217 is the matter part only; cusp is 90387) |
| 4 | doubling defect as a central charge | Ch14 l.520–617 | not built |
| 5 | "walk budget" is the boost | Ch11 §11.6.3 l.2036–2046; Ch5 l.1638–1643 | not built (trivial) |
| 6 | golden sector as SU(2) characters | Ch5 l.1923–1930, 1979–1997 | not built |
| 7 | Ollivier–Ricci curvature sign at q = 2, 3, 5, 7 | Ch11 §11.6.7 l.2418–2440 | not run |
| 8 | Bekenstein 4 as three Legendre symbols | Ch5 l.4526–4534 | not built (low value) |
| 9 | Weinberg from Ch6 | Ch5 l.1505, 1625; Ch6 l.886, 1062–1065, 1464 | negative (all) |
| – | pencil as Frobenius on H¹(X₀(167)); Hawking–Page dictionary; quartic sign | Ch5 items xii, xiv, xxiii, xxvi | already in the tree |
| – | α digits | Ch6 §6.4.5 l.1070–1076, Route 2 l.991–998 | **not fitted** (corrected 2026-12-14, Tom): the unique integer solution of A·c = rhs, det A = −768, every rhs entry a named B₂(167) invariant from the LMFDB Hecke data 167.2.a.a + 167.2.a.b; no α, no measured input. The thesis lines "digits calibrated per Ch9 §9.5.1" and "14 admissible alternative right-hand sides" were wrong insertions by another tool and are corrected in the thesis |
| – | four-force integer tables | Ch5 companion | chosen (the forces were picked) |

### Reader D: Ch 4
| # | item | where | status |
|---|---|---|---|
| 1 | E8's first break of round symmetry is Δ | §4.1.4c l.825–852 | building: `E8Anisotropy` |
| 2 | Kerr/CFT temperatures = vacuum boost | §4.1.4d l.2429–2449 | built: `RH.KerrCFT` |
| 3 | Hecke tree's Plancherel law; Wilson vs Hecke at higher spin | §4.1.4 (vii) l.1474–1500 | built: `RH.HeckeAngleLaw` (Wilson matches spin ½ only) |
| 4 | golden operator tells the two rank-16 classes apart | §4.1.4 l.874–1080 | not built |
| 5 | time-odd sector golden at 107, 167 | §4.6.9 l.12294–12320 | not built (no Brandt data at 107, 67) |
| 6 | no Hecke-equivariant 15 → 8 → 4 reduction | §4.5.2b l.7945–7968 | not built (hard) |
| 7 | BTZ edge as the q = 2 dual rapidity | §4.6.9 l.12205–12222 | dropped (low value, in the tree) |
| 8 | golden extremality as a boost | §4.1.2 l.196, l.390 | dropped (numerology risk) |
| – | resolvent and α; prism and zero count; Moore attractors; Kerr/CFT across dimensions | §4.7.2, §4.7.3, l.4778, l.2136 | left out |

## Round 2 (targeted at what is built)

### Reader E: gauge law and mass gap (Ch 8, 9, 15; notes/wilson_action.md, notes/Banach_fx_pt.md, DIPOLE_INVOLUTION_WEDGE; ym_gap; Seth's branch)
| # | item | status |
|---|---|---|
| 1 | Hecke law = Kazakov–Migdal integrand on a cycle (Ch9 §9.6; Ch5 l.4577–4618) | building: `HeckeGauge` |
| 2 | Hecke weight as a plaquette action; 2D gap L·log(3q) vs Wilson 0.157·L at q = 2 | building: `HeckeGauge` |
| 3 | concentration bound as a doubling-defect bound (Ch15 l.1417–1456) | building: `GapSurvival` |
| 4 | ClassDefect with the Hecke link law: ρ ≤ sech η, cannot reach the glueball | building: `HeckeGauge` |
| 5 | SU(3) with one adjoint letter: Z = 1/((1−r²)(1−r³)), triality ≠ 0 moments vanish | building: `HeckeGauge` (partial) |
| 6 | Seth's `cHat β k` = `decayRatio k (β/2)` | not built (his code stays out) |
| 7 | swing of the Hecke weight, tanh K = 1/q | building: `HeckeGauge` |
| – | K < UJ | not a Lean statement in Seth's clone (only `REJOIN.md`) |
| – | odd moments as confinement; staple collapse; q → ∞ as continuum; √n_c ratio | dropped |

### Reader F: physical numbers through the proved objects (Ch 2, 6, 7, 10, 15; QED_G2_THREAD, LEPTON_BANACH, cell_action_lepton_audit, THE_PICTURE)
Numbers checked: α⁻¹ (**not fitted**, corrected 2026-12-14: 137 + resolvent + the digits from named B₂(167) invariants; 137.035999084 equals CODATA 2018 to the digit, and lies 9.3×10⁻⁸ (4.4σ) below CODATA 2022's 137.035999177(21)), α_s (picked; 0.17σ), m_μ/m_e, m_τ/m_e (fitted), m_p/m_e (fitted; −77.5σ), hadron masses (fitted), glueballs (Λ input), Koide (inherits fits), PMNS (picked), CKM (picked; β 2.6σ), Z-pole widths (fitted), a_e, a_μ (fitted; a_e 5.5σ), a_τ (conditional), QED C₂–C₄ (standard QED), C₅ = −3C₄ + 2/13 (conjecture; 17 fractions fit), α_G (−27σ), Ω_Λ = 13/19 (picked; framework's own Λ negative).
Closed-form search over a fixed grammar (4,240 and 33,376 expressions): hits equal chance (344 vs 332; 1,743 vs 1,916). Negative.
| # | structural join | status |
|---|---|---|
| 1 | the thesis's u = t/(1+2t²) is the AdS₅ horizon equation (Ch6 l.271–316) | building: `HorizonFreeEnergy` |
| 2 | the α/lepton domain is a rapidity ordering (THE_PICTURE l.301, 316) | building: `GapSurvival` |
| 3 | Ch15 "gap survival" is the time-dilation bound (l.112–118) | building: `GapSurvival` |
| 4 | Ch10's Wilson fermion is the horizon equation (l.1329–1357, 2440–2470) | building: `HorizonFreeEnergy` |
| 5 | gravity's φ⁻²¹⁴ as a Kesten–McKay moment | not built (physics negative) |
| 6 | α backbone 144 = vacuum 127 + cusp 17 | building: `GapSurvival` |
| 7 | β*(q) read as a 4D coupling | negative |
| 8 | 9/8 = cosh²η₂ at every level; α_s rewrite | dropped (chance) |

### Reader G: black holes and the fabric (Ch 4 BH sections, Ch 12, BLACK_HOLE_SUBSTRATE_MECHANISM, E8_CM_BPS_HARTNOLL_BRIDGE, DERIVATION_FROM_HARTNOLL_PRIMON, notes/cm_bps_source_bridge)
| # | item | status |
|---|---|---|
| 1 | off-shell free energy: its slope is the Hecke factor; perfect square at the photon (Ch12 l.2724–2740) | building: `HorizonFreeEnergy` |
| 2 | Plancherel average of the horizon factor: Hartnoll–Yang (91) only inside 1/√q; third-order kink at T_min | building: `PrimonAverage` |
| 3 | Cardy = area/4; S₊S₋ = (2πJ)² is αβ = q | building: `FabricEntropy` |
| 3′ | entropy as log of a class number or other count | negative (Gelfond–Schneider) |
| 4 | AdS radii are the reciprocals of the Frobenius pair; T_R/T_L = 1/(d−1) | building: `HorizonFreeEnergy` |
| 5 | one-prime charged primon gas converges up to the small hole | building: `FabricEntropy` |
| 6 | 5D two-spin Myers–Perry: Ramanujan bound = extremality | building: `HorizonFreeEnergy` |
| 6′ | AdS at ranks 8–32 (q = 4/3, 8/7, …); equal-spin Myers–Perry in D = 2n | negative |
| 7 | CM/BPS attractor = complex horizon of the over-extremal hole | building: `FabricEntropy` |
| 8 | BTZ threshold | dropped (low value, in the tree) |
| – | G, α_G, Λ from the proved objects | negative (none parameter-free) |

### Reader H: the ladder above rank 16 (Ch 3, Ch 14, appendices D–G, notes rh_32d, jitterbug, fold_photon, hartnoll_turok_packing_bridge, packing_cascade_bridge; Dummigan–Fretwell arXiv:2003.08703)
The thesis has no rank-24 masses or T₂ matrix; the reader computed them.
| # | item | status |
|---|---|---|
| 1 | every prime of the rank-24 Siegel mass (131, 283, 593, 617, 691, 3617, 43867) divides a gap | building: `Rank24Ladder` |
| 2 | the Leech lattice counts the gaps of rungs 16 and 24 | building: `Rank24Ladder` |
| 3 | rank-24 matter = the photon with E₁₂ swapped for Δ; three ε⁴-boosted rank-16 blocks | building: `Rank24Ladder` |
| 4 | rank-24 mass-weighted averages (65520/691, 2730/691); Leech–A₁²⁴ reciprocity | building: `Rank24Ladder` |
| 5 | anisotropy ladder at degree 4 (E8², D16⁺, E8³, E8⁴, rank 32) | not built (joins `E8Anisotropy` once it lands) |
| 6 | Leech's degree-12 anisotropy is Δ² | not built (no Leech lattice in the built tree) |
| 7 | the 240 bridge E₄E₁₂ − E₁₆ = c·E₄Δ (Ch14 Thm 14.8.1) | building: `Rank24Ladder` |
| – | "gap divisible by numerator of B_{4k}/8k" | holds at ranks 24, 32 for weight-4k modes; fails at 16 |
| – | 1 − Σπ² ≈ 0.69143 vs 691; 0.3457 or 115830/691² vs Weinberg; 196560 factorisation; 1/156; appendices F, G integer matches; rh_32d's O(2,32); 691² as two modes; three generations | dropped |
