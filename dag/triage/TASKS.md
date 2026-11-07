# Triage tasks for the intake backlog (2026-11-06)

Tom: "can you make task please and delegate this to a bunch sonnets to process". One Sonnet agent per batch writes
`dag/triage/<batch>.tsv` and `dag/triage/<batch>.md` and nothing else; filing into the DAG is done afterwards, one unit at a
time, from these verdicts. Inputs: `dag/DUPSCAN.md`, `dag/dupscan.tsv` (statement-identical matches), `dag/ROUTES.md` (routes).

## B1_tower — Tower / cascade route (rh_of_cascadeBridge, dimension collapse rungs) (10 files)

- [ ] `intake/raw/plans_2026-11-01/connect_groups/BrandtCharpoly.lean`
- [ ] `intake/raw/plans_2026-11-01/hodge/Hodge.lean`
- [ ] `intake/raw/plans_2026-11-02/es_tower/EsTower.lean`
- [ ] `intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean`
- [ ] `intake/raw/plans_2026-11-03/fill/FillM13.lean`
- [ ] `intake/raw/plans_2026-11-03/fill/FillM3M7.lean`
- [ ] `intake/raw/plans_2026-11-03/fill/FillM8.lean`
- [ ] `intake/raw/plans_2026-11-05/dimension_collapse/DimCascade.lean`
- [ ] `intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean`
- [ ] `intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean`

## B2_jensen_debruijn — Jensen / Polya / de Bruijn-Newman route (rh_of_realRooted_near_zero) (12 files)

- [ ] `intake/raw/plans_2026-11-01/debruijn/Connect.lean`
- [ ] `intake/raw/plans_2026-11-01/debruijn/DeBruijnLadder.lean`
- [ ] `intake/raw/plans_2026-11-01/jensen/Jensen.lean`
- [ ] `intake/raw/plans_2026-11-01/jensen/LogConcave.lean`
- [ ] `intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean`
- [ ] `intake/raw/plans_2026-11-03/fill/FillDeBruijn.lean`
- [ ] `intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/CubicDisc.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/JensenClosed.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/PacketFlip.lean`

## B3_linecount_ef — Line count / explicit formula / Lagarias route (12 files)

- [ ] `intake/raw/plans_2026-10-30/ZetaPoleDoor.lean`
- [ ] `intake/raw/plans_2026-11-05/dimension_collapse/CollapseBridge.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/DLadderMap.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/HodgeOfDensity.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/NaturalOfMeasure.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/XiLine.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/XiReflect.lean`
- [ ] `intake/raw/plans_2026-11-05/line_count/EFBridge.lean`
- [ ] `intake/raw/plans_2026-11-05/line_count/LineCount.lean`
- [ ] `intake/raw/plans_2026-11-05/line_count/PoissonCount.lean`
- [ ] `intake/raw/plans_2026-11-05/line_count/Tie.lean`
- [ ] `intake/raw/plans_2026-11-05/line_count/Wire.lean`

## B4_widen_stitch — Widening / stitched route (LIVE: widen_core) (26 files)

- [ ] `intake/raw/plans_2026-10-30/window_doors/Lucas.lean`
- [ ] `intake/raw/plans_2026-10-30/window_doors/PhotonFree.lean`
- [ ] `intake/raw/plans_2026-10-31/connes_consani/Main.lean`
- [ ] `intake/raw/plans_2026-10-31/connes_consani/Open.lean`
- [ ] `intake/raw/plans_2026-10-31/sonnet_grind/ArchFacts.lean`
- [ ] `intake/raw/plans_2026-10-31/sonnet_grind/FourthMoment.lean`
- [ ] `intake/raw/plans_2026-10-31/sonnet_grind/Hurwitz.lean`
- [ ] `intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean`
- [ ] `intake/raw/plans_2026-10-31/sonnet_grind/Stitch.lean`
- [ ] `intake/raw/plans_2026-10-31/sonnet_grind/Unfilled.lean`
- [ ] `intake/raw/plans_2026-11-01/ccfill/CCFill.lean`
- [ ] `intake/raw/plans_2026-11-03/attack_thermal/ArchSplit.lean`
- [ ] `intake/raw/plans_2026-11-03/door_widen/DoorWiden.lean`
- [ ] `intake/raw/plans_2026-11-03/stitches/Stitches.lean`
- [ ] `intake/raw/plans_2026-11-03/widen_prime/WidenPrime.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/GalerkinStep.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/ResonanceStrip.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/StripCS.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenCoreHammer.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenDilate.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenEps.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenHammer.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenKernelNoGo.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenTwo.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenTwoQ.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean`

## B5_golden_lattice — Golden / E8 / lattice / packing routes (28 files)

- [ ] `intake/raw/plans_2026-10-31/cfsg/A4S4.lean`
- [ ] `intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean`
- [ ] `intake/raw/plans_2026-10-31/golden_icosian/IcosianData.lean`
- [ ] `intake/raw/plans_2026-10-31/golden_icosian/IcosianGroup.lean`
- [ ] `intake/raw/plans_2026-10-31/thermo_47/Core.lean`
- [ ] `intake/raw/plans_2026-10-31/thermo_47/Jitter.lean`
- [ ] `intake/raw/plans_2026-10-31/thermo_47/Packing.lean`
- [ ] `intake/raw/plans_2026-10-31/thermo_47/Theta.lean`
- [ ] `intake/raw/plans_2026-10-31/thermo_47/Tower.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_groups/BrandtGolden.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_groups/CoxeterFrobenius.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_groups/E8Arithmetic.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_groups/Octavians.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean`
- [ ] `intake/raw/plans_2026-11-01/e8fold/E8Fold.lean`
- [ ] `intake/raw/plans_2026-11-01/packing/CohnElkiesBesideWeil.lean`
- [ ] `intake/raw/plans_2026-11-01/packing/E8Theta.lean`
- [ ] `intake/raw/plans_2026-11-01/packing/MassFormula.lean`
- [ ] `intake/raw/plans_2026-11-01/packing_mine/DualCertificate.lean`
- [ ] `intake/raw/plans_2026-11-01/packing_mine/GeomTail.lean`
- [ ] `intake/raw/plans_2026-11-02/sphere_packing/check/AxiomCheck.lean`
- [ ] `intake/raw/plans_2026-11-02/sphere_packing_mathinc/check/AxiomCheck.lean`
- [ ] `intake/raw/plans_2026-11-03/fold_door/FoldDoor.lean`
- [ ] `intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/EulerPoisson.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/Regroup.lean`
- [ ] `intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean`
- [ ] `intake/raw/plans_2026-11-06/golden_fold/GoldenFoldVacuous.lean`

## B6_triangle_horn — Triangle groups / horn / scattering / sheet swap (19 files)

- [ ] `intake/raw/plans_2026-11-01/scattering/Scattering.lean`
- [ ] `intake/raw/plans_2026-11-02/rh_curves/PointCounts.lean`
- [ ] `intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean`
- [ ] `intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean`
- [ ] `intake/raw/plans_2026-11-03/attack_curves/Rankin.lean`
- [ ] `intake/raw/plans_2026-11-03/attack_curves/Rung.lean`
- [ ] `intake/raw/plans_2026-11-03/companion/Companion.lean`
- [ ] `intake/raw/plans_2026-11-03/fold_orbits/FoldOrbits.lean`
- [ ] `intake/raw/plans_2026-11-03/horn/Horn.lean`
- [ ] `intake/raw/plans_2026-11-03/horn_v2/HornWick.lean`
- [ ] `intake/raw/plans_2026-11-03/ladder_ring/LadderRing.lean`
- [ ] `intake/raw/plans_2026-11-03/scan/check_exact.lean`
- [ ] `intake/raw/plans_2026-11-03/scan/check_feeds.lean`
- [ ] `intake/raw/plans_2026-11-03/screw/Screw.lean`
- [ ] `intake/raw/plans_2026-11-03/sheet_swap/SheetSwap.lean`
- [ ] `intake/raw/plans_2026-11-03/stepanov_chase/StepanovChase.lean`
- [ ] `intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean`
- [ ] `intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean`
- [ ] `intake/raw/plans_2026-11-03/triangle_geometric/TriangleGeometric.lean`

## B7_ruelle_leeyang — Lee-Yang / Ruelle / Bost-Connes routes (17 files)

- [ ] `intake/raw/plans_2026-11-01/bostconnes/BCGNS.lean`
- [ ] `intake/raw/plans_2026-11-01/bostconnes/BCLeeYang.lean`
- [ ] `intake/raw/plans_2026-11-01/bostconnes/BCPartition.lean`
- [ ] `intake/raw/plans_2026-11-01/bostconnes/BCSpec.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_leeyang/Composites.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_leeyang/RealZeroDoor.lean`
- [ ] `intake/raw/plans_2026-11-01/connect_leeyang/XiHub.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/AsanoLemma.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/Brandt167.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/BrandtData.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/Full.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/Ising167.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/PrimonFerromagnet.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean`
- [ ] `intake/raw/plans_2026-11-01/ruelle/Proof.lean`

## B8_doors_misc — Doors, bridge ports and the rest (33 files)

- [ ] `intake/raw/plans_2026-10-31/connes_vansuijlekom/Finite.lean`
- [ ] `intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean`
- [ ] `intake/raw/plans_2026-10-31/doubling/Doubling.lean`
- [ ] `intake/raw/plans_2026-11-01/bet/Bet.lean`
- [ ] `intake/raw/plans_2026-11-01/bridge_port/ArgumentPrinciple.lean`
- [ ] `intake/raw/plans_2026-11-01/bridge_port/Connect.lean`
- [ ] `intake/raw/plans_2026-11-01/bridge_port/GramPhotonSplit.lean`
- [ ] `intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean`
- [ ] `intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean` — split into its own unit (Tom 2026-11-06: "split kappa off
  into its own thing I feel like there is issues with kappa"). Compiles at the pin with ArgumentPrinciple and VisibleZeros,
  17 theorems, all `[propext, Classical.choice, Quot.sound]` (work_unit42/kappa_check). Open questions before filing: only
  the bare-level `visible_on_line_of_κf` is ported; the tower form, `KappaOne` (open in OpenAI's tree) and
  `riemannHypothesis_of_kappaOne` are not (Hecke-theta cone, 310 modules, unchecked); wiring to rh-lean needs a
  `LevelZeroSum` for ξ, which neither tree has (bridge_port/NOTES.md); its import of bridge_port.ArgumentPrinciple must be
  re-pointed at the sealed RH.ArgumentPrinciple.
- [ ] `intake/raw/plans_2026-11-01/bridge_port/VisibleZeros.lean`
- [ ] `intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean`
- [ ] `intake/raw/plans_2026-11-01/counting/Counting.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door1/Door1.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door2/Door2.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door3/B_scratch.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door3/Door3.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door3/Door3Gas.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door3/Gas_scratch.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/door4/Door4.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/ghost/Ghost.lean`
- [ ] `intake/raw/plans_2026-11-01/doors/hzero/HZero.lean`
- [ ] `intake/raw/plans_2026-11-01/flips/Flips.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/Casimir.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/FirstFailure.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/KreinGuptaBleuler.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/Shedding.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/SpecZCohomology.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/WeightDynamic.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/WeilHodge.lean`
- [ ] `intake/raw/plans_2026-11-01/paths/WeilRiemannRoch.lean`
- [ ] `intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean`
- [ ] `intake/raw/plans_2026-11-01/span/Span.lean`
- [ ] `intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean`
