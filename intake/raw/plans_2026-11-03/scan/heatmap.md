# Connection density: area x area

Cell = 00-99, sqrt-scaled strength (sum of pair scores / sqrt(n_a n_b), 99 = the strongest cell among these areas); `..` = no pair. Flag after the number: `I` import link (transitive), `r` reference link (one names a definition of the other), `c` copy link (they define >= 4 of the same names: sibling copies of one body of work), `s` co-mentioned in STITCHES.md, blank = none of the three (a hidden candidate). Module = area here (see `scripts/connections_scan.py` header). Full matrix: `matrix.json`.

```
     01  02  03  04  05  06  07  08  09  10  11  12  13  14  15  16  17  18  19  20  21  22  23  24  25  26  27  28  29  30  31  32  33  34  35  36  37  38  39  40 
01    -  07  07r 04r ..  ..  ..  09  ..  ..  05  16r 06  06I 12I 12I 08r 04  08I 10I 04r 05  14I 07I 07r ..  ..  03I 06s 12I 05r 13  04r 02I ..  03r 07I 05  ..  10r
02   07   -  07I 02  ..  ..  24I ..  ..  17I ..  ..I ..  ..  22I ..  03  15  20  ..I 05r ..  ..  04I 09I ..  ..  ..  12  ..  ..  ..  ..  ..I ..  ..  ..  ..I ..  04 
03   07r 07I  -  02I ..  ..  47I 02  ..  23I ..  ..  ..  14r ..  ..  ..  ..  ..  ..  ..  ..  33I ..  07r ..  39I ..  12r ..  ..  ..  ..  ..  ..  06r 14r ..  ..  ..I
04   04r 02  02I  -  ..  ..  ..  ..  ..  ..I 03r ..  ..  ..  ..  ..  ..r ..  ..  ..  06r ..  ..  05  13I ..  ..r ..  04  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  .. 
05   ..  ..  ..  ..   -  53c ..  ..  50c ..  02  ..  ..  ..  ..  08  04  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..r ..  ..  ..  ..  ..  ..  ..  28r .. 
06   ..  ..  ..  ..  53c  -  ..  ..  56c ..  03  ..  ..  ..  ..  10  04  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..r ..  ..  ..  ..  ..  ..  ..  29  .. 
07   ..  24I 47I ..  ..  ..   -  ..  ..  99  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  .. 
08   09  ..  02  ..  ..  ..  ..   -  ..  ..  18  51  16I 06  ..I ..  ..r ..I 09  36I ..  17c ..  ..  ..  ..  ..  ..r ..  ..  ..  ..  09  ..I ..  16r ..  07  ..r .. 
09   ..  ..  ..  ..  50c 56c ..  ..   -  ..  03  ..  ..  ..  ..  11  04  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  31  .. 
10   ..  17I 23I ..I ..  ..  99  ..  ..   -  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  .. 
11   05  ..  ..  03r 02  03  ..  18  03  ..   -  32  ..  10I ..  ..  ..  ..  23I 21r ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..r ..  11  ..  ..  ..  ..s 08  ..  .. 
12   16r ..I ..  ..  ..  ..  ..  51  ..  ..  32   -  ..  03  ..  ..  ..  05  14  52I ..r ..  ..  24I ..  ..  ..  ..  ..  ..  ..  ..  35I ..I ..  ..  05  31I ..  .. 
13   06  ..  ..  ..  ..  ..  ..  16I ..  ..  ..  ..   -  02r 06I 07I 05  05  03s ..I 02r 23r ..  02r ..r 09r ..  10I 02s ..  ..  ..  ..  02I 07  13r ..  ..  ..r 05c
14   06I ..  14r ..  ..  ..  ..  06  ..  ..  10I 03  02r  -  03I 05I 02I 03  10r 10I ..r ..I 16I 05r 01r ..  ..  ..I 06r ..  ..  ..  02  ..I ..I 02  17c ..  ..r 03s
15   12I 22I ..  ..  ..  ..  ..  ..I ..  ..  ..  ..  06I 03I  -  11I 05  36  53I ..  ..I ..  ..  ..s ..  ..  ..  ..I 22  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  16I
16   12I ..  ..  ..  08  10  ..  ..  11  ..  ..  ..  07I 05I 11I  -  ..  ..  04I 06I 12I ..  ..  ..s ..  ..  ..  ..I ..  ..  07r ..  ..  ..I ..  ..  ..  ..  ..r 17I
17   08r 03  ..  ..r 04  04  ..  ..r 04  ..  ..  ..  05  02I 05  ..   -  11  04  ..I 03  07  ..  ..  03  ..  ..  ..  02  ..  05r ..  ..  02I ..  ..  ..  04  ..r .. 
18   04  15  ..  ..  ..  ..  ..  ..I ..  ..  ..  05  05  03  36  ..  11   -  24  ..  25r ..  ..  ..  ..  ..  ..  ..  16  ..  ..  ..  ..  16  ..  03  04  10  ..  06 
19   08I 20  ..  ..  ..  ..  ..  09  ..  ..  23I 14  03s 10r 53I 04I 04  24   -  08I ..r ..  ..I ..I ..r ..  ..  ..I 18s ..  ..s ..  05  ..I ..  ..  ..s 04  ..r 12s
20   10I ..I ..  ..  ..  ..  ..  36I ..  ..  21r 52I ..I 10I ..  06I ..I ..  08I  -  ..I ..  ..  ..  ..r ..I ..  ..r ..  ..  ..I ..  10I ..I ..  ..c ..I 07I ..  ..I
21   04r 05r ..  06r ..  ..  ..  ..  ..  ..  ..  ..r 02r ..r ..I 12I 03  25r ..r ..I  -  ..s ..  10s ..r 11  ..  ..I 07r ..  ..r ..  ..r 26I ..  ..  ..r ..r ..  06r
22   05  ..  ..  ..  ..  ..  ..  17c ..  ..  ..  ..  23r ..I ..  ..  07  ..  ..  ..  ..s  -  ..  ..  ..  ..  ..  ..  ..s ..  ..  ..  ..  ..  ..  13r ..  ..  ..  ..s
23   14I ..  33I ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  16I ..  ..  ..  ..  ..I ..  ..  ..   -  ..  ..r ..  ..I ..  18I ..  ..  ..  ..  ..  ..  07I 16I ..  ..  ..I
24   07I 04I ..  05  ..  ..  ..  ..  ..  ..  ..  24I 02r 05r ..s ..s ..  ..  ..I ..  10s ..  ..   -  02  ..  ..  ..  09r ..  ..r ..r 44I ..I ..  ..r ..r 25I ..  ..r
25   07r 09I 07r 13I ..  ..  ..  ..  ..  ..  ..  ..  ..r 01r ..  ..  03  ..  ..r ..r ..r ..  ..r 02   -  ..  ..  ..  ..r ..  ..  ..  ..  ..r ..  ..r 02r ..  ..  ..r
26   ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  09r ..  ..  ..  ..  ..  ..  ..I 11  ..  ..  ..  ..   -  ..  42I ..  ..  ..  ..  ..  04I 29  ..  ..  ..  ..r .. 
27   ..  ..  39I ..r ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..I ..  ..  ..   -  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  .. 
28   03I ..  ..  ..  ..  ..  ..  ..r ..  ..  ..  ..  10I ..I ..I ..I ..  ..  ..I ..r ..I ..  ..  ..  ..  42I ..   -  ..  ..  ..  ..  ..  ..  19  ..  ..  ..  ..r ..I
29   06s 12  12r 04  ..  ..  ..  ..  ..  ..  ..  ..  02s 06r 22  ..  02  16  18s ..  07r ..s 18I 09r ..r ..  ..  ..   -  ..  ..  ..  ..  ..  ..  05  09r 04  ..  05s
30   12I ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..   -  ..  30  ..  ..  ..  ..  ..  ..  ..  .. 
31   05r ..  ..  ..  ..r ..r ..  ..  ..  ..  ..r ..  ..  ..  ..  07r 05r ..  ..s ..I ..r ..  ..  ..r ..  ..  ..  ..  ..  ..   -  ..  ..  ..I ..  ..  ..  ..  ..r 06 
32   13  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..r ..  ..  ..  ..  ..  30  ..   -  ..  ..  ..  ..  ..  ..  ..  .. 
33   04r ..  ..  ..  ..  ..  ..  09  ..  ..  11  35I ..  02  ..  ..  ..  ..  05  10I ..r ..  ..  44I ..  ..  ..  ..  ..  ..  ..  ..   -  ..I ..  ..  ..  26  ..  .. 
34   02I ..I ..  ..  ..  ..  ..  ..I ..  ..  ..  ..I 02I ..I ..  ..I 02I 16  ..I ..I 26I ..  ..  ..I ..r 04I ..  ..  ..  ..  ..I ..  ..I  -  ..  02  ..  ..I ..  ..I
35   ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  07  ..I ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  ..  29  ..  19  ..  ..  ..  ..  ..  ..   -  ..  ..  ..  ..r .. 
36   03r ..  06r ..  ..  ..  ..  16r ..  ..  ..  ..  13r 02  ..  ..  ..  03  ..  ..c ..  13r 07I ..r ..r ..  ..  ..  05  ..  ..  ..  ..  02  ..   -  03  ..  ..  .. 
37   07I ..  14r ..  ..  ..  ..  ..  ..  ..  ..s 05  ..  17c ..  ..  ..  04  ..s ..I ..r ..  16I ..r 02r ..  ..  ..  09r ..  ..  ..  ..  ..  ..  03   -  ..  ..  ..s
38   05  ..I ..  ..  ..  ..  ..  07  ..  ..  08  31I ..  ..  ..  ..  04  10  04  07I ..r ..  ..  25I ..  ..  ..  ..  04  ..  ..  ..  26  ..I ..  ..  ..   -  ..  .. 
39   ..  ..  ..  ..  28r 29  ..  ..r 31  ..  ..  ..  ..r ..r ..  ..r ..r ..  ..r ..  ..  ..  ..  ..  ..  ..r ..  ..r ..  ..  ..r ..  ..  ..  ..r ..  ..  ..   -  .. 
40   10r 04  ..I ..  ..  ..  ..  ..  ..  ..  ..  ..  05c 03s 16I 17I ..  06  12s ..I 06r ..s ..I ..r ..r ..  ..  ..I 05s ..  06  ..  ..  ..I ..  ..  ..s ..  ..   - 
```

Legend:

- 01 `11-02/e8_hodge` (2020 declarations)
- 02 `10-31/ricci` (693 declarations)
- 03 `11-01/connect_flt` (321 declarations)
- 04 `10-31/cfsg` (962 declarations)
- 05 `11-03/triangle_family` (180 declarations)
- 06 `11-03/triangle_geometric` (96 declarations)
- 07 `11-01/levelinv` (24 declarations)
- 08 `11-01/connect_leeyang` (130 declarations)
- 09 `11-02/triangle_trace` (50 declarations)
- 10 `11-01/cmfrob` (18 declarations)
- 11 `core:RH_P2M` (26 declarations)
- 12 `core:RH_PencilGaps` (18 declarations)
- 13 `11-01/doors` (289 declarations)
- 14 `11-03/fill` (565 declarations)
- 15 `10-30/window_doors` (36 declarations)
- 16 `11-01/connect_weil` (133 declarations)
- 17 `11-02/berrykeating` (779 declarations)
- 18 `core:RH_Shot` (32 declarations)
- 19 `11-03/stitches` (30 declarations)
- 20 `core:RH_WeilParity` (52 declarations)
- 21 `11-01/bridge_port` (127 declarations)
- 22 `11-01/polya` (213 declarations)
- 23 `11-01/ramanujan167` (48 declarations)
- 24 `core:RH_BrandtTower` (81 declarations)
- 25 `11-01/connect_groups` (194 declarations)
- 26 `10-31/golden_kernel` (40 declarations)
- 27 `11-01/flt167` (44 declarations)
- 28 `10-31/golden_ladder` (49 declarations)
- 29 `11-01/specz_examples` (42 declarations)
- 30 `11-03/ladder_ring` (56 declarations)
- 31 `10-31/connes_consani` (146 declarations)
- 32 `10-31/doubling` (41 declarations)
- 33 `core:RH_LocalWeil` (18 declarations)
- 34 `core:RH_CMStrip` (107 declarations)
- 35 `11-02/band_hM` (64 declarations)
- 36 `11-01/ruelle` (117 declarations)
- 37 `11-02/es_tower` (61 declarations)
- 38 `core:RH_KreinLanger` (29 declarations)
- 39 `11-03/attack_thermal` (15 declarations)
- 40 `11-01/paths` (34 declarations)

## The 20 most hidden area pairs

High similarity (sum of the five best pair scores), at least 2 similar pairs, and NO import link (transitive, either way), NO reference link, NO copy link (>= 4 shared definition names), NOT co-mentioned in a line of `stitches/STITCHES.md`. Pairs of two bulk areas excluded.

1. **10-31/ricci <-> 11-02/e8_hodge**  top5 3.56, 64 pairs. Best: `QuaternionAlgebra.nrd` (Definitions/Def_QuaternionAlgebra_ReducedNorm.lean:39) ~ `RH.DLadder.Four.phi0_apply` (Vendor/Nov02/DLadderFour.lean:926); shared: imI, imJ, imK
2. **10-31/doubling <-> 11-02/e8_hodge**  top5 3.43, 50 pairs. Best: `RH.CascadeBridge.D16Rung.thetaPairMF` (Definitions/Def_RH_CascadeBridge.lean:781) ~ `Doubling.F16` (intake/raw/plans_2026-10-31/doubling/Doubling.lean:68); shared: mcast, 𝒮ℒ, ModularForm
3. **11-01/hasse <-> P2M:WeilStepanov**  top5 3.34, 17 pairs. Best: `RH.Thesis.RHCurves.riemann_hypothesis_hec` (Theorems/Thm_RH_Thesis_RHCurves_riemann_hypothesis_hec.lean:31) ~ `WeilStepanov.weil_stepanov` (Vendor/P2M/Theorems/Thm_WeilStepanov_weil_stepanov.lean:8); shared: AlgebraicClosure, natDegree, eval
4. **10-31/golden_kernel <-> 11-02/arch_enclosure**  top5 3.33, 14 pairs. Best: `RH.Thesis.GoldenKernel.primeCos` (Definitions/Def_RH_Thesis_GoldenKernel.lean:30) ~ `RH.ArchEnclosure.Band.dirichletKernel` (intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean:645); shared: vonMangoldt, ⌊, cos
5. **11-01/connect_groups <-> FLT:QuaternionAlgebra**  top5 3.18, 18 pairs. Best: `QuaternionAlgebra.baseChangeInv` (Vendor/FLT/Definitions/Def_QuaternionAlgebra_BaseChange.lean:57) ~ `RH.Connect.OrderLadder.qnrd` (intake/raw/plans_2026-11-01/connect_groups/OrderLadder.lean:293); shared: imI, imJ, imK
6. **10-31/doubling <-> sphere_packing***  top5 3.17, 35 pairs. Best: `Doubling.eq_of_finrank_one` (intake/raw/plans_2026-10-31/doubling/Doubling.lean:44) ~ `RH.Thesis.PackingE8.weight4_eq_smul_E4` (intake/raw/plans_2026-11-01/packing/E8Theta.lean:59); shared: 𝒮ℒ, qExpansion, ModularForm
7. **11-03/attack_thermal <-> 11-03/triangle_geometric**  top5 3.14, 26 pairs. Best: `AttackThermal.ellipticKernel` (intake/raw/plans_2026-11-03/attack_thermal/ArchSplit.lean:204) ~ `RH.Plans.TriangleGeometric.ellipticKernel_eq` (intake/raw/plans_2026-11-03/triangle_geometric/TriangleGeometric.lean:686); shared: ellipticKernel, Ioo, sin, cosh
8. **11-02/triangle_trace <-> 11-03/attack_thermal**  top5 3.06, 21 pairs. Best: `ellipticKernel_eq` (intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean:663) ~ `AttackThermal.ellipticKernel` (intake/raw/plans_2026-11-03/attack_thermal/ArchSplit.lean:204); shared: ellipticKernel, Ioo, sin, cosh
9. **11-01/connect_leeyang <-> core:RH_PencilGaps**  top5 2.88, 139 pairs. Best: `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (Theorems/Thm_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors.lean:70) ~ `RH.ConnectLeeYang.riemannHypothesis_of_photonFreeEvenSector` (Vendor/Nov01/WeilBridge.lean:338); shared: ArchIntegrable, weil, IsTest, conv, RiemannHypothesis
10. **10-31/euler <-> core:RH_Shot**  top5 2.77, 6 pairs. Best: `RH.Euler.not_eulerProduct_converges` (Theorems/Thm_RH_Euler_not_eulerProduct_converges.lean:34) ~ `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` (Theorems/Thm_RH_Shot_zeta_ne_zero_of_goldenEulerProduct.lean:17); shared: primesBelow, TendstoLocallyUniformlyOn
11. **10-31/deeprh <-> 10-31/euler**  top5 2.76, 8 pairs. Best: `RH.DeepRH.zeta_pole_corrected_door` (Theorems/Thm_RH_DeepRH_zeta_pole_corrected_door.lean:46) ~ `RH.Euler.not_eulerProduct_converges` (Theorems/Thm_RH_Euler_not_eulerProduct_converges.lean:34); shared: primesBelow, TendstoLocallyUniformlyOn
12. **11-02/e8_hodge <-> FLT:QuaternionAlgebra**  top5 2.69, 18 pairs. Best: `QuaternionAlgebra.baseChangeInv` (Vendor/FLT/Definitions/Def_QuaternionAlgebra_BaseChange.lean:57) ~ `RH.DLadder.Four.phi0_apply` (Vendor/Nov02/DLadderFour.lean:926); shared: imI, imJ, imK
13. **10-31/golden_kernel <-> 11-02/band_hM**  top5 2.66, 28 pairs. Best: `RH.BandHM.dirichletKernel` (Definitions/Def_RH_BandHM.lean:105) ~ `RH.Thesis.GoldenKernel.primeCos` (Definitions/Def_RH_Thesis_GoldenKernel.lean:30); shared: vonMangoldt, ⌊, cos
14. **11-02/triangle_trace <-> sphere_packing***  top5 2.66, 17 pairs. Best: `CohnElkies.saddleSourceCosineQuadraticRemainder` (Vendor/P2M/Definitions/Def_SpherePacking.lean:12676) ~ `cosh_sub_cos_eq` (intake/raw/plans_2026-11-02/triangle_trace/EllipticLimit.lean:1077); shared: sinh, cosh, cos
15. **11-01/e8fold <-> 11-02/e8_hodge**  top5 2.58, 20 pairs. Best: `RH.NaturalHodge.L167.φ` (Definitions/Def_RH_NaturalHodge.lean:561) ~ `RH.Connect.E8Fold.vR_mulVec` (intake/raw/plans_2026-11-01/e8fold/E8Fold.lean:722); shared: mapMatrix, castRingHom
16. **core:RH_KreinLanger <-> core:RH_LocalWeil**  top5 2.57, 11 pairs. Best: `RH.KreinLanger.kernel_card_negEigen_le_one` (Theorems/Thm_RH_KreinLanger_kernel_card_negEigen_le_one.lean:75) ~ `RH.LocalWeil.orbitGram_card_negEigen_le_one` (Theorems/Thm_RH_LocalWeil_orbitGram_card_negEigen_le_one.lean:73); shared: eigenvalues, IsHermitian, Coprime
17. **10-31/golden_kernel <-> 11-02/digamma_fix**  top5 2.49, 4 pairs. Best: `RH.Thesis.GoldenKernel.combAt` (Definitions/Def_RH_Thesis_GoldenKernel.lean:26) ~ `RH.Thesis.LevyEnergy.combEnergy` (Definitions/Def_RH_Thesis_LevyEnergy.lean:86); shared: autocorr, ⌊
18. **11-02/lp_margin <-> 11-03/triangle_family**  top5 2.36, 17 pairs. Best: `RH.LPMargin.logDeriv_phi_hasSum` (Theorems/Thm_RH_LPMargin_logDeriv_phi_hasSum.lean:38) ~ `RH.Plans.TriangleFamily.Scattering.re_logDeriv_phi_half_split` (intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean:2053); shared: phi, digamma, logDeriv
19. **11-02/lp_margin <-> 11-03/triangle_geometric**  top5 2.36, 17 pairs. Best: `RH.LPMargin.logDeriv_phi_hasSum` (Theorems/Thm_RH_LPMargin_logDeriv_phi_hasSum.lean:38) ~ `RH.Plans.TriangleGeometric.Scattering.re_logDeriv_phi_half_split` (intake/raw/plans_2026-11-03/triangle_geometric/Scattering.lean:224); shared: phi, digamma, logDeriv
20. **10-31/deeprh <-> core:RH_Shot**  top5 2.33, 12 pairs. Best: `RH.DeepRH.zeta_pole_corrected_door` (Theorems/Thm_RH_DeepRH_zeta_pole_corrected_door.lean:46) ~ `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` (Theorems/Thm_RH_Shot_zeta_ne_zero_of_goldenEulerProduct.lean:17); shared: primesBelow, TendstoLocallyUniformlyOn
