# Tower search across all of rh-lean's Lean (2026-11-22)

Question (Tom: "didn't have the tower from E8 modular curves"): does any Lean file here, on a route or not, build a tower in the
sense of the outside proof's digest? That means Hermitian / lattice stages whose rank grows with an unbounded index, joined by
theta kernels between lattice classes (weighted by 1/|stabilizer|) and composed along the chain, with p-adic divisibility
building up from stage to stage and compared against archimedean size. The answer comes from the Lean definitions. Docstrings
were used only to find the declarations.

## Scope and method

- Files: every `*.lean` outside the top-level `.lake/` and outside `intake/raw/plans_2026-11-21/alpo_topshape/`. That is 51,549
  files. Of these, 9,791 sit under nested `.lake/` folders (`intake/raw/brandt_bridge/.lake/packages/mathlib/...` and similar).
  They were excluded as "under `.lake/`", which leaves **41,758**. 9,564 of those are `intake/raw/yangmills_ym/`. That folder
  is lattice gauge theory: of the arithmetic terms it matches only `Hermitian` (387 files, SU(N) matrices), and its `tower` /
  `ladder` / `rung` / `stage` declarations (about 115) are Wick or derivation iterates. It has no lattice-class, modular or
  theta object, so it is out. The rest is **32,194** files.
- `IntakeLib/` and `work_*/` are gitignored build copies of intake files. Their dates below are those of the intake source.
- Search: `rg` for each term below, then for declarations (`def/structure/class/abbrev/inductive`) whose names contain
  Tower/Ladder/Rung/Chain/Stage/Page/Doubling/Cascade/Lift in the 20,210 files that mention a lattice, modular or theta term
  (1,142 such files outside YM). The same was done for lattice/theta/Brandt/Gram/Hermitian definitions that take an ℕ index.
  The Lean of every candidate below was then read.
- Files matching each term (over the 41,758; copies in `Vendor/`, `Solutions/`, `Theorems/`, `work_scan/` and the thesis trees
  inflate these counts):

| term | files | term | files | term | files |
|---|---|---|---|---|---|
| tower | 4049 | E8 / E₈ | 1138 | Hecke | 3353 |
| ladder | 1106 | Leech | 292 | degeneracy | 196 |
| DLadder | 350 | D_n / D16 / D24 | 386 | theta / θ | 5800 |
| Doubling | 547 | lattice | 10516 | Siegel–Weil | 7 |
| rung | 1218 | Gram | 1537 | Weil rep. / oscillator | 99 |
| chain | 2339 | ModularCurve / X₀ / X0 | 1671 | seesaw | 4 |
| stage | 7484 | supersingular | 345 | Hermitian | 810 |
| page | 339 | Brandt | 3440 | unitary | 325 |
| Iwasawa | 10 | Eichler | 1010 | Bessel | 114 |
| Arakelov | 9 | Shimura | 105 | Frobenius | 7207 |
| inert | 629 | CM field | 5 | | |

  Most `tower` hits are Mathlib's `IsScalarTower`. Most `lattice` hits are `ZLattice`, YM or `lattice_collab` (whose "lattice"
  is the zero lattice, its `thetaSeq` the Riemann–Siegel θ). `seesaw` appears only as a number in
  `Framework/Cascade/BianchiDimensionalLadder.lean`. `Bessel period` appears only in `alpo_skeleton/Lift.lean`. `Kneser`:
  0 files.
- Towers left out because they hold no lattice, modular or theta objects: `IsScalarTower` and other field towers from Mathlib's
  API; the spectral-sequence `Tower` and ℓ-adic towers in `axiommath_stacks` / `axiommath_weil`; the function-field
  `TranscendenceTower` and `towerHom` in `Vendor/P2M`; the Weil-form level chains `QiChain` (ℚ(i)) and `EisensteinChain`
  (ℚ(√−3)), which are chains in the support x, not in lattices.

Feature codes: (a) index, (b) what grows, (c) maps between stages defined in Lean, (d) integral or p-adic along the chain,
(e) a theorem that composes stages or bounds along the chain, (f) base field, (g) archimedean size estimate.
Verdict convention: "level tower" needs the level to grow and maps between levels; growth without any map is "family without
maps".

## Candidates

| # | name | file:line | date | a | b | c | d | e | f | g | verdict |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `RH.CascadeBridge.CascadeBridge` (levels `CascadeLevel`) | `intake/raw/plans_2026-11-02/e8_hodge/CascadeBridge.lean:830` (`CascadeLevel` :647) | 2026-11-02 | abstract directed `ι` | dim of the real form `V_i`; `dimension_unbounded` (:890) proves it must grow if the Weil form has infinite rank | `e : V_i →ₗ V_j` is a **field** (isometric, photon/Fricke/Hecke compatible); none is constructed | no (ℝ-linear) | `e_comp` field; `dimension_unbounded`, `level_rank_bound` | ℝ-forms; first stage is the level-167 Brandt form (ℚ, quaternion algebra at 167) | rank bound only (`window_rank_bound`) | other: abstract tower hypothesis; only `level167` exists |
| 2 | `RH.DimCascade.DimCascade` | `intake/raw/plans_2026-11-05/dimension_collapse/DimCascade.lean:46` | 2026-11-05 | `k : ℕ`, `dim k = 8(k+1)` | dimension 8, 16, 24, 32…; `cascade_continues` | `e` field, not constructed | no | `e_comp` field; `cascade_continues` | ℝ; rung 3 = level 167 | rank bound only | other: abstract tower hypothesis |
| 3 | `RH.WLevel.WCascade` with `e8Rung`, `d16Rung`, `e8_to_d16` | `intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean:231` (:108, :172, :195) | 2026-11-05 | `k : ℕ` (abstract); rungs 0, 1, 3 fixed | E8 rung `U ⊕ E8(−1)` dim 10 → D16⁺ real form `U ⊕ (E8⊕E8)(−1)` dim 18 → level 167 dim 15 at rung 3 | **one defined map**: `e8_to_d16`, `x ↦ (x, 0)`, a photon-preserving isometry over ℝ; `e8_d16_not_hecke` (:218) proves no such map intertwines `T₂` (σ₃(2)=9 ≠ σ₇(2)=129) | no | `e_comp` field only | ℚ-lattices E8, D16⁺ (level 1) as real forms; Brandt 167 | none | fixed ladder (the only rank-growing lattice cascade with a defined transition) |
| 4 | D-ladder theta family: `hasSum_Zpow n` (θ_{ℤⁿ} = θⁿ), `ThetaE8c` / `thetaE8MF` = E₄, Z⁴, Z², `thetaPairMF` (E8⊕E8) | `intake/raw/plans_2026-11-02/e8_hodge/DLadder.lean:1516` (:1175); `DLadderFour.lean`, `DLadderLow.lean`; `CascadeBridge.lean:1816` | 2026-11-02 | `n : ℕ` for ℤⁿ; E8, E8⊕E8 fixed | rank n | none (θⁿ is a product, not a map) | no | no | ℚ | functional equation `Zpow_inversion`, Mellin spectra | family without maps |
| 5 | `Doubling` (E₄² = E₈, E₄⁴ = E₁₆ + cΔE₄) | `intake/raw/plans_2026-10-31/doubling/Doubling.lean:60` | 2026-10-31 | E8, E8², E8⁴ | rank 8, 16, 32 | none | no | no | ℚ, level 1 | none | fixed ladder |
| 6 | Cayley–Dickson doubling `D ↦ 2D` on `rungM` | `intake/raw/plans_2026-11-08/doubling/Doubling.lean:47` (`cayleyDickson_chain` :92) | 2026-11-08 | real D (1, 2, 4, 8, 16) | D doubles | `w ↦ 2w` on the spectral variable (`rungRefl_double`); no lattice map | no | `three_doubles`, `cayleyDickson_chain` (8→4→2, by hand) | ℚ | none | other (maps on spectral parameters, not lattices) |
| 7 | `rungM D w = ζ(w)ζ(w−D/2+1)` and `rungOrbit`, `rungRefl` | `Definitions/Def_RH_Triangle_FoldOrbits.lean:67` (from `plans_2026-11-03/fold_orbits`) | 2026-11-06 | real D | D (lattice dimension in name only) | none | no | no | ℚ | none | family without maps |
| 8 | `RungLattices` (rung 4 = ℤ⁴, rung 8 = E8 = D4 glue, triality) | `intake/raw/plans_2026-11-20/kerr_of_rh/KerrMechanism.lean:335` | 2026-11-20 | rungs 4, 8 | rank 4 → 8 | the D4-glue identity Θ_E8 = Θ_D4² + 3Θ_{D4+v}² (an identity, not a map) | no | no | ℚ | none | fixed ladder |
| 9 | `TwoSheets` `sheet0/sheetA/sheetB C` for every doubly-even code of length n = 8m (Construction A, Leech sheet) | `intake/raw/plans_2026-11-18/hamming_hodge/TwoSheets.lean:50` (`sVec` :144) | 2026-11-18 | n = 8m | rank n | none between lengths (`sheet0 ⊂ sheetB` by x = 2y within one n) | parity mod 16 (`sheetB_even_iff`), within one n | no | ℚ | none | family without maps |
| 10 | `LeechLock.theta hk f` (E_k + c·f, Θ_Leech at k = 12) | `intake/raw/plans_2026-11-17/leech_lock/LeechLock.lean:133` | 2026-11-17 | weight k ≥ 3 | weight | none | no | no | ℚ, level 1 | Euler-product nonvanishing as a Prop | family without maps |
| 11 | `E8Theta` (Θ_E8 = E₄, r_E8 = 240σ₃) | `intake/raw/plans_2026-11-01/packing/E8Theta.lean` | 2026-11-01 | single | — | — | — | — | ℚ | — | fixed ladder (one stage) |
| 12 | `SigmaTower` (L(σ_k) = ζ(s)ζ(s−k); k = 1, 3, 11) | `intake/raw/thesis_rh/lean_rh_final/ClassicalRH/Confluence/SigmaTower.lean:49` | 2026-10-25 | k : ℕ | weight shift | none | no | no | ℚ | none | family without maps |
| 13 | Framework numeric ladders: `laminatedLadder`, `cascadeRungs`, `LeechThetaDescent`, `CascadeResonanceLadder`, `ExceptionalLadder`, `Viazovska_E8_Cascade_d8`, `CKMRV_Leech_Cascade_d24` | `intake/raw/thesis_lean_framework/Framework/Cascade/LaminatedLadder.lean:79`, `DimensionalTower.lean:126`, `LeechThetaDescent.lean:66`; `thesis_final_2026-11-17/.../YMClosure/` | 2026-10-25 / 2026-11-17 | fixed `List Nat` (24, 16, 8, 4, …) | numbers (kissing numbers, dims) | none (no lattice objects; `Prop := True` placeholders) | no | no | — | none | fixed ladder |
| 14 | `CascadeAsProjectiveLimit` (`RungIdx = Fin 4`, `RungStateSpace i = Fin 15 → ℝ`) | `intake/raw/thesis_final_2026-11-17/15_self_energy_synthesis/lean/YMClosure/CascadeAsProjectiveLimit.lean:122` | 2026-11-17 | Fin 4 | nothing (all Fin 15) | none (product of Dirac measures) | no | no | — | none | fixed ladder |
| 15 | Families of `CascadeLevel`: `EsTower.LevelData.toCascadeLevel` (any level), `FillM8.BrandtCert.cascadeLevel` (58 primes 11–293), `FLTCascadeLevels.fltLevel` (every odd p), consumed by `DoorWiden.rh_of_brandt_banach` | `intake/raw/plans_2026-11-02/es_tower/EsTower.lean:795`; `plans_2026-11-03/fill/FillM8.lean:1061`; `plans_2026-11-19/flt_ramanujan/FLTCascadeLevels.lean:169`; `plans_2026-11-03/door_widen/DoorWiden.lean:534` | 2026-11-03 / 2026-11-19 | prime level q | class number ≈ q/12 | none; the Banach door asks a contraction κ < 1 between consecutive k as a hypothesis, with no map | integer Brandt certificates (kernel-decided), per level | the door's contraction hypothesis | ℚ (quaternion algebra at q) | Ramanujan certificates (LDLᵀ) per level | family without maps |
| 16 | `RH.BrandtTower p` (Hecke index n at one level) | `Definitions/Def_RH_BrandtTower_Tower.lean:47` (from `intake/raw/brandt_bridge/BrandtBridge/BrandtTower.lean:55`) | 2026-10-25 | Hecke index n | nothing (H fixed) | `T n` endomorphisms of one space; `T_rec`, `T_mul` | real-entry, Eichler weights | `T_rec` recursion | ℚ, one level p | Ramanujan field `‖⟨w, T_ℓ w⟩‖ ≤ 2√ℓ ⟨w,w⟩` | other (Hecke-operator tower at one level) |
| 17 | `HeckeTower H N`, `InvolutedHeckeTower`, `PrimeHeckeFamily.toHeckeTower` | `Definitions/Def_RH_Thesis_HeckeTower.lean:41`; `intake/raw/thesis_rh/lean_flt_base/FLTBase/Tower.lean:47`; `.../HeckeTowerFromPrimes.lean:162` | 2026-10-25 / 2026-10-30 | Hecke index | nothing | Hecke recursion on one space | integer matrices, nonnegative | recursion | ℚ, one level | none | other (Hecke-operator tower at one level) |
| 18 | Level sequences of Brandt towers: `CertTower.tower` (58 levels), Brandt latch `riemannHypothesis_of_pencil_limit` (`B k : BrandtTower (p k)`), `FLTDeficitLatch.rh_of_flt_deficit_limit` | `intake/raw/plans_2026-11-12/brandt_tower/CertTower.lean:692`; `plans_2026-11-19/heat_step/BrandtLatch.lean:59`; `plans_2026-11-19/flt_ramanujan/FLTDeficitLatch.lean:106` | 2026-11-12 / 2026-11-19 | level index k | level p_k, dimension H | none (the window maps `Φ k` go to each level separately) | integer certificates | no (limit of forms in k) | ℚ | pencil ≥ 0 from Ramanujan per level | family without maps |
| 19 | Supersingular Brandt sequence `towerSeq k` (FLT `ssPlaces` of X₀(1) mod q) | `intake/raw/thesis_rh/lean_flt_base/FLTBase/SSCarrier.lean:209`; `thesis_rh/lean_rh_final/RHClose/SupersingularTowerInput.lean:56` (`tower q := sorry`) | 2026-10-25 | k ↦ k-th prime ≥ 5 | H(q) = number of supersingular points | none | integer `vertexHecke` per level | no | ℚ (X₀(1) over 𝔽̄_q) | none | family without maps |
| 20 | `CMTower.Tower η` (twisted CM vector at levels p_k ≡ 2 mod 3) | `intake/raw/openai_bridge/lean/OAI/Bridge/CMTower.lean:57` | 2026-10-25 | k : ℕ | level p_k | none (coefficient windows `S k n = c·a_η(n)` eventually) | no | `LSeries_tendsto`, `complexTime_tendsto` (limit in k) | ℚ(√−3), discriminant −3c² | `‖S k n‖ ≤ C n^κ` | family without maps |
| 21 | `WindowRealisationTower` with `FibreMap` | `intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean:540` (`FibreMap` :408); `Definitions/Def_RH_NaturalHodgeWiring.lean:412` | 2026-11-07 | real scale x | level (class set) at one prime p; H may grow | `ι x y` field; `FibreMap.ι = d^{−1/2} · funLeft pr` **defined** (pullback along the class-set projection, fibre-mass and Hecke-sum laws) | no (real scaling d^{−1/2}) | `ι_comp` field | ℚ, quaternion algebra at p | isometry for `brandtForm` | level tower |
| 22 | `TowerLimit.BrandtSystem p ι` and its `Module.DirectLimit` | `intake/raw/plans_2026-11-07/natural_hodge/TowerLimit.lean:121` (`Lim` :141); `Definitions/Def_U63_TowerLimit.lean:119` | 2026-11-07 | directed ι | level at one prime p | fibre maps `F i j`; `map_map` composition; direct limit | no | direct limit; `limit_hodgeHyp` (:249) | ℚ | Hodge form on the limit | level tower |
| 23 | FLT `SSLevelDatum.degeneracyData` (`fst`, `snd`: X₀(Ms) → X₀(M) on supersingular places), Čerednik–Drinfeld `DegeneracyData`, `pushforward`, `ribbonKernel` | `Vendor/FLT/Definitions/Def_ModularCurve_SSDegeneracyHecke.lean:164`; `Vendor/FLT/Definitions/Def_CerednikDrinfeld_Ribbon.lean:16` | 2026-11-01 | two levels M, Ms | level ×s, one step | **defined** degeneracy maps; integer pushforward `(E → ℤ) →ₗ[ℤ] (V → ℤ)` | integral (ℤ-linear) | `HeckeLaws` (Hecke-compatibility of the step); no iteration | 𝔽̄_p (modular curves X₀) | none | level tower (one step, not iterated) |
| 24 | `ThetaDegeneracyToothData` (`D_i A_i = deg·I`, `D₀A₁ = T`), `oddDegeneracyLift` | `intake/raw/thesis_rh/lean_rh_final/RHClose/ThetaDegeneracyTooth.lean:242` (:264) | 2026-10-25 | edge/vertex levels | one step | degeneracy maps as data | no (real) | one-step factorization | ℚ | none | level tower (one step) |
| 25 | `TowerDoors.Tower q` (pages n) | `intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean:58` | 2026-11-21 | n : ℕ | page n's classes | none | no | no (door uses a limit in n) | any | Ramanujan per page | family without maps |
| 26 | `TowerDoors.IcosianIwasawa q` (levels 𝔭ⁿ⁺¹) | `intake/raw/plans_2026-11-21/tower_doors/TowerDoors.lean:109` (`totalMass_eq` :123) | 2026-11-21 | n : ℕ, unbounded | level 𝔭ⁿ⁺¹, total mass N𝔭ⁿ | `down n : ι (n+1) → ι n` degeneracy maps (**field**), `mass_down` | no | `totalMass_eq` by induction along the whole chain | ℚ(√5), icosian algebra (−1,−1) | none | level tower |
| 27 | `HconvIwasawa`: `avg`, `gram_avg_le`, `ngram_mono`, `IwasawaRealisation` | `intake/raw/plans_2026-11-21/hconv/HconvIwasawa.lean:42` (:54, :88, :137) | 2026-11-21 | n : ℕ | level 𝔭ⁿ⁺¹ | **defined** fibre average `avg n` built from `down` | no (real, mass-weighted) | `ngram_mono`, `ngram_converges`, `tendsto_weilForm` along the whole chain | ℚ(√5) | Gram inequality `Gram_n(avg u) ≤ Gram_{n+1}(u)/N𝔭` per step | level tower (closest on c, e, g) |
| 28 | `IcosianTower`: `layer n`, `towerRung`, `dk_comp` (and `TowerDilation`, `TowerCycle`, `TowerTouch` on it) | `intake/raw/plans_2026-11-21/icosian_tower/IcosianTower.lean:67` (:283, :210) | 2026-11-21 | n : ℕ | field degree 2·5ⁿ (stated, not proved in Lean) | no maps between layers (each is a subfield of a different `CyclotomicField`); eigenvalue recursion `towerRung_succ` | `v5_sixteen`: v₅(16^{5ⁿ} − 1) = n + 1, a valuation of a number, not of a lattice | `towerRung_succ`, `dk_comp` | ℚ(√5) up the cyclotomic ℤ₅-tower | `towerRung_sq_le` (Ramanujan at every layer) | other (field tower; quaternion rank fixed at 4) |
| 29 | `IwasawaNode`: `PageN eps x e` (x^{2+8ε} ≤ 2^e ≤ 2x^{2+8ε}), `VWin`, `IsChiField` | `intake/raw/plans_2026-11-21/iwasawa_node/IwasawaNode.lean:96` (:122) | 2026-11-21 | e (page) | number field E ⊂ ℚ(ζ_N), 2^{e+2} ∣ N | none | Ш lengths `len(E,l,e)` as a stated input | no | E growing with x (the digest's page size) | `VVle` bound, an input | other (field family, input only) |
| 30 | `ThetaLifts`: `liftTrace src ℓ r k`, `stringParam`, `thetaCoeff`, `quaternion_normSq_hermitian` | `intake/raw/plans_2026-11-21/theta_lifts/ThetaLifts.lean:107` (:104, :53, :174) | 2026-11-21 | r : ℕ (rank increment) | rank n → n + r (Satake string only) | none (the lift's Hecke trace is a formula in r; the equal-rank Eichler lift sits at one level) | no | `liftTrace_ge`, `one_lt_stringParam_zero` (per r) | the icosian Hermitian plane over ℚ(√5, i), rank 2 fixed | none | family without maps |
| 31 | Gross lattices `grossGram` at every p = 4m + 3 | `intake/raw/plans_2026-11-07/fold_rungs/GrossLattice.lean` (`IntakeLib/GrossLattice.lean:69`) | 2026-11-07 | m | level p | none | integer Gram, det 4p² | no | ℚ (quaternion algebra at p) | successive minima 4, p, p + 1 | family without maps |
| 32 | Poisson theta engine at fixed ranks (`thetaSeries4`, `thetaSeries1`, rank 24 in the vendored packing) | `intake/raw/thesis_rh/lean_rh_final/ClassicalRH/Confluence/QuaternaryTheta.lean:50`; `RankOneThetaViaLattice.lean:54` | 2026-10-25 | ranks 1, 4, 24 | — | none | no | no | ℚ | S-transform | fixed ladder |
| 33 | Four-level framework ladder {167, 197, 263, 349}: `FourLevelTower`, `LevelSignatureTower`, `CrossLevelAtkinLehner`, `TowerSystem.BrandtSystem n` | `intake/raw/thesis_lean_framework/Framework/Brandt/Ch5/FourLevelTower.lean`, `LevelSignatureTower.lean:59`; `thesis_rh/lean_rh_final/ClassicalRH/Confluence/TowerSystem.lean:34` | 2026-10-25 | four fixed levels | — | none | no | no | ℚ | none | fixed ladder |
| 34 | (2, 3, n) and (p, q, r) triangle-group kernels, limit n → ∞ = PSL₂(ℤ) | `intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean:690` (`ellipticKernel`, `triKernel` :781) | 2026-11-03 | n : ℕ | order of the elliptic point | none (no maps between groups) | no | `triangle_geometric_limit` (limit in n) | — (Fuchsian groups) | trace-formula kernels | family without maps |
| 35 | alpo skeleton `SlopeChain`, `InertAuxM`, `LiftAux` (+ `GzAux`, `RankAux`, `LevelZ.IntSystem`) | `intake/raw/plans_2026-11-20/alpo_skeleton/Slope.lean:42` (:111); `Lift.lean:100`; `plans_2026-11-20/gz_auxiliary/GzAuxiliary.lean:23`; `plans_2026-11-21/level_z/LevelZ.lean:40` | 2026-11-20 / 2026-11-21 (`rank_bound/` not in git) | one stage | — | none | **yes, at one stage**: `pow_sum_dvd_det` (rows divisible by p^{d_i}), `Collapse`, product formula `slopeIneq_rank_one` | no | ℤ | Hadamard `abs_det_le_rowNorm`, `log|Z|` height | other (the digest's divisibility-vs-size step at one stage, no tower) |
| 36 | FLT Tate module `TateModule p M`, `mulP n`, `levelMap`, `torsionField n` | `Vendor/FLT/Definitions/Def_EllipticCurve_TateModule.lean:15` (:322, :498, :689) | 2026-11-19 | n : ℕ | level pⁿ (torsion), field ℚ(E[pⁿ]) | `mulP : E[p^{n+1}] → E[pⁿ]` defined | p-adic (inverse system, ℤ_p action) | inverse-limit structure | ℚ | none | other (p-power torsion tower of one curve, rank 2 fixed) |
| 37 | `e8ToBrandt167`, `e8ShellOfTower` | `intake/raw/thesis_rh/lean_rh_final/RHClose/E8BrandtGolden167.lean:158` (:217) | 2026-10-25 | one map; shells n | — | one real 15×8 matrix E8 → B(167) on a golden plane | no | no | ℚ | none | other (single map) |
| 38 | Function / operator sequences named "tower": `PhotonTower`, `RenormalizedTower`, `SymmetricLevelTower` (+ `PreTower`, `toTower_of_kappa`), `SignalTower`, `PhotonSignalTower`, `levelTower`, `towerOfLevels`, `HilbertPolya.Tower` (+ `jacobiTower`, `PencilGaps.brandtTower`), `TowerZeros` | `Definitions/Def_RH_PhotonSector_PhotonTower.lean`, `Def_RH_PhotonRenorm_RenormalizedTower.lean`, `Def_RH_SymmetricLevels_SymmetricLevelTower.lean`, `Def_RH_HilbertPolya_Tower.lean`; `intake/raw/openai_bridge/lean/OAI/Bridge/{KappaRH,HalfConnect,LevelTower,CMLevels,JacobiTower,TowerProbe}.lean` | 2026-10-25 / 2026-10-29 | k : ℕ | nothing structural | none (sequences converging) | no | limits in k | ℂ | locally uniform convergence | other |
| 39 | Eigenvalue rungs `dk λ q x = αˣ + βˣ`: `ExponentLadder`, `ExponentEveryLevel`, `ChebyshevDoublingTower`, `thermo_47/Tower` Hecke chain `U`, `ChessboardRungs` doubling, `KerrDoubling`, `DLadderMap` (zero copies across rungs D) | `intake/raw/plans_2026-11-21/closed_polynomial/ExponentEveryLevel.lean:40`; `thesis_lean_framework/Framework/Riemann/ChebyshevDoublingTower.lean:56`; `plans_2026-10-31/thermo_47/Tower.lean`; `plans_2026-11-20/chessboard_rungs/ChessboardRungs.lean:93`; `plans_2026-11-21/kerr_doubling/KerrDoubling.lean`; `plans_2026-11-05/hammer/DLadderMap.lean` | 2026-10-25 to 2026-11-21 | exponent x | power of one eigenvalue | `dk_comp` (rung of a rung) | no | `dk_comp`, `pw_double` | ℝ | `dk_sq_le` | other |

## Counts

39 rows:
- **0** towers in the digest's sense.
- **6** level towers: rows 21, 22, 23, 24, 26, 27. Rows 23 and 24 are single steps, not iterated.
- **8** fixed ladders: rows 3, 5, 8, 11, 13, 14, 32, 33.
- **13** families without maps: rows 4, 7, 9, 10, 12, 15, 18, 19, 20, 25, 30, 31, 34.
- **12** other: rows 1, 2, 6, 16, 17, 28, 29, 35, 36, 37, 38, 39.

## Conclusion

No Lean file here builds a tower in the digest's sense. Nothing has Hermitian or lattice stages of growing rank joined by theta
kernels between lattice classes. No chain carries p-adic divisibility from stage to stage, and none built from E8 or modular
curves composes more than one rank step. The closest are two. First, `WCascade` / `DimCascade` / `CascadeBridge` (2026-11-02
to 11-05): the only ℕ-indexed cascade of lattice forms with growing rank (E8 dim 10 → D16⁺ dim 18 → … → level 167 at d = 32).
It defines one transition, the inclusion `x ↦ (x, 0)`. Composition is a field. Lean refutes a Hecke-compatible E8 → D16⁺ step
(`e8_d16_not_hecke`), and every other rung and map is a hypothesis. Second, the level towers: the icosian `IcosianIwasawa` with
`HconvIwasawa` (2026-11-21), and before it the Brandt `WindowRealisationTower` / `BrandtSystem` (2026-11-07). These have
degeneracy or fibre maps that are defined (or are fields with laws), composed along the whole chain (`totalMass_eq`,
`ngram_mono`, the direct limit), with a Gram inequality at each step. But the rank stays the quaternion algebra's 4; what grows
is the level. The maps are degeneracy maps, not theta kernels, and they carry no integrality.

The digest's other ingredients exist only one at a time, and mostly after 2026-11-20. Divisibility against archimedean size
appears at one stage over ℤ (`alpo_skeleton`, `GzAux`). Rank-increasing theta lifts appear only as Satake strings with no maps
(`ThetaLifts`). Integral degeneracy maps appear for a single modular-curve step X₀(Ms) → X₀(M) (FLT's `degeneracyData`). So
Tom's statement holds in Lean.
