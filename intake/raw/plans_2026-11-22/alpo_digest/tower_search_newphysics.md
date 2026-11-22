# Towers in new-physics against the digest's tower (search of 2026-11-22)

The question: does any Lean file in `/Users/tomblackburn/Developer/new-physics` (read-only) build a tower in the outside
proof's sense, i.e. Hermitian spaces or lattices of growing rank over a growing CM field, stages joined by theta kernels
composed along the chain, divisibility gained along it, archimedean sizes compared with it? In particular, is there one
built from E8, lattices, modular curves or theta series? Answered from the Lean definitions. Docstrings were used only to
find files.

## Scope, exclusions, search

- **Scope.** There are 230,572 `*.lean` files outside `.lake/`. 16,272 are in scope: `ym_gap`, `brandt_bridge`,
  `thesis_final`, `research`, `archive`, the owner's commits and untracked files in `openai-math`, and the 15 own files of
  `openai-math-theta48000/lean/OAI/Bridge`. 3,242 of the 16,272 are copies: `research/bridge_2026-10/scratchpads`,
  `openai-math/research/scratchpads` and `lean_flt_base/rhclose_port`. They were grepped but not read separately; their
  tower-named declarations are the originals' declarations. `fresh_derivation`, `fresh_start`, `research_tools` and
  `scratch_electron197` contain no Lean.
- **Excluded.**
  - All `.lake/` trees: 46,947 files, Mathlib and dependencies.
  - The OpenAI release library: `openai-math/lean/OAI/**` minus `Bridge/`, `Thesis/` and the owner's 5 NumberTheory
    files (122,876 files), and the same release in the `openai-math-theta48000` checkout (89,383 files). These were
    grepped once for digest terms (Siegel–Weil, seesaw, theta lift or correspondence, Hermitian lattice, Bessel period,
    Arakelov, Kudla, Rallis, Howe) with 0 hits.
  - Third-party copies under `thesis_final/16_riemann_hypothesis`: `SpherePacking` with its `Vendored` copies (1,776
    files: E8, Leech, dimensions 8 and 24 only), `PrimeNumberTheoremAnd` (86), `Architect` (18),
    `lean_clean/ClassicalRH/Vendored` other than SpherePacking (29), `Physlib` (1), and `external/` (131). `external/`
    holds the Anthropic FLT selection, which has a two-level degeneracy identity (`meetOrder (meetOrder R m) n'`,
    pushforward ∘ pullback = Hecke matrix): one step, not a chain.
  - `FLTPort/` is kept in scope (row 17) and flagged as a port of FLT definitions.
- **Search terms, by idea** (ripgrep, `--no-ignore`; counts are in-scope files):
  - A. tower, ladder, rung, stage, Doubling, page, chain, seq, iterate, telescope, level tower, level raising: 5,142
  - B. E8 or E₈, Leech, lattice, Gram, D16, Niemeier, icosian, octavian, Barnes, unimodular: 9,803. Most of these are
    the lattice-gauge "lattice" of `ym_gap/YM`.
  - C. ModularCurve, X₀ or X0, supersingular, Brandt, Eichler, Shimura, Hecke, degeneracy, Atkin, Γ₀: 4,970
  - D. theta or Theta, Siegel, Weil representation, seesaw, Howe, jacobiTheta: 556
  - E. Hermitian, unitary, CM field, Bessel, Arakelov, slope: 664
  - Declarations whose name contains tower, ladder, rung, stage, doubling, page, seesaw or theta-lift: 463 files, of
    which 198 also contain B, C or D terms. All 198 were triaged and the candidates below were read.
  - Digest-specific terms (Hermitian lattice or space, unitaryGroup, U(1,1), Siegel–Weil, Weil representation, seesaw,
    theta kernel, lift or correspondence, Bessel period, Arakelov, CM field): 58 files. None is a Hermitian lattice or a
    theta-lift object. The hits are:
    - SU(N) gauge groups in `ym_gap`;
    - Riemann's Jacobi-theta kernel `RHClose.PolyaCasimir.thetaKernel`, the function `2e^{u/2}ψ(e^{2u})`;
    - the Poisson Gaussian `thetaKernel4`;
    - Siegel–Weil, which appears only in docstrings and `axiom`s (`Framework/NumberTheory/GrossKeating.lean`) and in a
      docstring of `RHClose/EisensteinFricke.lean`.
- **Abbreviations.** `TF` = `thesis_final/16_riemann_hypothesis/lean_rh_final`, `FB` =
  `thesis_final/16_riemann_hypothesis/lean_flt_base/FLTBase`, `FW` = `thesis_final/lean/Framework`, `YC` =
  `thesis_final/15_self_energy_synthesis`, `OB` = `openai-math/lean/OAI/Bridge`, `BB` = `brandt_bridge/BrandtBridge`,
  `YG` = `ym_gap/YMGap`.
- **Dates.**
  - new-physics files: `git log --diff-filter=A` in new-physics.
  - `openai-math` and theta48000 files: the same command with `--all` in `openai-math`. The theta48000 worktree's gitdir
    is broken, so its dates come from branch `theta-48000`.
  - `≤10-11`: the file came in with the bulk merge `59e2c557d` of 2026-10-11 (108,671 files), so its real origin is
    earlier.
- **Verdicts.**
  - *Tower in the digest's sense* needs (a) unbounded stages, (b) rank growth, (c) Lean maps between consecutive
    stages, (d) integrality or p-adic divisibility along them, and (e) a theorem composing stages or bounding along the
    chain.
  - *Level tower*: stages are modules at unbounded levels.
  - *Fixed ladder*: a finite list of rungs.
  - *Family without maps*: an indexed family with no stage-to-stage maps in Lean.
  - *Other*: anything else; the reason is given.

## Candidates

Columns (a)–(g) are as in the question. "none" means no such Lean object exists in the file.

| # | Candidate (Lean) | file:line | date | (a) stages | (b) what grows | (c) maps between stages | (d) integral / p-adic | (e) composes or bounds along chain | (f) base | (g) archimedean | verdict |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | `IcosianTower.layer`, `towerRung`, `restrict`, `towerRungAt`, `IwasawaZero`; `IcosianLadder.layer_step`; `IcosianEveryLevel.tower_every_level`; scratch copy `scratch_icosian_tower/TowerTest.lean` | `YG/IcosianTower.lean:83, 299, 420, 440, 478`; `YG/IcosianLadder.lean:188`; `YG/IcosianEveryLevel.lean:112` | 2026-11-21 | unbounded `n : ℕ` | field degree: `layer n` = maximal real subfield of `ℚ(ζ_{5^{n+1}})`. Only the proxy `card_galLayer = 2·5ⁿ` is proved; the field degree is not. The quaternion algebra keeps rank 4; no lattice. | `restrict n : galLayer (n+1) →* galLayer n` (Galois groups mod ±1, with `restrict_frob`). Eigenvalue recursion `towerRung_succ`: `towerRung λ (n+1) = dk (towerRung λ n) (2^{2·5ⁿ}) 5`. | 5-adic valuations `v5_sixteen` and `v5_four` (`v₅(16^{5ⁿ}−1) = n+1`), used for the order of 2 (`two_order`, `two_inert`). `IwasawaZero` (`5 ∤ h(layer n)`) is an open `Prop`; its `sorry` is in `IcosianEveryLevel`. No divisibility of coefficients is carried along. | `dk_comp`, `towerRung_succ` and `towerRungAt_succ` relate stage n+1 to stage n. `resDeg_dvd_succ`. `tower_of_family` and `tower_of_weil` give a bound at every layer. | `ℚ(√5)`, cyclotomic `ℤ₅`-layers, totally real (not CM) | `towerRung_sq_le`, `towerRungAt_sq_le`: `(eigenvalue)² ≤ 4·N(𝔭)` at every layer (Ramanujan at the inert prime 2 and at every prime ℓ ≠ 5) | **other** (field tower, Iwasawa layers) |
| 2 | supersingular Brandt level tower: `SSCarrier.towerSeq`, `tower`, `metric`, `ss_fixedPair_limit`; `FLTBase.SSCarrier.tower`; `HeckeTower`, `InvolutedHeckeTower` | `TF/RHClose/SupersingularTowerInput.lean:35, 56, 77`; `FB/SSCarrier.lean:273`; `FB/Tower.lean:19, 47` | ≤10-11 | unbounded `k`, with `lvl k` the least prime ≥ k+5 (`lvl_tendsto`) | level `q_k`, and rank `ssH q_k` ≈ q_k/12 (`towerSeq_normalized_rank_le_eight`) | none between levels | integer Hecke matrices with nonnegative entries (counts) at each level, built from FLT's `vertexHecke` in `FB`. In `TF` the tower is `sorry`. No divisibility across levels. | only a limit along `k`: `ss_fixedPair_limit` (Tendsto of `vClassError (towerSeq k)` → 0) is `sorry` | `ℚ` (supersingular points over `𝔽̄_q`) | `(12/(q−1))·ssH(q) ≤ 8`; Eichler metric at each level | **level tower** |
| 3 | `TwoIsogenyLevel p`, `WeilEveryLevel`, `HalfStepFamily` | `YG/IcosianBaseChange.lean:192, 201`; `YG/LatticeClasses.lean:299` | 2026-11-21 (`LatticeClasses` 2026-11-16) | every odd prime `p` (∀ p) | level `p` | none | the half-step counts are `ℕ` (from `Φ₂` fibres) | none across levels | field `K` of characteristic `p` | Ramanujan `λ² ≤ 4q` is the open input `WeilEveryLevel` | **level tower** (rh-lean's half-step families at every level) |
| 4 | `BrandtTower p`, with an OAI copy | `BB/BrandtTower.lean:55`; `OB/BrandtTower.lean:55` | 2026-10-24 | one level `p` | none (the ℕ index is the Hecke index `n`) | none | `T n` complex with integral intent; Eichler relation | `cusp_bound_all`: `d(n)√n` bound for all `n` at one level | `ℚ` | Ramanujan on the cusp space is a field (input) | **other** (one-level Hecke module) |
| 5 | CM tower: `CMTower.Tower η`, `CMWindow.Level`, `LevelOf`, `CMLevels.towerOfLevels` | `OB/CMTower.lean:57`; `OB/CMWindow.lean:42, 155`; `OB/CMLevels.lean:31` | 2026-10-20 | unbounded `k` | nothing in Lean: stage `k` is a coefficient sequence `S k`. The level `p_k` appears only in the docstring. | none | none (complex coefficients) | limits `coeff_tendsto`, `LSeries_tendsto`, `towerSignal_tendsto` | OpenAI's Hecke character `η` (cubic ring-class characters) | `‖S k n‖ ≤ C n^κ` uniformly; Deligne bound in `Level` | **family without maps** |
| 6 | photon and signal "towers": `PhotonLevel`, `PhotonSignalTower`, `SignalTower`, `PhotonTower`, `RenormalizedTower`, `LevelTower.levelTower`, `TowerZeros`, `SymmetricLevelTower` (BB and OB), `KappaRH.PreTower` | `OB/PhotonLevel.lean:357`; `OB/PhotonSignal.lean:119`; `OB/HalfConnect.lean:41`; `OB/PhotonSector.lean:97`; `OB/PhotonRenorm.lean:174`; `OB/LevelTower.lean:108`; `OB/TowerProbe.lean:82`; `BB/SymmetricLevels.lean:46`; `OB/KappaRH.lean:62` | 2026-10-20 to 10-25 | unbounded `k` | nothing structural: functions `Ξ k`, `G k`, or a theta of a coefficient sequence (`PhotonLevel.fricke`: weight-2 Fricke of `theta S q`) | none | none | limits only (`converges`, `line_tendsto`). RH doors are conditional; `symmetricLevelTower_exists` and `photon_towerZeros_exists` are `sorry`. | `ℚ(√−3)`-type `η₀` (CM(−108)) | uniform line bounds on `Re s = 3` | **family without maps** |
| 7 | operator "towers": `HilbertPolya.Tower` / `BB.Tower`, `jacobiTower`, `hamTower`, `brandtTower` | `BB/TowerEvolution.lean:44`; `OB/HilbertPolya.lean:46`; `OB/JacobiTower.lean:59`; `OB/KreinLanger.lean:209`; `OB/PencilGaps.lean:356` | 2026-10-20 to 10-25 | unbounded index | none (one self-adjoint operator per index on one fixed space; `jacobi N` is a truncated sum on `ℓ²`) | none | none | `coefficient_bound`; `jacobi_throat` is `sorry` | none (analysis) | unitary evolution bounded by norms | **family without maps** |
| 8 | D-ladder: `thetaE8`, `ThetaE8c`, `thetaE8MF_eq_E4` (rank 8); `Hur`, `jacobi_four_squares` (rank 4); Gaussian `S k`, `r_eq` (rank 2) | `ym_gap/DLadder.lean:271, 993, 1252`; `ym_gap/DLadderFour.lean:104`; `ym_gap/DLadderLow.lean:53` | 2026-11-18 (docstrings 2026-11-02; namespace `RH.Plans.DLadder`, rh-lean's) | the fixed rungs D = 8, 4, 2 | none along the list | none between rungs | integer counts `r(n)` at each rung | none across rungs | `ℚ` (level one; ℤ⁴, ℤ²) | theta inversion at each rung | **fixed ladder** |
| 9 | σ-lines `tower_line_brandt`, `tower_line_e8`, `tower_line_leech` | `TF/ClassicalRH/Confluence/SigmaTower.lean:81, 89, 97` | ≤10-11 | k = 1, 3, 11 | none | none | none | one lemma `sigma_localization_general` instantiated three times | `ℚ` | none | **fixed ladder** |
| 10 | single-rank theta series: `thetaSeries1`, `thetaSeries4`, `theta_transform_S` (rank 24), `LeechThetaE4Cubed`; `YMClay.thetaSeries4`; OAI Thesis `CKMRV`, `CKMRV32`, `BW32Rootless` | `TF/ClassicalRH/Confluence/RankOneThetaViaLattice.lean:54`; `…/QuaternaryTheta.lean:50`; `…/ThetaEngine.lean:34`; `TF/ClassicalRH/LeechThetaE4Cubed.lean`; `YC/paper/lean_ym_sp/YMClay/Rank4Theta.lean:47`; `openai-math/lean/OAI/Thesis/RHProof/CKMRV.lean:171` | ≤10-11; OAI Thesis 2026-10-24 | separate ranks 1, 4, 8, 24, 32 | none (BW32 = "E8 ⊗ Leech" only as `8 + 24 = 32` by `decide`) | none | none | none | `ℚ`, level one | S-transform (Poisson) at each rank | **fixed ladder** |
| 11 | numerical cascade ladders: `cascadeRungs`, `laminatedLadder`, `cascade_rungs`, `freudenthal_ladder`, `tower_8D`, …, `levelSignatures`, `FourLevelTower`, `TowerMcKay` | `FW/Cascade/DimensionalTower.lean:126`; `FW/Cascade/LaminatedLadder.lean:79`; `FW/Cascade/LeechThetaDescent.lean:66`; `FW/Cascade/ExceptionalLadder.lean:71`; `FW/Cascade/TowerIsometryMcKay.lean:32`; `FW/Cascade/BianchiDimensionalLadder.lean:30`; `FW/Brandt/LevelSignatureTower.lean:59`; `FW/Brandt/Ch5/FourLevelTower.lean:31`; `FW/Substrate/Ch4/TowerMcKay.lean:27` | ≤10-11 | finite lists, e.g. `[24,16,8,4,3,2,1]` | dimensions as numbers only (the lists are ℕ, not lattices) | none | none (identities by `decide`, `native_decide`, `by sage`) | none | none | none | **fixed ladder** |
| 12 | `CascadeAsProjectiveLimit.RungIdx`, `rung_d`, `RungStateSpace`; `framework_d8_substrate_IS_E8`, `framework_d24_substrate_IS_Leech` | `YC/lean/YMClosure/CascadeAsProjectiveLimit.lean:65, 87, 122, 167`; `…/Viazovska_E8_Cascade_d8.lean:115`; `…/CKMRV_Leech_Cascade_d24.lean:123` | ≤10-11 | `Fin 4` | the labels `rung_d` = 8, 16, 24, 32; every rung's state space is the same `Fin 15 → ℝ` | none (a product of Dirac measures is the "projective family") | none | none | none | none | **fixed ladder** |
| 13 | E8 as icosians: `E8Block.up`, `N_up`, `par_up`; `E8Touch.ratio_up`, `touchE_iterate` | `YG/E8Block.lean:193, 226, 353`; `YG/E8Touch.lean:195` | 2026-11-16, 2026-11-21 | iterates `up^[k]`, unbounded | nothing: `up` = multiplication by φ, a bijection of the same lattice `ℤ[φ]⁴` (`down_up`) | `up : Ico → Ico` | integral norm `N` invariant (`N_up`) | `touchE_iterate`: the touch angle grows by `2k log φ` | `ℚ(√5)` | `par` and `perp` scale by φ², φ⁻² | **other** (unit orbit on one lattice) |
| 14 | `ThetaBrandt23.latOf`, `theta_brandt23` | `YG/ThetaBrandt23.lean:151, 175` | 2026-11-19 | one level, 23 | none | none (the six LMFDB quaternary Gram matrices) | integer theta coefficients equal the Brandt entries times units | `B2_mul_B3` at one level | `ℚ`, level 23 | none | **other** (one level, equal-rank theta = Brandt; rh-lean's Eichler case) |
| 15 | `ThetaShellWitness` `R2`, `R3`, `B2`, `B3` | `YC/paper/lean_ym_sp/YMClay/ThetaShellWitness.lean:129, 197` | ≤10-11 | one level, 167 | none | none | divisibility `2 w_j ∣ R2 i j` at that level | none | `ℚ` | none | **other** (one level) |
| 16 | `ThetaDegeneracyToothData`, `oddDegeneracyLift` | `TF/RHClose/ThetaDegeneracyTooth.lean:242, 264` | ≤10-11 | two modules: vertex (level p) and edge | edge dimension (a field) | `down i`, `up i` as hypothesis fields, with `down i * up i = deg·1` and cross terms = `T n` | real matrices | one step only | `ℚ` | `eighth_primeWeight_widthNorm_le_oddEnergy` | **other** (one degeneracy step, as data) |
| 17 | Čerednik–Drinfeld `DegeneracyData`, `degeneracyMatrix`, `classSetDegeneracyData` (port of FLT definitions) | `TF/FLTPort/Def_CerednikDrinfeld_Ribbon.lean:17, 22`; `TF/FLTPort/Def_CerednikDrinfeld_ClassSetGraph.lean:49` | ≤10-11 | two class sets: order `R` and `meetOrder R n` | none iterated | `a` = forget and `b` = translate by `n`, with ℤ push-forward matrices | integral (ℤ incidence matrices, weights ℕ+) | one step only; nothing iterates `meetOrder` in scope | quaternion algebra over `ℚ` (adelic) | none | **other** (one integral degeneracy step) |
| 18 | `TriangleHodge.starBilN n` (the `T_{2,3,n}` star), `starN_hodgeHyp`, `starN_neg_iff` | `YG/TriangleHodge.lean:319, 375, 389`; `YG/TriangleLattice.lean:107` | 2026-11-18 | unbounded `n` | the support rank grows with n (third arm of length n−1; `(2,3,5)` = E8, `(2,3,7)` = E10). The signature has one negative direction iff n > 6. | none (one fixed ambient `Arms`; no inclusion maps) | none (real forms) | per-n theorems only | `ℝ` | Hodge index (signature) per n | **family without maps** |
| 19 | icosian spin operators `symMat n`, `opSum`, `design`, `units_twelve`, `hecke_two` | `ym_gap/scratch_icosian_operators/IcosianOperators.lean:135, 156, 304, 326, 3223` | 2026-11-18 | spin n = 1…12 (finite) | representation rank n+1 | none | `ℤ[φ][i]` entries, kernel computation | none | `ℚ(√5)` | none | **fixed ladder** |
| 20 | `EisensteinFricke.eisN N` | `TF/RHClose/EisensteinFricke.lean:69` | 2026-10-31 | every `N ≥ 1` | level `N` | none | none | per-N `eisN_fricke` | `ℚ` | none | **family without maps** |
| 21 | `HankelTower.hankel N`, `hankel_submatrix`, `hankel_posSemidef`, `rh_of_hankel_converges` | `TF/RHClose/HankelTower.lean:234, 243, 254, 305` | ≤10-11 | unbounded `N` | matrix rank N | the leading principal submatrix (`hankel N = (hankel (N+1)).submatrix castSucc castSucc`) | none (real moments of Pólya's Φ) | PSD at every N (given Φ ≥ 0); the RH door is conditional on convergence | `ℝ` | positivity only | **other** (rank-growing nested real matrices; not arithmetic) |
| 22 | scalar rung recursions: `lucas` (λ ↦ λ² − 2), `braid`, `dk`, `ladderOf`, `GoldenLadder` | `FW/Riemann/ChebyshevDoublingTower.lean:56`; `YG/BraidLadder.lean:54`; `YG/IcosianTower.lean:193`; `YG/QuaternionLadder.lean:180`; `TF/RHClose/GoldenLadder.lean` | ≤10-11 to 2026-11-21 | unbounded | a number | the recursion itself | integer sequences | `dk_comp`, `braid_mul` | none | `dk_sq_le`, `braid_sq_gt` | **other** (scalar sequences) |
| 23 | one-level structures named "tower": `BrandtLevel`, `TowerLimitIdentity`, `BrandtSystem n` | `TF/RiemannHypothesis/BrandtTowerWitness.lean:182`; `TF/RiemannHypothesis/TowerLimit.lean:31`; `TF/ClassicalRH/Confluence/TowerSystem.lean:34` | ≤10-11 | one level (or a sequence `Q : ℕ → ℝ` of numbers) | none | none | ℤ matrices at one level | none | `ℚ` | nonnegativity limit (Prop) | **other** (one level) |
| 24 | Wilson / RG doubling on the gauge lattice: `doubling_step`, `time_iter`, `space_iter`, `chessboard` | `YG/WilsonDoubling.lean:368, 608, 624, 634` | 2026-11-18 | unbounded doublings | the rectangle size R × 2ᵏT | the reflection step | none | the iterated Schwarz bound | none (spacetime `ℤ⁴` torus) | Schwarz and chessboard bounds | **other** (spacetime lattice, not arithmetic; `ym_gap/YM/**` has 0 files with E8, Brandt, Hecke, theta series or icosian) |
| 25 | `openai-math-theta48000` own files (15: `DeBruijnLadder`, `EulerClauseTheta`, `ForceHalf`, …) and OpenAI's exponent descent `HalfChain`, `DescentA`, `DescentB` | `openai-math-theta48000/lean/OAI/Bridge/*.lean`; `OB/HalfChain.lean` | 2026-10-20 (branch `theta-48000`); 2026-10-23 | θ boundaries 41999/48000 → 36002/48000 → 30001/48000 → ½ | an exponent | proof transfers between boundaries | none | none | Dirichlet and Hecke characters (OpenAI) | zero-density exponents | **other** ("theta" here is the exponent θ, not a theta series; no lattice or modular object) |

Counts: 25 candidates. 0 are a tower in the digest's sense. 2 are level towers, 6 fixed ladders, 5 families without maps
and 12 other.

## Conclusion

- **No digest tower in new-physics.** No in-scope Lean file builds a tower in the digest's sense, and none builds one from
  E8 or modular curves. Nowhere is there a Hermitian or quadratic space whose rank grows with an unbounded index while
  Lean maps (theta kernels or otherwise) join consecutive stages and carry divisibility. Nothing composes
  `K_{m−1} ⋯ K_0`, and there are no Bessel periods or Arakelov slopes.
- **E8, Leech and D_n are fixed rungs; Brandt and modular "towers" are level families.** Every E8, Leech or D_n object
  is a fixed rung (ranks 8, 4, 2; 1, 4, 24, 32) with no maps between rungs. Every Brandt or modular "tower" is a level
  family (prime levels `q_k`, every `p`, every `N`) with no maps between levels. The only maps between levels are
  single steps: `ThetaDegeneracyToothData` as hypothesis data, and `FLTPort`'s integral Čerednik–Drinfeld degeneracy.
- **Closest: `YG/IcosianTower.lean` (2026-11-21).** It is the only unbounded chain with Lean maps between consecutive
  stages and a theorem at every stage:
  - the maps are `restrict` on the Galois groups and the eigenvalue step `towerRung_succ`;
  - the theorem is the Ramanujan bound at every layer, with 5-adic valuations used along the way.
  - What grows is the field (the cyclotomic `ℤ₅`-layers over `ℚ(√5)`, totally real), not the rank: the quaternion
    algebra stays rank 4, and there is no lattice, theta series or coefficient divisibility. Its docstring cites
    rh-lean's `plans_2026-11-20/alpo_remark` and `alpo_links` notes, so it postdates the outside proof's arrival in the
    record.
- **Second closest: the supersingular level tower** (`TF/RHClose/SupersingularTowerInput.lean`, `FB/SSCarrier.lean`,
  ≤2026-10-11). Its Brandt-module rank `ssH(q_k) ≈ q_k/12` grows and its Hecke matrices are integral, but there are no
  maps between levels, and its one limit along `k` is `sorry`.
- **Beyond rh-lean's listed items:**
  - the Iwasawa field tower (row 1);
  - the rank-varying `T_{2,3,n}` forms with their Hodge signature (row 18);
  - the one-step integral degeneracy data (row 17);
  - the nested Hankel moment matrices (row 21).
  None of these is a theta or lattice tower.
