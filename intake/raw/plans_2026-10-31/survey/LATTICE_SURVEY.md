# Lattice / sphere-packing survey: is there a positivity certificate for the Eisenstein / zeta piece? (2026-10-31)

Read-only survey of `intake/raw/thesis_rh/lean_rh_final/` (T = that root) and `intake/raw/thesis_other/`. No git, no
builds. "Proved" below means: no code-level `sorry`/`axiom`/`native_decide` in the file (comments and strings stripped by a
script, run over all 99 target files and all 829 SpherePacking files), plus a read of the statement. Nothing was
kernel-checked by me. Name checks with `lean_local_search` (index state "warming": absence in `Solutions/` is indicative only).

## 0. Answer

**No.** Nothing in the lattice / LP / sextet material gives a positivity certificate for the Eisenstein / zeta piece, and
nothing gives a hypothesis strictly weaker than RH. Where the chain breaks (details in section 1):

1. **The only place zeta enters is the Dirichlet-series identity `L(sigma_k, s) = zeta(s) zeta(s-k)`** (`SigmaTower.lean:49,89,97`;
   `Retirement.bridge5_e8_theta_to_zeta_product` Retirement.lean:693). That is Euler-product algebra on the coefficients. It
   transports no sign information: the sign structure of the Cohn-Elkies argument (`g<=0` outside a radius, `g^>=0`
   everywhere) is a statement about a Schwartz function on R^d and its lattice sums, with nonnegative integer weights `r_L(n)`.
2. **The "spectral side" of LP is a real dual lattice; the spectral side of Weil is the zero set.** LP needs `f^ >= 0` at
   dual points, which are real vectors, so only `f^|_R` matters (`SignMechanism.fourier_g_nonneg_all`:49). Weil needs
   `h^(rho) >= 0` at the zeros; for `h = g*g~` this is `|g^(gamma)|^2 >= 0` only when `gamma` is real, i.e. it IS RH.
   The thesis states this itself: `LatticeModel.lean:24-29` ("its dual 'zeros' are real by construction ... where the
   reality of the dual modes IS RH"), and `Certificate.nearBlock_nonneg` docstring (Certificate.lean:67-79): the LP
   prototype's `F^ >= 0` holds everywhere, "our near-band negativity is exactly what makes the zeta-case not a rote
   transposition"; witness at L=12: nearBlock = -4.81, far band pays +9.14.
3. **Poisson summation is the functional equation, not an explicit formula.** `Sum_L f = (1/covol) Sum_{L*} f^` is the
   Mellin dual of `Z_L(s) = Z_{L*}(d/2 - s)`. For E8 (`Z = 240 zeta(s) zeta(s-3)`, centre Re s = 2) it carries exactly the
   information of `zeta`'s own functional equation (already in Mathlib: `completedRiemannZeta_one_sub`). The thesis's
   `LatticeModel.lattice_explicit_formula` (LatticeModel.lean:47) re-reads Poisson as "comb = pole + zero side", but the
   "zero side" there is a sum over dual lattice vectors, not over zeros of anything.
4. **The Eisenstein L-function is not a GRH-type object in its own normalisation.** `zeta(s) zeta(s-k)` has its (conjectural)
   zeros on Re s = 1/2 and Re s = k+1/2, while its functional equation is s <-> k+1-s with centre (k+1)/2. So no positivity
   statement attached to the lattice theta Mellin transform (E8: zeros on 1/2 and 7/2, centre 2; Leech: centre 6) can be
   the Weil positivity for zeta: Weil positivity for that L-function is false in its own coordinates, and is the sum of two
   shifted zeta-forms in zeta's. (This is arithmetic I did on the formulas, not something in the files.)
5. **Where the lattice tower does carry sign information, it is on the cusp side or is trivial.** (a) `S_4 = S_8 = 0`, `S_12` 1-dimensional
   (`MatterOnsetRank24.matter_onset_at_rank_24`, MatterOnsetRank24.lean:62): at 8 and 16 every theta series is pure Eisenstein,
   so there is nothing to bound and the theta coefficients are `240 sigma_3`, `480 sigma_7`. (b) At 24, `Theta_Leech = E4^3 - 720 Delta`
   (`LeechTheta.leech_theta_eq_E4_cubed_sub_720_delta`, LeechThetaE4Cubed.lean:219). Nonnegativity of the lattice coefficients gives
   `tau(n) <= sigma_11(n)` (since `r(n) = (65520/691)(sigma_11(n) - tau(n))`), and over the Niemeier lattices a two-sided bound of
   the same size; Deligne's `|tau(n)| <= d(n) n^{11/2}` is far stronger. LP / design positivity never reaches Ramanujan-strength.
   (Check: `65520/691 * (sigma_11(2)+24) = 65520/691 * 2073 = 65520*3 = 196560`.) This is the mod-691 Eisenstein/cusp
   integrality coupling, not a bound.
6. **The thesis's own "sphere packing => RH" bridges are bare axioms with decorative hypotheses.**
   `GeometricRH.geometric_prime_sieve` (GeometricRH.lean:153): hypotheses H1..H6 are all theorems, conclusion
   `forall s, 1/2 < Re s -> zeta s <> 0`. With the six hypotheses discharged the axiom is *equivalent to RH* (plus the
   functional equation). Its attempted discharge `Retirement.geometric_prime_sieve_discharge` (Retirement.lean:639) ends
   in `sorry` after assembling six `have _hN := ...` with unused names; the comment there says the bridge "is the open step".
   `GeometricDeligne.sphere_packing_ramanujan_bridge` (GeometricDeligne.lean:110) concludes a finite level-167 matrix PSD fact
   that is separately proved (`DelignePSD167.deligne_psd_167`, DelignePSD167.lean:180, which uses `native_decide` at :108,:112);
   the file itself marks it quarantined (:104). It is Deligne-side (cusp) at one level, nothing about zeta.
7. **"E4 = Theta_E8" is not a lattice statement in the Lean.** `thetaE4 := H2^2 + H2 H4 + H4^2` (T/SpherePacking/ModularForms/
   Lv1Lv2Identities.lean:39) is a Jacobi-theta polynomial; `E4_eq_thetaE4` equates it with E4. No theorem equates it with
   `Sum_{v in E8} q^{|v|^2/2}`, and no shell count (240) for the E8 lattice exists in `SpherePacking/Dim8/E8` (grep). The Leech side
   is a genuine lattice theta (`thetaSeriesUHP LeechLattice`).

What the material does give is real but sits next to the problem: (i) a clean statement of how the sign-pattern "kernel < 0 beyond a
radius, transform >= 0 everywhere, equality kills every dual term" works (`SharpnessKill`, `LPBoundEngine`), useful as a
template for the zero-margin analysis of Weil windows; (ii) Eisenstein coefficient positivity (`sigma_k(n) > 0`, `negDE2_pos`)
used by Viazovska's proofs to get sign of `A(t), B(t)` on the imaginary axis, a one-variable ODE / Wronskian comparison with no
quadratic-form analogue.

## 1. Evidence by link

### 1.1 The LP / Poisson / equality-case chain
- `CohnElkies.LPBound` + `PoissonSummationGeneral` (`SchwartzMap.poissonSummation_lattice`), `EqualityCaseVanishing`,
  `EqualityCaseCommute`: generic-d, code-level hole free. Content: if `f` is Schwartz, real, `Re f <= 0` for `|x| >= r`,
  `Re f^ >= 0`, then `density <= f(0)/f^(0) * vol(B(r/2))`; equality forces `(f(x-y)).re = 0` on distinct centres and
  `f^(m)_re |expSum m|^2 = 0` for nonzero dual `m`. All are statements over a *periodic packing* and its dual lattice.
- Thesis wrappers: `LPBoundEngine.lp_bound_generic` (:35), `lp_equality_forces_vanishing` (:68),
  `optimality_forces_distance_spectrum` (:90), `lp_rigidity` (:101); `SharpnessKill.term_kill` (:45; Mathlib-only, proves the
  generic "nonpositive summable family with zero tsum vanishes"), `tight_forces_center_vanishing` (:84).
- Template transfer to Weil: the pieces map (comb <-> `Sum f(v)`, pole <-> `f^(0)`, zero side <-> `Sum_{m!=0} f^(m)`), but
  the sign hypothesis on the zero side needs real dual points (break 2). The thesis's own LP-to-Weil port failed:
  `Certificate.nearBlock_nonneg` is `sorry` (Certificate.lean:83) with the docstring recording the falsifying witness;
  `TheSwingBathtub` (hole map) stops at x ~ 1.19.

### 1.2 Magic functions, "sign mechanism", "sigma-line positivity", "window radial", "node structure"
- d=8: `g = (pi I/8640) a - (I/(240 pi)) b`, `g(0)=1`, `Re g <= 0` for `|x|^2 >= 2` (`g_cohnElkies1`), `Re g^ >= 0`
  (`g_cohnElkies2`). `SignMechanism` (SignMechanism.lean:44,49,55,76) re-exports `g = (pi/2160) sin^2(pi u/2) Int_0^inf A(t) e^{-pi u t} dt`
  with `A<0` (`A_neg`) and `B>0` (`B_pos`, T/SpherePacking/Dim8/MagicFunction/g/CohnElkies/IneqB.lean:23). `B_pos` is proved from
  `FReal s - c GReal s < 0` and `Delta_imag_axis_pos` (FG/Inequalities), i.e. from the Wronskian
  `SerreDer_22_L10_pos` (FG/Positivity.lean:703), itself `7200 Delta (-DE2) G + 640 Delta H2 F` with `-DE2 = 24 Sum n sigma_1(n) q^n` (`negDE2_pos`:365).
  Mechanism: positivity of Eisenstein q-coefficients on the imaginary axis + one MLDE for two solutions. One real variable, no cancellation
  between positive and negative terms. Weil's prime side has the *opposite* sign (`- Lambda(n)/sqrt n`), so the Eisenstein
  positivity enters where it does not help.
- `SigmaLinePositivity` (:101,:149): wrappers. Its docstring says `negDE2_pos`, `L10_SerreDer`, `SerreDer_22_L10_SerreDer` are
  not `public` and reproves two privately; the vendored tree has all three `public` (FG/Positivity.lean:365,670,673). Docstring is stale.
- d=24: `Dim24.f`, `fhat`, same cell walls at radius 2 (`NodeStructure.cell24_spatial_wall/cell24_spectral_wall`, NodeStructure.lean:47,53),
  double zeros at `|x|^2 = 2k, k>=3` (`node_deriv_zero`:41) and the special values (`MagicSpecialValues`, e.g. `fhatRadial_hasDerivAt_two` :105
  = double root of `f^` at the Leech radius; `a(0) = 113218560 I/pi`; 29 on the b-derivatives). `PackingCell.cell_saturation_self_dual`
  (:68): `f(sqrt2) = f^(sqrt2) = 1/156`. All integer bookkeeping of the construction; no L-function enters.
- `WindowRadial.windowToRadial` (WindowRadial.lean:88; DRAFT, "not wired"): lifts a Weil window `g` (even, supp in `|w| <= log x/2`) to
  `v |-> g(|v|^2)` on any real inner-product space. Proved (compact support gives Schwartz decay). It carries no positivity: the
  R^d Fourier transform of `g(|v|^2)` is a Hankel-type transform in `r^2`, unrelated to the Weil/Mellin transform of `g` in the log
  variable; `w<0` is not reached by `|v|^2`; a window is not required to satisfy any sign condition outside a radius.
- `Door.lean` (RiemannHypothesis/, "Phase A of the close, drafted skeleton"): goes the other way, `windowF(w) = 2 Re gRadial(e^{2w})`.
  Proved: `windowF_pole_overlap_on` (:98, pole-leg moment of `windowF` = truncated Mellin value of `gRadial` at -1/4, a change of variables),
  `windowF_nonpos_far` (:158, sign beyond `w >= log2/2`), `mellinTail_eq_laplace` (:219). Phase B (sectors / weights) does not exist; the same
  file flags `windowF_pole_overlap` (the unwindowed form) as junk-valued (both integrals non-integrable). A single function's sign
  pattern does not give positivity of the *quadratic form* `W(g) = <g, K g>` (comb as a measure with negative weights + archimedean kernel).
  Imported by `Certificate.lean` and `Retirement.lean`, both of which carry the `sorry`s above.

### 1.3 The theta engine and the zeta link
- Poisson for lattices: `ThetaEngine.theta_transform_S` (ThetaEngine.lean:34 region), `QuaternaryTheta.thetaSeries4_transform_S` (:246, rank-4 port),
  `RankOneThetaViaLattice.thetaSeries1_transform_S_imaginary_axis` (:219, imaginary axis only), `ZetaThetaSelfDuality.theta_transform_imaginary_axis` (:67,
  from Mathlib's `Real.tsum_exp_neg_mul_int_sq`), `ZetaThetaBridge.theta_rank1_transform` (:24 = Mathlib `jacobiTheta_S_smul`).
  All proved. They say: the theta kernel behind `completedRiemannZeta` is the d=1 case of the engine. True, and it is Riemann's 1859
  argument; it gives the functional equation only (the files say "Does not touch RH itself").
- `ThetaLeeYang` (RiemannHypothesis/): `jacobiTheta2_half_add_half_tau` (:195) and `jacobiTheta2_zero_lattice` (:242) are proved (Mathlib-only);
  `theta_half_periods` (:275) uses SpherePacking `H2/H3/H4_ne_zero`. The converse `ThetaZerosLattice` (:294) is a `def ... : Prop`, unproved
  (the Jacobi triple product), and `theta_zeros_re_half` (:304) is conditional on it. This is Lee-Yang in the *fugacity* variable `z` of the
  theta function, for fixed `tau`; the file itself says RH is about the Mellin *mixture* over `tau`, which Lee-Yang does not preserve.
- `SigmaTower.sigma_localization_general` (:49) + `tower_line_e8` (:89, k=3), `tower_line_leech` (:97, k=11): `L(sigma_k,s) = zeta(s) zeta(s-k)`. Proved, pure
  Mathlib. Also `PhotonLine.sigma_localization` (k=1) and, in this repo, `RH.Thesis.HeckeLOperator` photon-zeta nodes (local search:
  `Solutions/S_RH_Thesis_HeckeLOperator_heckeL_photon_zeta.lean`). A duplicate `RiemannHypothesis.SigmaSpine.sigma_localization_general` exists in T.
- `LambertZetaWeld.E2_lambert_priced_by_zeta` (:27), `MassZetaWeld`, `ClassNumberComb`, `ZetaFourFold`: `-24 = 2/zeta(-1)`, mass `(p-1)/12 = (1-p) zeta(-1)`,
  `H(0) = -1/12 = zeta(-1)`. Normalisation constants of Eisenstein series (`-2k/B_k`); numerology of one number, no inequality.
- `PackingDictionary.sigma_line_weld` (:57): conjunction `E2 = 1 - 24 Sum sigma_1(n) q^n` and `Lambda * sigma_1 = log * id`; two unrelated true facts sharing the
  symbol `sigma 1`.
- Epstein-zeta point (arithmetic, not in files): `Z_{E8}(s) = 240 zeta(s) zeta(s-3)` has its functional-equation centre at Re s = 2 and (under RH) zeros at
  1/2 + i gamma and 7/2 + i gamma; the Leech Dirichlet series is `(65520/691)(zeta(s) zeta(s-11) - L(Delta,s))`, a sum with no Euler product. I did not compute zeros.

### 1.4 The coding-theory / sextet material
- Lean: `SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/` (`GolayDefs.lean:42 IsExtendedBinaryGolayCode`, `GolayConcrete.lean`, `GolayUniqueness/*`,
  `WittDesignUniqueTheory/*`, `Biplane*`, `Steiner*`), `BS81/Thm13-15`, `KissingUniqueness.lean`, `Rigidity/Classify/*`. What is proved: the extended
  Golay code is unique; the S(5,8,24) Witt design is unique; a 196560-point kissing configuration in R^24 is isometric to Leech's minimal vectors
  (`kissing_configuration_unique_24_bs81`); the equality-case lattice is Leech (`latticeL_isometric_leech`); an even unimodular rootless rank-24 lattice has
  `Theta = Theta_Leech` (`thetaSeriesUHP_eq_leech_of_even_unimodular_rootless`). Pure combinatorics / geometry. **No M24, sextet, or tetrad in any Lean
  file** (grep over SpherePacking, ClassicalRH, RiemannHypothesis, RHClose; only a bibliographic mention of Brouwer's paper at
  `WittDesignUniqueTheory/ClassicalWitt/Uniqueness.lean:18`).
- Sextet / tetrad (thesis_other): `04_substrate/chapter.md:1030-1100` and Sage `11_qm_brandt_arithmetic/sage/75_leech_build_and_order5.sage`
  (sextet at :130-146, `eta = (2I - J)/2`), `76_leech_order5_and_fold.sage`, outputs `_out/76_leech_order5_and_fold.txt`.
  Construction: Leech in the norm-32 integral model from the Golay code, seven generators of Aut (3 Golay sign changes, 3 M24 permutations, Conway's tetrad
  map `xi` on a sextet, which preserves Leech only with a sign flip on one tetrad: `xi(flip=0)` False, `xi(flip=1)` True), random words give an order-5
  fixed-point-free `sigma` (trace -6), `M = sigma + sigma^-1` satisfies `M^2 + M - I = 0`, charpoly `(x^2+x-1)^12`; minimal-vector norms split
  37800 : 120960 : 37800 = 5 : 16 : 5. The sextet is a device for generating enough of Co_0 to find a golden-ratio element. It carries no positivity and no
  L-function. The Lean counterpart is `GoldenTerminiLeech` (explicit matrices, `decide +kernel`; `sigma_L_order5` :131, `theta_L_golden` :134) and
  `GoldenLeechWitness` (Confluence).

## 2. Hole census (code level)
| Scope | sorry | axiom | native_decide | other |
|---|---|---|---|---|
| T/SpherePacking (829 files) | 0 | 0 | 0 | 1 `partial def` (meta tactic `Tactic/NormNumI.lean:111`) |
| ClassicalRH/Confluence (82 files) | 0 | 3 | 0 | |
| GeometricDeligne, GeometricRH, PackingTheory, PeriodicPackingTorus, Routes/SpherePackingWire | 0 | 2 | 0 | |
| the ten RiemannHypothesis/ files | 0 | 0 | 0 | |
| (outside scope, same chain) Retirement.lean:639 `geometric_prime_sieve_discharge`; Certificate.lean:83; DelignePSD167.lean:108,112 | 2 | | 2 | |

The five axioms: `Confluence/ExplicitFormulaAxiom.explicit_formula_windows` (:24, literature, in this repo's hole map), `Confluence/MembershipTarget.brs_corollary_1_1`
(:124, BRS Cor 1.1, literature), `Confluence/StabilityTheorem.weil_criterion_windows` (:121, already proved here as `RH.Thesis.weil_criterion_windows_proved`),
`GeometricDeligne.sphere_packing_ramanujan_bridge` (:110), `GeometricRH.geometric_prime_sieve` (:153). No `axiom ... : True` stubs in the scope.
Docstring errors found: `PeriodicPackingTorus.lean:39` says "proof left as sorry" but the theorem (:67) is fully proved; `Routes/SpherePackingWire.lean:45,135` says
"we sorry it honestly" but `leech_tau_bridge` (:143) has no sorry because its statement was weakened to `SpherePackingConstant 24 = ... /\ 0<349 /\ Prime 349 /\ 29 | 348`
(proved by `decide`), so the "bridge" proves nothing about Hecke eigenvalues; `PackingTheory.lean` says "828 files" (829).

## 3. Per-module table (thesis side)
Verdict: PORT = worth taking into this repo; MAYBE = idea worth keeping with a stated need; SKIP = nothing for the RH reduction.

| Module | Proves | Holes | Link to zeta / RH | Verdict |
|---|---|---|---|---|
| Confluence/LPBoundEngine (RH/ copy: 82 lines) | wrappers of LP bound, d=8,24 optimality, equality-case chain | none | none | SKIP (needs SpherePacking); MAYBE as template (sec 4) |
| Confluence/SharpnessKill | `term_kill` (Mathlib-only), wrappers of equality case | none | none | MAYBE: `term_kill` is a 6-line generic fact, only needed if the zero-margin analysis wants it |
| Confluence/SignMechanism | wrappers: g1, g2, Laplace forms, `A<0`, `B>0` | none | none | SKIP |
| Confluence/SigmaLinePositivity | wrappers `F_pos`, `G_pos`, Wronskian positivity, two private re-proofs | none | none (docstring stale) | SKIP |
| Confluence/WindowRadial (DRAFT) | window -> radial Schwartz fn | none | none; no sign content | SKIP (see 1.2) |
| Confluence/NodeStructure, MagicSpecialValues, PackingCell, UncertaintyDictionary, RigidityTemplate, PackingDictionary, SplitSquareDictionary, RemainderDiscipline, WeightShiftAlgebra, SymmetricSumInterface, ContourEngine | wrappers of SpherePacking theorems (special values, walls, rigidity, S-transform of phi0, DivDisc bound, `t->1/t`, Cauchy-sequence lemmas, Mobius contour change) | none | dictionaries are prose; the only formal zeta-facing items are `sigma_line_weld` and `E2_anomaly` (E2 transform) | SKIP |
| Confluence/QuaternaryTheta | rank-4 theta, S-transform (:246), summability | none | Brandt level (quaternary forms); engine only, Fricke dressing separate | MAYBE: only if the Brandt-level work wants `Theta_L(-1/tau)` as a theorem; check `Def_RH_BrandtTower_*` first |
| Confluence/RankOneThetaViaLattice, ZetaThetaSelfDuality, ZetaThetaBridge | rank-1 theta transform (imag. axis); Mathlib FE | none | functional equation only | SKIP (Mathlib has it) |
| Confluence/ThetaEngine, NiemeierBackbone, GolayLeechChain | wrappers: general-lattice S-transform, rootless => Leech theta, coefficient 196560, Golay/equality-case => Leech | none | none (cusp-dimension forcing only) | SKIP |
| Confluence/SigmaTower, PhotonLine, LambertZetaWeld, MassZetaWeld, ZetaFourFold, ClassNumberComb, CombBridge, CombEval, DirichletCancel, WardSigmaWeld | sigma_k L-series = zeta*zeta(s-k); Lambda*sigma_1 = log*id; zeta(-1) numerology; class-number comb | none | the Eisenstein / zeta identification, algebraic only | SKIP (repo already has the photon-zeta nodes) |
| Confluence/MembershipTarget | `brs_corollary_1_1` axiom, `HasVanishingInterpolationData`, `rh_of_membership` | 1 axiom | BRS interpolation is a genuine zeta-side uniqueness statement but is literature input | MAYBE: not lattice; only if a Fourier-interpolation route is opened |
| Confluence/ExplicitFormulaAxiom, StabilityTheorem, Transport, CloseTarget, RankOne*, BackwardChain, MirrorSplit, PoleParity, BalanceLimit, ... (Weil-form modules) | Weil-form algebra, rank-one criterion | 2 axioms (above) | the RH-strength core, no lattice content | out of scope here; covered by the main reduction |
| Confluence/GoldenCycleWitness, GoldenLeechWitness, FrickeWitness, GramWitness, LevelTraceIdentity167(Ext), Rank2Shell, Crystal*, OrbitCensus, ... | `decide` identities on Brandt / Leech literals | none | none | SKIP (golden ladder closed per LIVE_PROOF) |
| GeometricDeligne | magic fn / E4 re-exports, the bridge axiom, `resolvent_pd_geometric` (:139) | 1 axiom (+ `native_decide` via DelignePSD167) | conclusion is a separately proved level-167 matrix fact | SKIP |
| GeometricRH | e8/leech optimal re-exports, `geometric_prime_sieve` axiom, `riemann_hypothesis` from it | 1 axiom | axiom = RH with decorative hypotheses | SKIP |
| PackingTheory | `import SpherePacking` | none | none | SKIP |
| PeriodicPackingTorus | `compactSpace_quotient_lattice` (:67) | none (docstring wrong) | none | SKIP |
| Routes/SpherePackingWire | optimality re-exports, `leech_tau_bridge` (weakened) | none | none | SKIP |
| RH/LPBoundEngine, MagicSpecialValues, NodeStructure, PackingCell, PackingDictionary | ports of the Confluence files (diff: provenance headers only) | none | none | SKIP |
| RH/ThetaLeeYang | zero lattice of `jacobiTheta2` (:242), half-period nonvanishing | none; `ThetaZerosLattice` unproved Prop | fugacity-variable Lee-Yang for fixed tau | SKIP; MAYBE `jacobiTheta2_half_add_half_tau`/`_zero_lattice` as Mathlib-only filler if a theta-zero lemma is ever needed |
| RH/Door | transport of d8 `gRadial` to log coordinate (:98,:158,:219) | none | pole-leg moment = Mellin at -1/4; sign beyond seam only | SKIP (Phase B absent; downstream sorries) |
| RH/PolyaKernelSchwartz (1088 lines) | Polya kernel `Phi`: `psi_S_transform` (:507), `polya_even` (:857), `polya_smooth` (:441), `polya_decay_two_sided` (:920), `polyaMellinIntegrable_holds` (:1011) | none | rank-1 theta only; the SpherePacking import is a record. Residual `PolyaTransform` (PolyaKernel.lean:220, `mellinWindow Phi = xi/2`) unproved | MAYBE (see 4) |
| RH/GoldenTermini(+Leech) | order-5 golden element on E8 / Leech Gram matrices, `decide +kernel` | none | none | SKIP (the repo has the golden ladder) |
| RH/LatticeModel | `lattice_explicit_formula` (:47): Poisson at v=0 | none | prose claims "lattice RH trivial"; formula is the lattice FE | SKIP |
| RH/NodeStructure | = Confluence/NodeStructure | none | none | SKIP |
| RH/MonsterBridge | `leech_kissing_feeds_moonshine` (:28): `thetaCoeff Leech 2 = 196560`, `47*59*71 = 196883`, `196884 - 196560 = 12*27` | none | arithmetic coincidence | SKIP |

## 4. PORT and MAYBE lists
**PORT:** none for the RH reduction. Nothing in scope closes or weakens the single RH-strength statement, and the proved lattice facts
are either in Mathlib, already in this repo (photon-zeta, golden ladder), or depend on the SpherePacking package (not a dependency of this repo; a
new dependency needs a `bump/` branch and Tom's yes).

**MAYBE:**
1. *Pólya kernel facts* (`PolyaKernelSchwartz`: `psi_S_transform`, `polya_even`, `polya_smooth`, `polya_decay_two_sided`, `polyaMellinIntegrable_holds`; need
   `PolyaKernel.lean` defs). Mathlib-only proofs of evenness / smoothness / super-exponential decay of `Phi = 3 t^{5/4} psi' + 2 t^{9/4} psi''`.
   Needs: a decision to use the Polya / de Bruijn-Newman route (nothing in this repo uses `Phi`; local search finds no `polya_*`), then `PolyaTransform`
   (Mellin of `Phi` = `xi/2`, residual: Fubini + continuation) closed first. Not lattice material.
2. *Template for the zero-margin analysis of Weil windows:* `SharpnessKill.tight_forces_*` + `LPBoundEngine.lp_equality_forces_vanishing`: "a tight
   inequality kills every nonnegative dual term". Needs: a Weil-side statement of the form "`W(g) = 0` for an extremal window forces `g^(gamma)` to vanish at every
   zero", which is the thesis's own `Stability` criticality language; the lattice file supplies the shape, not the ingredient.
3. *Venkov-type argument, Eisenstein part killed by harmonicity* (not in the Lean; from the design-theory literature, flagged in thesis sage
   `60_design_strength_gegenbauer_index_krein_signature.sage`, not read by me): theta series with a harmonic polynomial are cusp forms, so the
   Eisenstein component is projected out, and dimension formulas then force designs. This is the only place the lattice side *removes* the Eisenstein
   piece instead of carrying it. Needs: a use for a cuspidal-only identity; it says nothing about zeta.
4. *`QuaternaryTheta.thetaSeries4_transform_S`* for a Brandt-level theta/Fricke statement, if the Brandt tower work needs `Theta_L(-1/tau)` for rank-4 lattices as a
   theorem rather than a literal check. Needs: a consumer in `Def_RH_BrandtTower_*`; SpherePacking-dependent (uses `poissonSummation_lattice` and radial-Schwartz bridge).
5. *BRS Corollary 1.1 route* (`MembershipTarget`): Fourier interpolation with nodes `log n / 4 pi` and zeta zeros is a genuine uniqueness theorem on the zeta side.
   Needs: the vanishing interpolation data for the limiting near-annihilator, i.e. the thesis's open clause (M). Not lattice.

## 5. Not verified / limits
- Nothing was compiled; "no sorry/axiom" is a text-level fact. `native_decide` appears only in DelignePSD167 (outside the requested set but imported by GeometricDeligne).
- I did not read the interior of every SpherePacking file; for `CohnElkies/*`, `Dim24/Uniqueness/*`, `ModularForms/*` I relied on file headers, main-theorem statements, and the hole scan.
- The remaining ~35 Confluence files (Weil-form, Brandt, crystal, golden) were read at docstring level only; none imports SpherePacking.
- The statements in section 0 items 4 and 5 (Epstein zero locations, coefficient bounds) are my own arithmetic from standard facts, not from the files; the claim that the Leech Dirichlet series has zeros
  off Re s = 6 is an expectation, not computed. That LP is not sharp at d=32 (BW32) is from the literature, not the files.
- `lean_local_search` index was "warming"; the claim that `Solutions/`/`Definitions/` do not contain lattice-theta or Polya declarations rests on partial results.
