# The Bridge's "Brandt" files, read in full (2026-10-24)

Reader: an Opus agent, read-only, over `lean/OAI/Bridge/` on `thesis-bridge`, with `lean_verify` on the theorems
marked [V]. Paths under `lean/`.

## Headline

**No Bridge file holds a Brandt object.** Every "Brandt" in `GraphRH`, `CMWindow`, `CMLevels`, `PhotonSector`,
`HilbertPolya`, `BowenLanford`, `PhotonRenorm`, `GramPhotonSplit`, `LongDualObstruction` is docstring prose.
`BrandtVPhotonSplit`, cited by two of them, does not exist in this tree. The one concrete matrix is
`OAI/Thesis/ClassicalRH/BrandtData.lean :: B167` (level 167, ℓ = 2, from Sage), with `B167_threeRegular`
(row sums 3, by `decide`), `orbitA_divisibility`, Eichler weights `D167`, `B167_eichler_relation`, and in
`Confluence/EichlerMetric.lean` `B167R_real_spectrum` [V]. No cusp complement is defined and no Ramanujan is proved
for it; its only "Deligne" is the inconsistent axiom. (`OAI/Thesis/` is reference only.)

[V] standard axioms: `GraphRH.level_graphRH`, `WilsonPencil.ramanujan_of_metric`, `photon_metric_indefinite`,
`GramPhotonSplit.low_exponent_of_split`, `PhotonLevelCM.photonLevel`, `PrincipalPhoton.principalRowIntegral_eq_photon`,
`BowenLanford.not_tower_of_periodic`, `CMLevels.riemannHypothesis_of_levels`, `HilbertPolya.riemannHypothesis_of_lemmaA`,
`PhotonPrincipalSplit.block_photon_eq_class_one`, `PhotonRenorm.riemannHypothesis_of_renormalized`,
`LongDualObstruction.line_removal_floor`, `CMWindow.Level.LSeries_ne_zero`, `BrandtData.B167_threeRegular`,
`EichlerMetric.B167R_real_spectrum`. `PhotonSector.riemannHypothesis_of_photon` depends on `sorryAx`.
`ThesisAxiomCheck.deligne_bound_inconsistent` / `gramPoint_axiom_inconsistent` depend only on the axiom each refutes.

## File by file

- **GraphRH.lean** (58 l.): no definitions; `deligne_sq_le` (`λ_f(ℓ)² ≤ 4ℓ` from the field `Level.deligne`),
  `level_cusp_heckePoly_ne_zero`, `level_graphRH` (`∏ f, heckePoly (L.lam f ℓ) ℓ s ≠ 0` on Re s > ½). The "Ihara
  determinant" is a product over an abstract finite index type.
- **Thesis/RHProof/GraphRH.lean** (ported): `axiom deligne_bound … (hcusp : True)` (inconsistent),
  `ihara_roots_verified : True`, `lee_yang_verified : True`; proved: `ihara_discriminant_nonpos`, `mass_gap`,
  `eisenstein_discriminant`. "B₂(167)" in docstrings only.
- **ThesisAxiomCheck.lean**: `deligne_bound_inconsistent : False` (via `deligne_bound 1 one_pos 3 trivial`),
  `gramPoint_axiom_inconsistent : False`.
- **WilsonPencil.lean** (96 l.): `pencil l z = 1 − l z + 2 z²`, `T l = !![l,-2;1,0]`, `M l = !![1,-l/2;-l/2,2]`;
  `pencil_eq_heckePoly` (at `z = 2^{−s}`), `pencil_massless_photonPoly` (λ = 3), `transfer_metric`
  (`Tᵀ M T = 2 M`), `det_metric` (`(8 − l²)/4`), `ramanujan_of_metric : 0 ≤ det (M l) → heckePoly l 2 s ≠ 0` on
  Re s > ½ (one direction only; PSD not formalized), `photon_metric_indefinite : (M 3).det = −1/4`.
- **GramPhotonSplit.lean** (172 l.): `photon v A := Σ_c ⟪v c, A⟫ • v c` (projection onto a family); proved
  `inner_eq_photon_add_cusp`, `norm_sq_cusp`, `photon_energy_le`, `norm_inner_le_split`, `low_bound_of_split`,
  `low_exponent_of_split` (orthonormal `v`; cusp Gram ≤ Z^d; photon Gram ≤ Z^{d+b/6}; row norm ≤ Z^{M'}; rows'
  photon share ≤ Z^{−κ}Z^{M'}; conclusion `‖⟪A,B⟫‖ ≤ 2 Z^{(d+M')/2 + max 0 (b/12 − κ/2)}`). `κ` is a free input.
  Correction note 2026-10-23: OpenAI's exceptional block is not rank-one per class, so identifying `v` with their
  exceptional frequencies fails.
- **PhotonSector.lean** (151 l.): `photon_LSeries` (`LSeries σ₁ s = ζ(s)ζ(s−1)`, Re s > 2),
  `cm_dual_cancel_orthogonal_photon`, `cm_char_cusp`, `structure PhotonTower` (Φ analytic, → `regularizedL η₀`
  locally uniformly on Re s > ½), `riemannHypothesis_of_photonTower (hzf : LocallyZeroFree)`;
  `photonTower_exists … := by sorry` (RH-equivalent as stated).
- **CMWindow.lean** (179 l.): `structure Level` = abstract spectral data: `ι` finite, `w ≥ 0`, `mass : Σ w = 6`,
  `lam : ι → ℕ → ℝ`, `lam_one`, `deligne : ∀ f n, |lam f n| ≤ d(n)√n` (input field). `LevelOf η` adds `c ≠ 0`, `N`,
  `cm_window : ∀ n < N, coeff n = c * normFiberCoeff (idealCoeff η) n` (input). `levelSignal`, `WindowBound`. Proved:
  `coeff_one`, `norm_coeff_le_deligne` (`≤ 6 d(n)√n`), `norm_coeff_le` (`≤ 6 n^{3/2}`), `norm_LSeries_sub_six_lt`,
  `LSeries_ne_zero` (Re s ≥ 7/2). No matrix, class set, Eisenstein vector or `P_η`.
- **CMLevels.lean** (77 l.): `towerOfLevels` (`C := 6`, `κ := 3/2`), `towerSignal_eq_levelSignal`,
  `riemannHypothesis_of_levels` [V], hypothesis-only (levels for every primitive η, `c = 6`, `N_k → ∞`, uniform
  `WindowBound`).
- **HilbertPolya.lean** (188 l.): `structure Tower (E)` = arbitrary self-adjoint operators `A : ℕ → E →L[ℂ] E`;
  `Tower.evolution` (`expUnitary`), `LemmaA T η c`; proved `coefficient_bound`, `signal_isBigO_of_lemmaA`,
  `probePair_of_lemmaA`, `zeta_ne_zero_of_lemmaA`, `riemannHypothesis_of_lemmaA` [V] (hypothesis-only; "exactly as
  strong as the zero-freeness it gives").
- **BowenLanford.lean** (269 l.): `B` an arbitrary complex matrix; `pencil_det`, `level_det_split` (hypothesis
  `charpoly.roots = 3 ::ₘ cusp`), `cusp_det_ne_zero`, `orbitCount` / `trace_pow_eq_sum_orbits` (nonnegativity and
  integrality of `π_d` not proved), `P := 2πi/log 2`, `zeta_not_periodic`, `regL_not_periodic`,
  `not_tower_of_periodic` [V]. Conclusion: 2-isogeny determinants live at the prime 2.
- **LongDualObstruction.lean** (102 l.): `energy w c := Σ ‖⟪w k, c⟫‖²`; `row_test_after_line`, `line_removal_floor` [V].
- **PhotonRenorm.lean** (237 l.): `heckePoly a p s`, `E s := heckePoly 0 2 s * heckePoly 1 3 s`, `photonPoly`,
  `ward`, `Lstar := L(η₀)·E`, `structure RenormalizedTower`, `LocallyZeroFree`; proved `heckePoly_ne_zero`
  (`a² ≤ 4p` ⇒ zero-free on Re s > ½), `E_ne_zero`, `E_zero : E 0 = 9`, `photonPoly_eq`, `ward_one : ward a p 1 = 0`,
  `E_eq_photon_div_ward`, `toPhotonTower`, `riemannHypothesis_of_renormalized` [V];
  `renormalizedTower_exists … := by sorry`.
- **PhotonLevelCM.lean** (435 l.): target `photonTargetEta0` (`bEta0 n = r(n)/6`, `Q := 3`, `B := 5`, weight-1 law
  `theta_bEta0_fe` from OpenAI's `HeckeTheta.pair`); `spread`, `levelCoeff j n := 36 Σ_{k+l=n} bEta0 k · spread j l`;
  `theta_level` (`= 36 θ_b(t/√j) θ_b(t√j)`), `levelCoeff_fricke` (weight-2 law from the weight-1 law);
  `photonLevel j : PhotonLevel photonTargetEta0` with `q = 3j`, `N = j`, `C = 576`, all fields proved [V];
  `photonLevels k := photonLevel (k+1)`. A product of two lattice thetas, not a quaternionic object.
  `PhotonLevel T` fields (`PhotonLevel.lean:357–367`): `S`, `q` (`q_pos`, `Q_le`), `N` (`N_pos`),
  `window : ∀ n < N, S n = 6 T.b n`, `C` with `diff_bound : ‖S n − 6 T.b n‖ ≤ C n²`, `fricke`.
- **PrincipalPhoton.lean** (116 l.): `principalRowIntegral_eq_photon` [V]: OpenAI's principal row integral, with both
  `LFunction (fixedSourcePrincipal S)` factors (at `6z`, Re = 12, and at `w`, Re = 3) rewritten as
  `photonTargetEta0.L · HeckeFiniteDeletion.factors`, via `fixedSourcePrincipal_mask`,
  `LFunction_fixedSourcePrincipal_eq_photon`, `photon_eq_eta0` (`photonTarget_eta0_L`). `η₀ :=
  HeckeDirichlet.character (1 : DirichletCharacter ℂ 1)`, `L(η₀,s) = ζ(s)·L(χ₋₃,s)`. An exact rewriting identity; no
  bound, no zero-free information.
- **PhotonPrincipalSplit.lean** (1066 l.): "no family fixed before the window W₀". `photonLow`/`cuspLow` for an
  arbitrary family; `photon_add_cusp_eq_split` (`= principalRowIntegral + Σ_{u≠1} rowIntegral`), `photon_defect`,
  `aliasing_identity`, `no_windowFree_photon`/`_cusp` (conditional on `PrincipalRowSampleSensitive`, a named
  unproved target). Part II: `photonResidues c := {x | IsUnit x ∧ ∃ t, x = t^6}`, `blockPhotonClass`,
  `block_poisson_filtered`, `blockPhotonClass_mul`, `actualCongruenceCoefficient_photon`, `block_photon_eq_class_one`
  [V]. "Photon" here = the sixth-power residue class mod `c`.

## Open inputs touched

`sorry`: `PhotonSector.photonTower_exists`, `PhotonRenorm.renormalizedTower_exists`. Hypothesis-only RH theorems:
`CMLevels.riemannHypothesis_of_levels` (uniform `WindowBound`), `HilbertPolya.riemannHypothesis_of_lemmaA`,
`PhotonSector.riemannHypothesis_of_photonTower`, `PhotonRenorm.riemannHypothesis_of_renormalized`,
`PhotonPrincipalSplit.no_windowFree_*`. Inconsistent thesis axioms: `RHProof.GraphRH.deligne_bound`,
`RHProof.GramPoints.gramPoint_exists_unique`.
