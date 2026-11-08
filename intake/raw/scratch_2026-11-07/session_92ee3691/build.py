import json, re
R = '/Users/tomblackburn/Developer/rh-lean'
SRC = json.load(open('srcdocs.json'))
nodes = [n['src'] for n in json.load(open(f'{R}/scripts/pipeline/units/unit46.json'))['nodes']]

ONE  = "Proof path: riemannHypothesis_of_widen_core (the live route, through widen_core as PFMat of every finite family of level-(n+1) windows, by widenCore_iff_allSpans_all) — the one-window step: "
CLS  = "Proof path: riemannHypothesis_of_widen_core (the live route, through widen_core as PFMat of every finite family of level-(n+1) windows, by widenCore_iff_allSpans_all) — the photon-energy classification of photon-free positivity: "
LIVE = "Proof path: riemannHypothesis_of_widen_core (the live route, through widen_core) — "
STAB = "Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — "
DIL  = "Proof path: riemannHypothesis_of_widen_core (the live route, through widen_core), along the dilation path of RH.Flips from the level-2 base photonFree_le_two — "
BOTH = "Proof path: riemannHypothesis_of_widen_core (the live route, through widen_core) and stability_iff_rh with RH.Hub.hub — "

A = 'ACCURATE'; S = 'STALE'; F = 'FALSE'
# short name -> (verdict, problem, corrected_main_or_None, proofpath_or_None)
D = {
# ---------------- SwitchAlgebra (no door uses it: no proof-path sentence)
'hyp_isotropic_axis': (A, '', None, None),
'hyp_lagrangian': (S, "cites the paper's step and its sign planes, which the Lean does not mention",
  "Over a field with `2 ≠ 0`, a subspace `U` of the hyperbolic plane equal to its own orthogonal (`U = U⊥` for `hypB`) is one of the two axes, `span {(1, 0)}` or `span {(0, 1)}`.", None),
'two_plane_lagrangian': (S, "reads the statement as the paper's switch at a new prime on a localisation image, which the Lean does not state",
  "Over a field with `2 ≠ 0`, a subspace `U` of `H₊ ⊕ H₋` (the form `twoB`) that is stable under `(x₊, x₋) ↦ (x₊, -x₋)` and equals its own orthogonal is the product of its two slices (its preimages under `inl` and `inr`), and each slice is an axis of its plane: a self-annihilating, sign-stable subspace splits into one axis per sign.", None),
'polar_vanish': (A, '', None, None),
'polar_detect': (S, "'independent' is not a hypothesis: each functional is only nonzero somewhere on the span",
  "Over a field with `2 ≠ 0`, if `M` is closed under addition and each of `f₁, f₂` is nonzero somewhere on the span of `M`, then `f₁ x * f₂ x ≠ 0` for some `x ∈ M`. Two signals, each present somewhere on a span, are seen together at one generator.", None),
'step_total_pos': (A, '', None, None),
'step_parity': (A, '', None, None),
'rtg_parity': (A, '', None, None),
'reach_small': (A, '', None, None),
'odd_reaches_one': (S, "cites the paper and a κ = 1 class that the Lean does not mention",
  "From any `(p, m)` of odd total, a chain of steps reaches total 1, the terminal dimension one.", None),
'even_never_one': (A, '', None, None),
'one_stuck': (A, '', None, None),
'cocycle_coboundary': (S, "cites the paper's local vanishing; does not state the cocycle condition",
  "If `b` is a 1-cocycle of `G` in an `R`-module `A` (`b (g * h) = b g + g • b h`, the `G`-action commuting with `R`) and a central `z` acts as the scalar `c ≠ 1`, then `b` is the coboundary of `(c - 1)⁻¹ • b z`: `b g = g • v - v` with `v = (c - 1)⁻¹ • b z`. A central element acting by a scalar other than 1 kills first cohomology.", None),
'rtg_pos': (A, '', None, None),
'even_reaches_two': (A, '', None, None),
'small_step_keeps_total': (A, '', None, None),
'small_rtg_keeps_total': (A, '', None, None),
'one_one_stuck': (A, '', None, None),
'cocycle_identity': (S, "names a sibling statement; does not state that `b` is a cocycle",
  "The cocycle identity: if `b` is a 1-cocycle (`b (g * h) = b g + g • b h`) and a central `z` acts as the scalar `c`, then `(c - 1) • b g = g • b z - b z` for every `g`.", None),
'two_plane_lagrangian_finrank': (S, "cites the paper's count at a new prime and points at a sibling statement instead of stating the hypotheses",
  "Over a field with `2 ≠ 0`, a sign-stable self-annihilating subspace `U` of `H₊ ⊕ H₋` (stable under `(x₊, x₋) ↦ (x₊, -x₋)` and equal to its own orthogonal for `twoB`) has dimension exactly 2, one axis per sign.", None),
# ---------------- HyperbolicKappa (no door uses it: no proof-path sentence)
'no_negPlane_of_nonneg': (S, "names the `KappaOne` condition, which is not in the Lean",
  "If `fW` has nonnegative real part on the diagonal, the hyperbolic plane added to `fW` has no negative plane (`NegPlaneG`). One hyperbolic plane over a positive part satisfies the condition \"no negative plane\".", None),
'hyp_neg_vector': (S, "states the value `-2` and that the one negative square is in the switch plane; the Lean says only that the real value is negative, given `fW 0 0 = 0`",
  "When `fW 0 0 = 0`, the hyperbolic plane carries a negative vector: `((1, -1), 0)` has negative real value for the hyperbolic plane added to `fW`. A negative square lies in the switch plane.", None),
'negPlane_of_neg': (A, '', None, None),
'no_negPlane_iff': (A, '', None, None),
# ---------------- OneWindow: the one-window step
'quad_option': (A, '', None, ONE + "the block split behind the Schur-complement test of an added window"),
'dot_mulVec_symm': (A, '', None, ONE + "symmetry of the Gram form, used in the Schur-complement and photon computations"),
'quad_shift': (A, '', None, ONE + "the Schur complement of the added window in Galerkin-shifted coordinates"),
'pole_shift': (A, '', None, ONE + "the pole constraint in Galerkin-shifted coordinates"),
'shiftVec_surj': (A, '', None, ONE + "the shifted coordinates reach every vector, so the shifted test is the whole test"),
'pfm_option_iff': (S, "compares the statement with the switch of another project, which the Lean does not mention",
  "**Exact one-window criterion.** Adding one window to a span (Galerkin representer `w`, `A w = b`): photon-free positivity of the enlarged Gram form is equivalent to `0 ≤ uᵀAu + t² s` on the hyperplane `c'·u + t δ = 0`, with `s` the Schur complement and `δ` the pole defect. The whole effect of one new window is the pair `(s, δ)`.",
  ONE + "the exact test for one added window"),
'pfm_option_iff_of_delta_ne': (A, '', None, ONE + "the test for an added window with nonzero pole defect"),
'pfm_option_iff_of_delta_zero': (A, '', None, ONE + "the test for an added window with zero pole defect"),
'schur_pos_of_photon': (S, "calls any negative direction `u₀ᵀAu₀ < 0` a photon; in these statements a photon is `A x₀ = c`",
  "If the old block `A` has a negative direction `u₀` (`u₀ᵀAu₀ < 0`; a photon of negative energy is one) and `δ ≠ 0`, photon-free positivity after adding the window forces a strictly positive Schur complement `s > 0`.",
  ONE + "the sign of the Schur complement when the old span has a negative direction"),
'crossAutocorr_comm_of_even': (A, '', None, ONE + "symmetry of the cross-autocorrelation of windows, hence of the Weil Gram matrix"),
'gram_symm': (A, '', None, ONE + "the Weil Gram matrix is symmetric, so the matrix tests apply to PFMat"),
'pfMat_option_iff': (S, "names a sibling statement and carries route commentary that belongs in the proof-path sentence",
  "**One window at a time, for the Weil form.** For windows `ψ` indexed by `Option ι` (a span `ψ ∘ some` and one new window `ψ none`) and `w` the Galerkin representer of the new window in the old Gram matrix `A₀`, `PFMat x ψ` (photon-free positivity of `weilForm x` on the enlarged span) is exactly the scalar test `0 ≤ uᵀA₀u + t² s` whenever `c·u + t δ = 0`, with `c` the old pole vector, `s` the Schur complement and `δ = M₀(ψ none) - c·w` the pole defect.",
  ONE + "widen_core at n becomes one Schur-complement test per added window"),
'quad_photon': (A, '', None, ONE + "the photon splitting behind the threshold of the one-window test"),
'deep_iff': (A, '', None, ONE + "the threshold -1/R of the one-window test"),
'pfm_step_iff': (A, '', None, ONE + "one sign condition per added window"),
'photon_step': (A, '', None, ONE + "the photon of the enlarged span and its energy, for the next step"),
'energy_unique': (A, '', None, ONE + "the photon energy does not depend on the chosen photon"),
'pfm_restrict': (A, '', None, ONE + "photon-free positivity of an enlarged span restricts to the old span"),
'pfm_step_iff_of_neg': (S, "cites another statement by name",
  "For a negative photon energy `R < 0`, the step criterion is `δ² ≤ |R| s`.",
  ONE + "the step criterion at negative photon energy"),
'pfm_step_iff_energy': (A, '', None, ONE + "the step criterion as the new photon energy staying ≤ 0"),
'energy_mono': (A, '', None, ONE + "the photon energy does not decrease along added windows with s > 0"),
'pfMat_step_iff_of_neg': (A, '', None, ONE + "the step criterion for PFMat at negative photon energy"),
'pfMat_step_iff_energy': (A, '', None, ONE + "the step criterion for PFMat in energy form"),
'pfMat_photon_step': (S, "omits the hypotheses `s ≠ 0` and the old photon `x₀`",
  "For Schur complement `s ≠ 0`, with Galerkin representer `w` and old photon `x₀` of energy `R`, the photon of the enlarged Weil span exists and has energy `R + δ²/s`.",
  ONE + "the photon of the enlarged span and its energy, for the next step"),
'chain_iff': (S, "states it for photon-free positivity; the Lean is for any predicate `P` and reals `R`",
  "**Window by window.** For any predicate `P` and reals `R` on stages (read: photon-free positivity and the photon energy after `N` added windows): if each step satisfies the energy criterion while the energy is negative (`R N < 0 → (P (N + 1) ↔ P N ∧ R (N + 1) ≤ 0)`) and the energy never decreases, then `P N ↔ P 0` as long as `R N < 0`: positivity propagates for free while the photon energy stays below 0.",
  ONE + "photon-free positivity propagates window by window while the photon energy stays negative"),
'chain_crossing': (S, "states it for photon-free positivity (the Lean is for any predicate `P`); the widen_core sentence claims more than the Lean",
  "For any predicate `P` and reals `R` on stages (read: photon-free positivity and the photon energy along an ordering of windows), with the energy criterion at each step where `R N < 0` and `P (N + 1) → P N`: if the energy crosses from negative to positive at step `N → N + 1`, `P` (photon-free positivity) fails at every later stage `M ≥ N + 1`.",
  ONE + "photon-free positivity is lost from the step where the photon energy crosses from negative to positive"),
# ---------------- OneWindow: the photon-energy classification
'quad_two': (A, '', None, CLS + "the form on a plane"),
'nnp_of_pfm': (S, "'the pole hyperplane' is ambiguous here (it means `c·u = 0`; the sibling statements use it for `{c·u = 1}`)",
  "Photon-free positivity gives at most one negative square (`NNP`): every plane meets the pole hyperplane `c·u = 0`.",
  CLS + "photon-free positivity gives at most one negative square"),
'pfm_of_nnp_neg': (S, "'the pole hyperplane' is ambiguous here (it means `c·u = 0`); omits symmetric `A`",
  "With a photon of negative energy (symmetric `A`), at most one negative square gives photon-free positivity: the photon itself is the one negative direction, `A`-orthogonal to the pole hyperplane `c·u = 0`.",
  CLS + "the converse at negative photon energy"),
'pfm_of_nnp_zero': (A, '', None, CLS + "the converse at zero photon energy"),
'psd_of_pfm_pos': (A, '', None, CLS + "positive photon energy allows no negative square"),
'exists_null_of_no_photon': (A, '', None, CLS + "the case with no photon"),
'psd_of_pfm_no_photon': (A, '', None, CLS + "no photon allows no negative square"),
'pfm_iff_energy': (A, '', None, CLS + "the classification for a symmetric matrix"),
'pfMat_iff_energy': (S, "does not state the classification",
  "The photon-energy classification for `PFMat` on the Weil Gram matrix: for windows `φ`, `PFMat x φ` holds exactly when `A₀ = gram x φ` has at most one negative square if the pole vector is nonzero with a photon of energy `≤ 0`, and `A₀ ⪰ 0` otherwise.",
  CLS + "the classification for the Weil Gram matrix of a span"),
'widenCore_iff_energy': (A, '', None, CLS + "widen_core at n as the classification on every finite family of level-(n+1) windows"),
# ---------------- OneWindow: whole-form positivity, the margin (stability equivalence)
'posM_iff_energy': (A, '', None, STAB + "whole-form positivity of a span with negative photon energy is photon-free positivity plus the energy margin R ≤ -1/2"),
'posSpan_iff_energy': (S, "a status word and a reference to another statement",
  "Positivity of `weilForm x` on the span of windows `φ` with a photon of negative energy `R` is `PFMat x φ` together with `R ≤ -1/2`, for every negative energy: the pole term `2M₀²` pays for the photon exactly when `R ≤ -1/2`.",
  STAB + "positivity of weilForm on a span with negative photon energy as photon-free positivity plus the energy margin"),
'posM_iff_pfm_energy': (S, "claims the null photon makes the whole form unbounded below, which the Lean does not state",
  "**Whole-form positivity by photon energy.** For symmetric `A`, `A + 2ccᵀ ⪰ 0` exactly when `A` is photon-free positive on `c^⊥` and every photon of energy `≤ 0` of a nonzero `c` has energy `≤ -1/2`. A null photon (energy 0) with `c ≠ 0` is excluded.",
  STAB + "whole-form positivity of a span as photon-free positivity plus the energy margin"),
'isWindow_combo': (A, '', None, BOTH + "combinations of a span's windows are windows, so window statements apply to spans"),
'stability_iff_posSpan': (A, '', None, STAB + "StabilityHypothesis as positivity on every finite span of windows"),
'stability_iff_energy': (S, "omits the exception `c = 0` of the margin: as written it would demand energy `≤ -1/2` of spans with zero pole vector",
  "`StabilityHypothesis` is: on every finite span of level-`x` windows, `x > 1`, photon-free positivity holds and, for a nonzero pole vector, the photon energy has the margin `≤ -1/2` whenever it is `≤ 0`.",
  STAB + "StabilityHypothesis as photon-free positivity plus the energy margin on every finite span"),
'rh_iff_energy': (S, "a status word; omits the exception `c = 0` and reads the margin as if a photon always exists",
  "**RH by photon energy.** `RH.Thesis.RiemannHypothesis` holds exactly when every finite span of level-`x` windows (`x > 1`) is photon-free positive (`PFMat x φ`) and has the energy margin (`EnergyMargin`): for a nonzero pole vector, every photon energy is positive or `≤ -1/2`, never in `(-1/2, 0]`.",
  STAB + "the thesis RH as photon-free positivity plus the energy margin on every finite span"),
'mathlibRH_iff_energy': (S, "a status word; points at a sibling instead of stating the condition",
  "Mathlib's `RiemannHypothesis` by photon energy: it holds exactly when every finite span of level-`x` windows (`x > 1`) is photon-free positive (`PFMat x φ`) and has the energy margin (`EnergyMargin`): for a nonzero pole vector, every photon energy is positive or `≤ -1/2`, never in `(-1/2, 0]`.",
  STAB + "Mathlib's RH as photon-free positivity plus the energy margin on every finite span"),
'quad_rankOne': (A, '', None, STAB + "the whole Weil form of a span as the single matrix A₀ + 2ccᵀ, for the margin chain"),
'posM_iff_psd': (A, '', None, STAB + "the margin chain: whole-form positivity as positive semidefiniteness of A₀ + 2ccᵀ"),
'posM_step_iff': (A, '', None, STAB + "the margin chain: one Schur complement of A₀ + 2ccᵀ per added window, with no photon"),
'posSpan_step_iff': (A, '', None, STAB + "the margin chain for weilForm: one Schur complement of the whole Gram matrix per added window"),
'photon_whole_value': (A, '', None, STAB + "the value R(1 + 2R) of the whole form at the photon, which decides the energy margin"),
'posM_iff_pfm_photon': (A, '', None, STAB + "whole-form positivity of a span as photon-free positivity plus one vector, the photon"),
'posSpan_iff_photon_window': (A, '', None, STAB + "positivity of weilForm on a span as photon-free positivity plus its value at the photon window"),
'weilForm_photon_window': (A, '', None, STAB + "the value R(1 + 2R) of weilForm at the photon window"),
'base_level_two_iff': (S, "a status word and a reference to another statement",
  "**The base case of the margin chain, reduced to one window.** At levels `1 < x ≤ 2`, `weilForm x ≥ 0` on a span of level-`x` windows with a photon of nonzero energy is `weilForm x ≥ 0` at the photon window alone.",
  STAB + "the base case of the margin chain at levels 1 < x ≤ 2, where the photon-free base photonFree_le_two supplies the photon-free part"),
'base_level_two_iff_energy': (A, '', None, STAB + "the base case of the margin chain at levels 1 < x ≤ 2 as the energy margin of each span"),
'rankOne_agrees_on_photonFree': (A, '', None, STAB + "a rank-one change of the pole term is invisible to photon-free data"),
'pfm_add_rankOne': (A, '', None, STAB + "a rank-one change of the pole term leaves photon-free positivity unchanged"),
'not_posM_add_rankOne': (S, "says negative at `c`; the Lean says only that the whole form is not positive semidefinite",
  "For `c ≠ 0`, some `t` makes the whole form of `A + t ccᵀ` fail to be `⪰ 0` (`¬ PosM`).",
  STAB + "a rank-one change of the pole term can destroy whole-form positivity"),
'photonFree_data_blind': (S, "names statements of other projects and claims beyond the Lean",
  "**Photon-free data cannot decide the margin.** For any `A` and `c ≠ 0` there is `A'` equal to `A` on every pair of photon-free vectors, photon-free positive exactly when `A` is, with the whole form of `A'` not `⪰ 0`.",
  STAB + "whole-form positivity, and with it the energy margin, is not decided by photon-free data"),
# ---------------- OneWindow: the dilation path
'nondegOn_iff_energy': (S, "title says a flip is a zero of the photon energy, but the Lean also counts a singular `A`; namespace reference",
  "**A flip is a zero of the photon energy or a singular `A`.** For symmetric `A` with a photon `x₀` of a nonzero pole vector `c`, the form is nondegenerate on `c^⊥` exactly when `A` is nonsingular and the photon energy `c·x₀` is nonzero.",
  DIL + "the degeneracies (flips) of the dilation-path argument are the points where the path Gram matrix becomes singular or the photon energy vanishes"),
'nondegAlong_of_energyAlong': (S, "a status word; omits level-2 windows and the nonzero path pole vector",
  "For level-2 windows `ψ`, nonvanishing photon energy and a nonsingular path Gram matrix along the dilation path, with a nonzero path pole vector at every support `t ∈ [2, b]` (`EnergyAlong ψ b`), give `RH.Flips.NondegAlong ψ b`.",
  DIL + "the photon-energy condition supplies the nondegeneracy hypothesis of the dilation path"),
'pfMat_of_energy_dilation': (S, "a status word, a reference to another statement and a claim beyond the Lean; omits `n ≥ 1` and the nonzero path pole vector",
  "**`widen_core` along the flip path, by photon energy.** For `n ≥ 1` and a family of level-`(n+1)` windows whose undilated path from level 2 is continuous, photon-free positivity of `weilForm n` on the family (`PFMat n φ`) follows when, at every support `t ∈ [2, n+1]`, the path pole vector is nonzero, the path Gram matrix is nonsingular and the path photon has nonzero energy.",
  DIL + "photon-free positivity of the widen_core spans at the end of the path, with nondegeneracy read as nonvanishing photon energy"),
'rung_two_of_energy': (S, "omits the nonzero path pole vector",
  "**The `n = 2` rung.** For level-3 windows with a continuous undilated path, photon-free positivity of `weilForm 2` on the family (`PFMat 2 φ`) follows when the path pole vector, the path photon energy and the path Gram determinant do not vanish for `t ∈ [2, 3]`, the stretch over which the prime 2 enters.",
  DIL + "the n = 2 rung of widen_core, on the stretch t ∈ [2, 3]"),
# ---------------- OneWindow: the pole hyperplane and lower bounds
'exists_pole_one': (A, '', None, LIVE + "a point of the pole hyperplane {c·u = 1}, for the lower-bound criterion of widen_core"),
'pfm_of_bddBelow': (S, "omits the hypotheses `c ≠ 0` and symmetric `A`",
  "**Photon-free positivity from boundedness on the pole hyperplane.** For symmetric `A` and `c ≠ 0`: if the form is bounded below on `{c·u = 1}` (`M₀ = 1`), it is photon-free positive: a negative photon-free direction drives the form to `-∞` along the hyperplane.",
  LIVE + "the matrix step of the lower-bound criterion for widen_core"),
'posM_iff_ge_neg_two': (S, "the Weil-form sentence is not in the Lean, a matrix statement; omits symmetric `A`",
  "**Whole-form positivity is a bound on the pole hyperplane.** For symmetric `A` and `c ≠ 0`, `A + 2ccᵀ ⪰ 0` exactly when `A ≥ -2` on `{c·u = 1}`.",
  STAB + "read for the Weil Gram matrix, positivity of weilForm on a span is the bound -2 for the photon-free form weilForm - 2M₀² on the windows of the span with M₀ = 1"),
'inv_energy_le': (A, '', None, STAB + "1/R bounds the photon-free form below on the pole hyperplane {c·u = 1}, so for R < 0 the energy margin R ≤ -1/2 is that bound being ≥ -2"),
'inv_energy_attained': (S, "the minimum and margin readings need photon-free positivity, which this statement does not assume",
  "For a photon `x₀` (`A x₀ = c`) of nonzero energy `R`, the value `1/R` on `{c·u = 1}` is attained at `x₀ / R`: `c·(x₀/R) = 1` and `(x₀/R)ᵀA(x₀/R) = 1/R`.",
  STAB + "with photon-free positivity, 1/R is the minimum of the photon-free form over the pole hyperplane, and for R < 0 the energy margin R ≤ -1/2 is that minimum being ≥ -2"),
'energy_change': (A, '', None, STAB + "the exact change of the photon energy of a span between two Gram matrices, for the energy margin in the base case of the margin chain"),
'gram_two_sub': (A, '', None, STAB + "the prime-2 term of the Weil Gram matrix at level 2, for the photon energy in the base case of the margin chain"),
'energy_prime_two': (A, '', None, STAB + "the change of the photon energy of a span when the prime 2 is switched on, for the energy margin of level-2 spans in the base case of the margin chain"),
'crossAutocorr_eq_zero_of_sep': (S, "the level-3 collar sentence is an application, not the Lean",
  "If `g` vanishes outside `|w| ≤ a`, `h` outside `|w| ≤ b`, and `a + b < t`, then `crossAutocorr g h t = 0`.",
  LIVE + "for level-3 windows, the windows of the n = 2 rung, the prime-2 term only sees the collars |w| ≥ log 2 - log 3 / 2"),
'exists_window_pole_pos': (A, '', None, LIVE + "a window with nonzero pole moment, which gives a span with nonzero pole vector in the lower-bound criterion for widen_core"),
'pfMat_of_bddBelow_span': (A, '', None, LIVE + "the span step of the lower-bound criterion for widen_core"),
'photonFree_of_bddBelow': (A, '', None, LIVE + "the window step of the lower-bound criterion for widen_core"),
'widen_core_of_bddBelow': (A, '', None, LIVE + "a lower bound of weilForm n on the level-(n+1) windows with pole moment 1 supplies widen_core at n"),
'rh_iff_bddBelow': (S, "a status word and proof references",
  "**RH as a lower bound on the pole hyperplane.** `RiemannHypothesis` holds exactly when, for every `n ≥ 2`, `weilForm n` is bounded below by some constant on the level-`(n+1)` windows with pole moment 1.",
  BOTH + "the bounds give widen_core at every n ≥ 2, hence RH; conversely RH gives the bound 0 through StabilityHypothesis and weilForm_succ_eq"),
# ---------------- OneWindow: magic certificates
'weilForm_ge_of_magicP': (S, "title claims the photon depth, which this statement does not mention; cites a lemma by name",
  "**The magic constant bounds the pole term.** A magic certificate `WeilMagicP x` (`x > 1`; the Euler-completed kernel plus far cosines plus `c` times the photon kernel, pointwise `≥ 0`) gives `weilForm x g ≥ (2 − c) M₀(g)²` for every level-`x` window, photon-free or not: the photon kernel reads the pole, the far cosines read nothing.",
  STAB + "the magic constant c of a certificate at level x bounds the photon depth of every span at that level, and c ≤ 2 gives whole-form positivity there"),
'energy_le_of_magicP': (A, '', None, STAB + "the magic constant bounds the photon depth, and c ≤ 2 gives the energy margin R ≤ -1/2"),
'fullLevel_of_magicP': (S, "the clause 'any c gives photon-free positivity' is not this statement, and the energy-margin reading is not in the Lean",
  "A magic certificate with photon constant `c ≤ 2` gives whole-form positivity at level `x` (`x > 1`): `weilForm x g ≥ 0` for every level-`x` window `g`.",
  STAB + "c ≤ 2 gives positivity of weilForm x on every level-x window, which on spans with negative photon energy is photon-free positivity with the energy margin R ≤ -1/2"),
# ---------------- RungMagic
'spectral_cos_ge': (S, "cites a lemma by name",
  "A cosine at frequency `t ≥ log x` reads nothing on level-`x` windows (`x > 1`): `∫ ĝ² cos(τ t) = 0` over `τ > 0`, the endpoint `t = log x` included.",
  LIVE + "the new prime's cosine at log(n+1) sits at the endpoint of level-(n+1) windows and reads nothing"),
'spectral_cossum_ge': (A, '', None, LIVE + "the cosines of a rung certificate read nothing on level-(n+1) windows"),
'Kx_succ': (A, '', None, LIVE + "the level-(n+1) kernel is the level-n kernel minus the new prime's cosine, so a rung needs a certificate for the old kernel only"),
'weilForm_ge_of_rungMagic': (A, '', None, LIVE + "a rung certificate bounds weilForm n below by (2 − c)M₀² on level-(n+1) windows"),
'widen_core_of_rungMagic': (A, '', None, LIVE + "a rung certificate supplies widen_core at n"),
'riemannHypothesis_of_rungMagic': (S, "a status word",
  "**RH from one pointwise certificate per rung.** If every `n ≥ 2` has a rung certificate, Mathlib's `RiemannHypothesis` holds. Each certificate is a pointwise inequality for the old kernel `K_n` with cosines at frequencies `≥ log(n+1)` and the photon kernel at `log(n+1)`.",
  LIVE + "one rung certificate per n ≥ 2 supplies widen_core at every rung"),
}
JARGON = re.compile(r'NEW-door|NEW DOOR|not in ROUTES|\bLIVE\b|\bproved\b|\bproven\b|\bsealed\b|closed in [A-Z]|\bsorry\b|IN_DAG|\bCOPY\b|'
                    r'\.lean\b|\bunit \d+|20\d\d-\d\d-\d\d|auto field|no door consumes|\bOpenAI\b|\bOAI\b|\bTom\b|rh-lean')
EXTRA = re.compile(r'paper|manuscript|Connes|Consani|KappaOne|hints|amendment|\bproved|\bopen\b|closed|status|certificate status', re.I)
rows = ['unit\tnode\tverdict\tproblem\tcorrected\twords']
shorts = {}
for full in nodes:
    sh = full.split('.')[-1]
    assert sh not in shorts, sh; shorts[sh] = full
    v, prob, corr, pp = D[sh]
    def withpp(t):
        t = t.rstrip()
        if not t.endswith('.'): t += '.'
        return t + (' ' + pp.rstrip('.') + '.' if pp else '')
    if v == A:
        words = withpp(SRC[full]); corrected = ''; prob = ''
    else:
        corrected = withpp(corr); words = corrected
    for f in (prob, corrected, words):
        assert '\t' not in f and '\n' not in f
        assert '-/' not in f, (sh, f)
        m = JARGON.search(f); assert not m, (sh, m.group(0))
    m = EXTRA.search(words)
    if m: print('CHECK', sh, m.group(0))
    rows.append('\t'.join(['unit46', full, v, prob, corrected, words]))
assert set(D) == set(shorts), set(D) ^ set(shorts)
open(f'{R}/work_unit46/docstrings_u46.tsv', 'w', encoding='utf-8').write('\n'.join(rows) + '\n')
from collections import Counter
print(len(rows) - 1, Counter(D[s][0] for s in shorts))
