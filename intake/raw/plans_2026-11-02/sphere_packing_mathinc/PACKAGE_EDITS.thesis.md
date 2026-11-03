# PACKAGE_EDITS.md — the vendored-package edit log

The `SpherePacking/` tree is the math.inc Sphere-Packing-Lean corpus,
vendored pristine (828 files, zero patches at creation, 2026-07-03).
**The standing rule: minimum change.** Our chain imports the package; it
does not modify it. The only sanctioned edit class is the 🔒 visibility
edit — a declaration proved upstream but module-private (bare `lemma`
under the module system) may be made importable by a one-line change
(`lemma` → `public lemma`; defs needing transparency get
`@[expose] public def`). One edit, one build, one line here.

Known 🔒 candidates (from the whole-file reading arc; edit only when
first needed — see PROOF_SKETCH.md "The 🔒 list"):
`negDE₂_pos`, `L₁₀_SerreDer`, `SerreDer_22_L₁₀_SerreDer`,
`SerreDer_22_L₁₀_form` (ModularForms/FG/Positivity.lean) ·
`DivDiscBound_pos` (MagicFunction/PolyFourierCoeffBound.lean) ·
`term_eq_zero_of_tsum_eq_zero_of_nonpos`
(CohnElkies/EqualityCaseVanishing.lean).

## The log (additive; date · file · line · edit · reason · build)

- 2026-07-03 · `SpherePacking/ModularForms/TSumDerivWithin.lean:64` ·
  `private theorem hasDerivAt_tsum_fun_core` → `public theorem` ·
  needed by `RiemannHypothesis/ArchKernel` (#64: termwise
  differentiation of the digamma series — the deriv-of-tsum core) ·
  build: module green 6.8s; downstream importers
  (SummableLemmas.Basic/Cotangent/IntPNat) green.

- 2026-07-03 · `SpherePacking/ModularForms/FG/Positivity.lean:365` ·
  `lemma negDE₂_pos` → `public lemma` ·
  PROOF_SKETCH 🔒 list — pre-sanctioned ·
  build: module green 11s; probe (`#check @negDE₂_pos`) elaborates.

- 2026-07-03 · `SpherePacking/ModularForms/FG/Positivity.lean:670` ·
  `lemma L₁₀_SerreDer` → `public lemma` ·
  PROOF_SKETCH 🔒 list — pre-sanctioned ·
  build: module green 12s; probe (`#check @L₁₀_SerreDer`) elaborates.

- 2026-07-03 · `SpherePacking/ModularForms/FG/Positivity.lean:673` ·
  `lemma SerreDer_22_L₁₀_SerreDer` → `public lemma` ·
  PROOF_SKETCH 🔒 list — pre-sanctioned ·
  build: module green 11s; probe (`#check @SerreDer_22_L₁₀_SerreDer`) elaborates.

- 2026-07-03 · `SpherePacking/ModularForms/FG/Positivity.lean:693` ·
  `private lemma SerreDer_22_L₁₀_form` → `public lemma` ·
  PROOF_SKETCH 🔒 list — pre-sanctioned ·
  build: module green 11s; probe (`#check @SerreDer_22_L₁₀_form`) elaborates.

- 2026-07-03 · `SpherePacking/MagicFunction/PolyFourierCoeffBound.lean:389` ·
  `theorem DivDiscBound_pos` → `public theorem` ·
  PROOF_SKETCH 🔒 list — pre-sanctioned ·
  build: module green 10s; probe (`#check @MagicFunction.PolyFourierCoeffBound.DivDiscBound_pos`,
  namespaced — the only one of the six under a `namespace`) elaborates.

- 2026-07-03 · `SpherePacking/CohnElkies/EqualityCaseVanishing.lean:26` ·
  `lemma term_eq_zero_of_tsum_eq_zero_of_nonpos` → `public lemma` ·
  PROOF_SKETCH 🔒 list — pre-sanctioned ·
  build: module green 7.6s; probe
  (`#check @SpherePacking.CohnElkies.term_eq_zero_of_tsum_eq_zero_of_nonpos`) elaborates.
8. `SpherePacking/ModularForms/FG/Inequalities.lean:26` — `private lemma hasDerivAt_resToImagAxis_re` → `public lemma` (2026-07-04; the axis-derivative transport the ratio method runs on; needed by the payment socket's FG-method transpose).
9. `SpherePacking/ModularForms/FG/Inequalities.lean:88` — `private lemma FmodG_strictAnti_aux` → `public lemma` (2026-07-04; the full-Ioi(0) monotonicity engine behind FG_inequality_2 — the payment recipe's monotone-ratio core).
10. `SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/FischerDecompositionFixed.lean:47` — `private lemma laplacianPk_adjoint_eq_mulR2Pk` → `public lemma`, plus its `import Mathlib.Analysis.InnerProductSpace.Adjoint` → `public import` (2026-07-04; the Fischer adjointness fact ∂ ⊣ r²· — the metric-design principle's one-line statement, the mountain's sector-split model).
