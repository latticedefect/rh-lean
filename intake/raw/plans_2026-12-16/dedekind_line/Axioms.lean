import Vendor.Whole.Dec16.DedekindLine.DedekindLine

/-! Axiom check for `Vendor/Whole/Dec16/DedekindLine/DedekindLine.lean` (`RH.DedekindLine`). Expected on every line:
`[propext, Classical.choice, Quot.sound]`. The last block checks that the statements are about Mathlib's
`NumberField.dedekindZeta` and that OpenAI's continuation is about the same constant. -/

#print axioms RH.DedekindLine.re_log_comb_nonneg
#print axioms RH.DedekindLine.norm_factor_comb_le_one
#print axioms RH.DedekindLine.norm_euler_comb_le_one
#print axioms RH.DedekindLine.two_le_absNorm
#print axioms RH.DedekindLine.dedekindZeta_ne_zero_of_one_lt_re
#print axioms RH.DedekindLine.one_lt_re_one_add
#print axioms RH.DedekindLine.norm_dedekindZeta_product_ge_one
#print axioms RH.DedekindLine.eq_div_of_eq
#print axioms RH.DedekindLine.eq_residue
#print axioms RH.DedekindLine.one_ne_zero_of_eq
#print axioms RH.DedekindLine.ne_zero_of_re_eq_one
#print axioms RH.DedekindLine.ne_zero_of_one_le_re
#print axioms RH.DedekindLine.dedekindZeta_eq_zero_of_re_le_one
#print axioms RH.DedekindLine.continuation_ne_zero_of_one_le_re
#print axioms RH.DedekindLine.exists_continuation
#print axioms RH.DedekindLine.isDedekindZeta_ne_zero_of_one_le_re
#print axioms RH.DedekindLine.alpoge_erh
#print axioms RH.DedekindLine.erh_bridge_copy
#print axioms RH.DedekindLine.cm_form_all
#print axioms RH.DedekindLine.totallyReal_form
#print axioms RH.DedekindLine.cm_form
#print axioms RH.DedekindLine.verified_of

-- The inputs from the OpenAI port.
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms OAI.NumberTheory.Transcendence.Artin.Dedekind.excise_tendsto

-- The ζ_K of every statement is Mathlib's `NumberField.dedekindZeta`.
#check @RH.DedekindLine.ne_zero_of_one_le_re
#check @RH.DedekindLine.continuation_ne_zero_of_one_le_re
#check @RH.DedekindLine.dedekindZeta_eq_zero_of_re_le_one
#check @RH.DedekindLine.norm_dedekindZeta_product_ge_one
#check @RH.DedekindLine.ne_zero_of_re_eq_one
#check @RH.DedekindLine.eq_residue
#check @RH.DedekindLine.alpoge_erh
#check @RH.DedekindLine.verified_of
#check @OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#check @OAI.NumberTheory.Transcendence.Artin.Dedekind.excise_tendsto
#print Alpoge.ExtendedRiemannHypothesis.Statement
example : Alpoge.ExtendedRiemannHypothesis.Statement = ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * _root_.NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) := rfl
example : ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * _root_.NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
