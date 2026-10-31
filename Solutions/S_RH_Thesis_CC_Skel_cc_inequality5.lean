-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.cc_inequality5
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Skeleton = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Skel_cc_inequality5.solution`;
-- 3 inline helper(s) kept `private` in their source namespaces: ['window_zero_of_le', 'primeComb_eq_zero', 'weilForm_eq_archPart'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Skel_eps_form_bound', 'RH_Thesis_CC_Skel_sonin_trace_identity']; bundles: ['Def_RH_Thesis_CC_Skel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Skel
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_Skel_eps_form_bound
import Theorems.Thm_RH_Thesis_CC_Skel_sonin_trace_identity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Closure
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs

section

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

namespace RH.Thesis.CC.Skel

/-! ### Sonin functions are orthogonal to the ranges of `P_l` and `P̂_l` (so `IsSonin` is the orthogonal complement of `ran P ∨ ran P̂`
on the Schwartz class, as in CC §4 / Connes–Moscovici) -/

/-! ### Easy facts, proved -/

private lemma window_zero_of_le {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) {s : ℝ}
    (hs : Real.log x / 2 ≤ |s|) : g s = 0 := by
  set a := Real.log x / 2 with ha
  have hcl : IsClosed {w | g w = 0} := isClosed_eq hg.smooth.continuous continuous_const
  have hsub : Set.Ioi a ⊆ {w | g w = 0} := fun w hw => by
    apply hg.support
    have : a < w := hw
    rw [abs_of_pos (by have := Real.log_pos hx; linarith)]; exact this
  have hcl' := closure_minimal hsub hcl
  rw [closure_Ioi] at hcl'
  have hga : g a = 0 := hcl' (Set.mem_Ici.mpr le_rfl)
  rcases lt_or_eq_of_le hs with h | h
  · exact hg.support s h
  · rcases abs_choice s with e | e
    · rw [e] at h; rw [← h]; exact hga
    · rw [e] at h
      have : s = -a := by linarith
      rw [this, hg.even]; exact hga

/-- `primeComb x g = 0` for every `x ≤ 2` (strictly below `2` there is no prime power `≤ x`; at `x = 2`
the term `Λ(2) 2^{-1/2} A_g(log 2)` has `A_g(log 2) = 0` because the supports of `g` and `g(· + log 2)`
only touch at one point). -/
private lemma primeComb_eq_zero {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) {g : ℝ → ℝ} (hg : IsWindow x g) :
    primeComb x g = 0 := by
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · have hf : ⌊x⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; norm_num; constructor <;> linarith
    simp [primeComb, hf, ArithmeticFunction.vonMangoldt_apply_one]
  · subst heq
    have hf : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    have hA : autocorr g (Real.log 2) = 0 := by
      unfold autocorr
      have : (fun w => g w * g (w + Real.log 2)) = fun _ => 0 := by
        funext w
        by_cases hw : Real.log 2 / 2 ≤ |w|
        · rw [window_zero_of_le hx hg hw, zero_mul]
        · rw [not_le] at hw
          have h1 : -(Real.log 2 / 2) < w := by linarith [neg_abs_le w]
          have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          have h2 : Real.log 2 / 2 ≤ |w + Real.log 2| := by
            rw [abs_of_pos (by linarith)]; linarith
          rw [window_zero_of_le hx hg h2, mul_zero]
      rw [this]; simp
    simp [primeComb, Finset.sum_Icc_succ_top, ArithmeticFunction.vonMangoldt_apply_one, hA]

/-- On photon-free windows with `x ≤ 2`, `weilForm` is exactly the archimedean integral. -/
private lemma weilForm_eq_archPart {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) : weilForm x g = archPart g := by
  unfold weilForm archPart
  rw [hM, primeComb_eq_zero hx hx2 hg]
  ring

/-! ### The named, un-proved statements -/

/-! ### CC Theorem 1 (translated), proved from the named statements -/

/-- **CC inequality (5), translated**: `weilForm x g ≥ Tr(ϑ(g) S ϑ(g)*) − 17 ĝ(0)²` on photon-free windows, `x ≤ 2`.
Proved from the two open statements `sonin_trace_identity` (N1) and `eps_form_bound` (N2). -/
theorem _root_.P2MW.S_RH_Thesis_CC_Skel_cc_inequality5.solution : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (sonTr g).toReal - 17 * (∫ w, g w) ^ 2 ≤ weilForm x g := by
  obtain ⟨ε, hε, hε', hid⟩ := RH.Thesis.CC.Skel.sonin_trace_identity
  intro x hx hx2 g hg hM
  have h1 := (hid x hx hx2 g hg hM).2
  have h2 := RH.Thesis.CC.Skel.eps_form_bound ε hε hε' hid x hx hx2 g hg hM
  rw [weilForm_eq_archPart hx hx2 hg hM]
  linarith

end RH.Thesis.CC.Skel

end
