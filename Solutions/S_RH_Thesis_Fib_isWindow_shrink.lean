-- GENERATED from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.isWindow_shrink
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenLadder = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Fib_isWindow_shrink.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit13.json (gen.py --units unit13).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic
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

section

/-!

On the frozen `Def_RH_Thesis_WeilForm` / `Def_RH_Thesis_PhotonFree`, checked through the Lean LSP at the pin (pure trio):
* `zeta_ne_zero_of_golden_induction`: photon-free positivity at a base `x₀ > 1` plus the golden step
  `PFLevel x → PFLevel (x^φ)` give the leaf (the ladder `x₀^(φⁿ)` is unbounded; positivity carries down).
* `isWindow_shrink`, `moment_shrink` (`M_c(g(φ·)) = φ⁻¹ M_{c/φ}(g)`), `doubly_golden_not_closed`,
  `golden_orbit_of_closed`: a photon condition closed under the step contains the whole orbit `φ^{-k}`.
* `autocorr_dilate`, `primeComb_dilate`, `poleMoment_dilate` and `golden_step_of_comb`: positivity of `h` at level `x`
  and the comb comparison `M₁² − φM_φ² + (1/2π)(∫ĥ²k − ∫ĥ²k(·/φ)) ≤ combAt 1 x h − combAt φ (x^φ) h` give positivity
  of `h(·/φ)` at level `x^φ`.
* `moment_eq_cosh`, `moment_bounds`, `photon_term_le`: on nonnegative windows `M₁² − φM_φ² ≤ (cosh²(log x/4) − φ)(∫g)²`.
* `autocorr_bounds`, `combAt_bounds`: `0 ≤ A_g ≤ M∫g`, `0 ≤ combAt ≤ M (∫g) S(y)` for `0 ≤ g ≤ M`.
Intake (not built).
-/

open RH.Thesis MeasureTheory Filter

namespace RH.Thesis.Fib

/-- Shrinking a level-`x^φ` window by `φ` gives a level-`x` window. -/
lemma _root_.P2MW.S_RH_Thesis_Fib_isWindow_shrink.solution {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow (x ^ Real.goldenRatio) g) :
    IsWindow x (fun w => g (Real.goldenRatio * w)) where
  smooth := hg.smooth.comp (contDiff_const.mul contDiff_id)
  even := fun w => by simp only [mul_neg, hg.even]
  support := fun w hw => by
    apply hg.support
    rw [Real.log_rpow (by linarith), abs_mul, abs_of_pos Real.goldenRatio_pos]
    have := Real.goldenRatio_pos
    nlinarith

end RH.Thesis.Fib

end
