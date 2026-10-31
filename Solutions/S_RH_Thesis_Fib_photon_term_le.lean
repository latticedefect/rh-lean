-- GENERATED from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.photon_term_le
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenLadder = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Fib_photon_term_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Fib_moment_bounds']; bundles: ['Def_RH_Thesis_Fib_Moment'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit13.json (gen.py --units unit13).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Fib_moment_bounds
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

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

/-- **The golden photon term on nonnegative windows.** -/
theorem _root_.P2MW.S_RH_Thesis_Fib_photon_term_le.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w) :
    moment 1 g ^ 2 - Real.goldenRatio * moment Real.goldenRatio g ^ 2
      ≤ (Real.cosh (Real.log x / 2 / 2) ^ 2 - Real.goldenRatio) * (∫ w, g w) ^ 2 := by
  have hφ := Real.goldenRatio_pos
  obtain ⟨l1, u1⟩ := RH.Thesis.Fib.moment_bounds hg hpos (c := 1) zero_le_one
  obtain ⟨lφ, _⟩ := RH.Thesis.Fib.moment_bounds hg hpos (c := Real.goldenRatio) hφ.le
  have hI : 0 ≤ ∫ w, g w := integral_nonneg hpos
  simp only [one_mul] at u1
  have hm1 : 0 ≤ moment 1 g := le_trans hI l1
  have hsq1 : moment 1 g ^ 2 ≤ (Real.cosh (Real.log x / 2 / 2) * ∫ w, g w) ^ 2 :=
    pow_le_pow_left₀ hm1 u1 2
  have hsqφ : (∫ w, g w) ^ 2 ≤ moment Real.goldenRatio g ^ 2 := pow_le_pow_left₀ hI lφ 2
  nlinarith [mul_le_mul_of_nonneg_left hsqφ hφ.le]

end RH.Thesis.Fib

end
