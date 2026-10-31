-- GENERATED from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.photonFree_of_golden_induction
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenLadder = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Fib_photonFree_of_golden_induction.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Fib_pfLevel_mono']; bundles: ['Def_RH_Thesis_Fib_PFLevel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit13.json (gen.py --units unit13).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Fib_PFLevel
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Fib_pfLevel_mono
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.Basic
import Mathlib.Order.MinMax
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

open RH.Thesis RH.Thesis.PhotonFree MeasureTheory Filter

namespace RH.Thesis.Fib

/-- **The golden induction.** -/
theorem _root_.P2MW.S_RH_Thesis_Fib_photonFree_of_golden_induction.solution {x₀ : ℝ} (hx₀ : 1 < x₀) (hbase : PFLevel x₀)
    (hstep : ∀ x : ℝ, x₀ ≤ x → PFLevel x → PFLevel (x ^ Real.goldenRatio)) :
    PhotonFreePositivity := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  let lev : ℕ → ℝ := fun n => x₀ ^ (Real.goldenRatio ^ n)
  have hlev_ge : ∀ n, x₀ ≤ lev n := fun n =>
    Real.self_le_rpow_of_one_le hx₀.le (one_le_pow₀ hφ.le)
  have hlev : ∀ n, PFLevel (lev n) := by
    intro n
    induction n with
    | zero => simpa [lev] using hbase
    | succ n ih =>
      have := hstep (lev n) (hlev_ge n) ih
      simp only [lev] at this ⊢
      rw [← Real.rpow_mul (by linarith), ← pow_succ] at this
      exact this
  have hunb : ∀ y : ℝ, ∃ n, y ≤ lev n := by
    intro y
    have hl : 0 < Real.log x₀ := Real.log_pos hx₀
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log (max y 1) / Real.log x₀) hφ
    refine ⟨n, ?_⟩
    have h1 : Real.log (max y 1) ≤ Real.goldenRatio ^ n * Real.log x₀ := by
      rw [div_lt_iff₀ hl] at hn; linarith
    have h2 : max y 1 ≤ lev n := by
      simp only [lev]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < max y 1), Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by linarith)
    exact le_trans (le_max_left _ _) h2
  intro x hx g hg hM
  obtain ⟨n, hn⟩ := hunb x
  exact RH.Thesis.Fib.pfLevel_mono hx hn (hlev n) g hg hM

end RH.Thesis.Fib

end
