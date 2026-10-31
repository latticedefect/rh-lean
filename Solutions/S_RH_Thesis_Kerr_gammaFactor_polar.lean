-- GENERATED from intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean@fbd7fb5 (namespace RH.Thesis.Kerr) :: RH.Thesis.Kerr.gammaFactor_polar
-- (intake copy intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.KerrThroat = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Kerr_gammaFactor_polar.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Kerr'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Kerr
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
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

Tom (2026-07-01, thesis `sage/57_myers_perry_oblate_prolate_wick.sage`): the Kerr cell's angular operator is
oblate spheroidal; Connes's prolate operator (CCM 2024, on `L²(|Γ(¼ + is/2)|² ds)`, the throat measure) is its Wick
rotation `c² → −c²`. Here the archimedean factor under all of it, `Γ(¼ + iτ/2)`, is tied to the repository's own
`RH.Thesis.archKernel` (the frozen `Def_RH_Thesis_WeilForm`):
* `gammaFactor_polar`: `Γ(¼ + iτ/2) = √(throat τ) · e^{i(θ(τ) + (τ/2) log π)}` (modulus = throat, phase = θ);
* `rsTheta_hasDerivAt`: `θ'(τ) = archKernel τ / 2` (off the branch cut of `arg`), so the archimedean term of
  `weilForm` is `(2/π)∫₀^∞ ĝ² θ'`, the throat factor's phase velocity.
Ported from `intake/raw/openai_bridge/lean/OAI/Bridge/ArchimedeanJoin.lean` onto the frozen definitions; checked
through the Lean LSP (`lean_run_code`) at the pin: both `[propext, Classical.choice, Quot.sound]`. Not built (intake).
-/

open Complex

namespace RH.Thesis.Kerr

/-- **Modulus and phase of the throat's Γ-factor**: `Γ(¼ + it/2) = √(throat t) · e^{i(θ(t) + (t/2) log π)}`. -/
theorem _root_.P2MW.S_RH_Thesis_Kerr_gammaFactor_polar.solution (t : ℝ) :
    gammaFactor t = (Real.sqrt (throat t) : ℂ) *
      Complex.exp (((rsTheta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by
  have hsq : Real.sqrt (throat t) = ‖gammaFactor t‖ := by
    rw [throat, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have harg : rsTheta t + t / 2 * Real.log Real.pi = Complex.arg (gammaFactor t) := by
    unfold rsTheta; ring
  rw [hsq, harg]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

end RH.Thesis.Kerr

end
