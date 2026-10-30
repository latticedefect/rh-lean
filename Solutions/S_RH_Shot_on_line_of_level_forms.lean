-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §8 :: RH.Shot.on_line_of_level_forms
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S08_WeilForms.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S08_WeilForms = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_on_line_of_level_forms.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['pairing', 'pairing_pos_of_limit'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_real_of_pairing_nonneg']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_real_of_pairing_nonneg
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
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
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

open ComplexConjugate

namespace RH.Shot

private noncomputable def pairing {n : ℕ} (σ : Fin n → Fin n) (a : Fin n → ℂ) : ℂ :=
  ∑ j, a j * conj (a (σ j))

/-- **Positivity transport for forms.** A limit of positive forms is positive. -/
private theorem pairing_pos_of_limit {n : ℕ} (σ : Fin n → Fin n) (Q : ℕ → (Fin n → ℂ) → ℝ)
    (hQpos : ∀ k a, 0 ≤ Q k a) (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds (pairing σ a).re))
    (a : Fin n → ℂ) : 0 ≤ (pairing σ a).re :=
  ge_of_tendsto (hconv a) (Filter.Eventually.of_forall fun k => hQpos k a)

/-- **Route 1 with forms, finite model.** If positive level forms converge to the zero-pairing form, every zero is on
the line. -/
theorem _root_.P2MW.S_RH_Shot_on_line_of_level_forms.solution {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (Q : ℕ → (Fin n → ℂ) → ℝ) (hQpos : ∀ k a, 0 ≤ Q k a)
    (hconv : ∀ a, Filter.Tendsto (fun k => Q k a) Filter.atTop (nhds (pairing σ a).re)) (j : Fin n) :
    (γ j).im = 0 :=
  RH.Shot.real_of_pairing_nonneg γ σ hσ hinv (pairing_pos_of_limit σ Q hQpos hconv) j

end RH.Shot

end
