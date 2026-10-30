-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §3 :: RH.Shot.zeta_ne_zero_of_hilbertPolya
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S03_Operator.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S03_Operator = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_zeta_ne_zero_of_hilbertPolya.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_eigenvalue_im_eq_zero', 'RH_Shot_zeta_ne_zero_of_selfAdjoint']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_eigenvalue_im_eq_zero
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_selfAdjoint
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

section

namespace RH.Shot

open scoped InnerProductSpace

/-- **Hilbert–Pólya, with an operator.** If some self-adjoint operator `A` has, for every zero `ρ` of `ζ` right of the
line, an eigenvector with eigenvalue `ρ(1 − ρ)`, then `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem _root_.P2MW.S_RH_Shot_zeta_ne_zero_of_hilbertPolya.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ A v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  RH.Shot.zeta_ne_zero_of_selfAdjoint (fun s hz hs' => by
    obtain ⟨v, hv, hAv⟩ := hspec s hz hs'
    exact RH.Shot.eigenvalue_im_eq_zero A hA hv hAv) s hs

end RH.Shot

end
