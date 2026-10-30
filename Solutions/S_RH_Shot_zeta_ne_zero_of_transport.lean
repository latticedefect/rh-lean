-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §7 :: RH.Shot.zeta_ne_zero_of_transport
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S07_Transport.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S07_Transport = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_zeta_ne_zero_of_transport.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_transport', 'RH_Shot_zeta_ne_zero_of_HSP']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_transport
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_HSP
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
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
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

section

open scoped InnerProductSpace

namespace RH.Shot

/-- **Route 1 closes the leaf, given the limit realises the zeros.** Level operators: self-adjoint, `≥ 1/4` (the graph's
RH at each level), converging in norm; if the limit has every zero of ζ right of the line as an eigenvalue `ρ(1 − ρ)`,
then `riemannZeta s ≠ 0` for `Re s > 1/2`. -/
theorem _root_.P2MW.S_RH_Shot_zeta_ne_zero_of_transport.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → ∃ v : E, v ≠ 0 ∧ Alim v = (s * (1 - s)) • v)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  let ⟨hA, hP⟩ := RH.Shot.transport A Alim hlim hsa hpos
  RH.Shot.zeta_ne_zero_of_HSP Alim hA hP hspec s hs

end RH.Shot

end
