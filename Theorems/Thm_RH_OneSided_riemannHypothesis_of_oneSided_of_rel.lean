-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.riemannHypothesis_of_oneSided_of_rel
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_riemannHypothesis_of_oneSided_of_rel
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- **A one-sided bound for one sign gives RH**, for a reader of order `k` whose Mellin relation holds: if for one sign
`σ` and every `ε > 0` there are `C, X0` with `σ · errK k x ≤ C · x^(k + ½ + ε)` for all `x ≥ X0`, then RH.
Proof path: the Riesz-smoothed form of Seth Schultz's V305 premise (one fixed sign suffices). -/
@[blueprint "thm:rh-onesided-riemannhypothesis-of-onesided-of-rel"]
theorem riemannHypothesis_of_oneSided_of_rel (k : ℕ)
    (hrel : ∀ s : ℂ, (3 : ℝ) < s.re →
      Dk k s * zetaReg s * tailMellin (reader k) s = -deriv zetaReg s - zetaSing s * zetaReg s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * errK k x ≤ C * x ^ ((k : ℝ) + 1 / 2 + ε)) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_OneSided_riemannHypothesis_of_oneSided_of_rel.solution

end

end RH.OneSided
