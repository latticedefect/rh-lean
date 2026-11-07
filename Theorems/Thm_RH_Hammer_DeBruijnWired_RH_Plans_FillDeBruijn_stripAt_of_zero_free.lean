-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.stripAt_of_zero_free
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_stripAt_of_zero_free
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- A zero-free half-plane `Re s > theta` (`theta >= 1/2`) gives, for every `t >= 0`, `StripAt t (sqrt ((theta - 1/2)^2 - 2t))`. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — strip contraction along the flow from a zero-free half-plane -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-stripat-of-zero-free"]
theorem stripAt_of_zero_free {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hzf : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : StripAt t (Real.sqrt ((θ - 1 / 2) ^ 2 - 2 * t)) := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_stripAt_of_zero_free.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
