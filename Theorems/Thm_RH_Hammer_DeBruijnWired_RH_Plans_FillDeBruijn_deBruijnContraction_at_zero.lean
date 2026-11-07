-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.deBruijnContraction_at_zero
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_deBruijnContraction_at_zero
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
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- From a strip of width $\delta$ at $t=0$, for every $t\ge0$ the zeros of $H_t$ lie in the strip of radius $\sqrt{\delta^2-2t}$. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — UNCONDITIONAL strip contraction at t₀=0: δ ↦ √(δ²-2t) -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-debruijncontraction-at-zero"]
theorem deBruijnContraction_at_zero : ∀ δ : ℝ, 0 ≤ δ → StripAt 0 δ → ∀ t : ℝ, 0 ≤ t →
    StripAt t (Real.sqrt (δ ^ 2 - 2 * (t - 0))) := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_deBruijnContraction_at_zero.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
