-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.H_zero_eq_zero_iff
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_H_zero_eq_zero_iff
import Definitions.Def_RH_Thesis_Polya
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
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

/-- $H_0(z)=0$ iff $\tfrac12+iz$ is a nontrivial zero of $\zeta$. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — zeros of H 0 are the nontrivial zeros 1/2+iz of ζ -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-h-zero-eq-zero-iff"]
theorem H_zero_eq_zero_iff (z : ℂ) :
    RH.Thesis.Polya.H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + I * z) := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_H_zero_eq_zero_iff.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
