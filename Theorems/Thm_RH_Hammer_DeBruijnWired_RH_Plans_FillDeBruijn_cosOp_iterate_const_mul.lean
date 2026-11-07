-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.cosOp_iterate_const_mul
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_cosOp_iterate_const_mul
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open MeasureTheory Set Filter Topology
open RH.Thesis.Xi

/-- The `N`-fold `cosOp a` commutes with multiplication by a constant `kappa`. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — Part 4 assembly: polynomial case → H at t₀=0 (Hurwitz) -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-filldebruijn-cosop-iterate-const-mul"]
theorem cosOp_iterate_const_mul (a : ℝ) (κ : ℂ) (g : ℂ → ℂ) (N : ℕ) :
    (cosOp a)^[N] (fun w => κ * g w) = fun z => κ * (cosOp a)^[N] g z := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillDeBruijn_cosOp_iterate_const_mul.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn
