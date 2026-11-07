-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.deBruijnTransfer_filled
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_deBruijnTransfer_filled
import Definitions.Def_RH_Jensen_DeBruijnWired
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open Polynomial Complex
open RH.Thesis.Polya

/-- If `0 <= delta` and every zero of `H 0` has `|Im z| <= delta` (`StripAt 0 delta`), then `RealRooted t` for every `t >= delta^2/2`. Proof path: RH.Thesis.Polya.rh_of_realRooted_near_zero [hyp: ∀ ε>0, ∃ t, 0≤t<ε ∧ RealRooted t] (sealed door; this file builds the de Bruijn flow side: RealRooted for t ≥ (θ-½)²/2, never for t→0 which is RH-equivalent) — WIRING: DeBruijnStrip hypothesis discharged at t₀=0: StripAt 0 δ ⇒ RealRooted t for t ≥ δ²/2 -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-debruijntransfer-filled"]
theorem deBruijnTransfer_filled (δ : ℝ) (hδ : 0 ≤ δ) (hS : StripAt 0 δ) :
    ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_deBruijnTransfer_filled.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
