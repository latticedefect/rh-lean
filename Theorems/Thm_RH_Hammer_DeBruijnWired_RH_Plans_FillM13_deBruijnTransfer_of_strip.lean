-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.deBruijnTransfer_of_strip
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_deBruijnTransfer_of_strip
import Definitions.Def_RH_Jensen_DeBruijnWired
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- Assuming `DeBruijnStrip` and `0 <= delta`: if every zero of `H 0` has `|Im z| <= delta` (`StripAt 0 delta`), then `RealRooted t` for every `t >= delta^2/2`. Proof path: rh_of_realRooted_near_zero (real-rootedness of H t at times t ≥ 0 arbitrarily close to 0 implies RH) — the strip condition StripAt, the named statements DeBruijnStrip and DeBruijnContraction, and monotonicity of real-rootedness along the flow. -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-debruijntransfer-of-strip"]
theorem deBruijnTransfer_of_strip (hDB : DeBruijnStrip) {δ : ℝ} (hδ : 0 ≤ δ) :
    StripAt 0 δ → ∀ t : ℝ, δ ^ 2 / 2 ≤ t → RealRooted t := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_deBruijnTransfer_of_strip.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
