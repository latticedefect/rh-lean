-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean@a3f53b2a (whole file; commit a3f53b2a, the de Bruijn-Newman flow side: FillM13 and FillDeBruijn wired together) :: RH.Plans.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_nonneg
-- (intake copy intake/raw/plans_2026-11-05/hammer/DeBruijnWired.lean; laid out at the pin as module Plans.Nov05.DeBruijnWired = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_nonneg
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.DeBruijnWired.RH.Plans.FillM13

section
open Complex MeasureTheory Set Pointwise
open RH.Thesis.Polya
open RH.Thesis.Xi (xi)

/-- `LambdaT`, the infimum of `{t | RealRooted t}`, is nonnegative. Proof path: RH.P2M.DeBruijnNewman.debruijn_newman_constant_nonneg (sealed Λ ≥ 0; not a door) / Polya door — Λ_T ≥ 0 (from sealed P2M debruijn_newman_constant_nonneg) -/
@[blueprint "thm:rh-hammer-debruijnwired-rh-plans-fillm13-lambdat-nonneg"]
theorem lambdaT_nonneg : 0 ≤ LambdaT := by p2m_exact_reverting @P2MW.S_RH_Hammer_DeBruijnWired_RH_Plans_FillM13_lambdaT_nonneg.solution

end

end RH.Hammer.DeBruijnWired.RH.Plans.FillM13
