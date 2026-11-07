-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.trigFT_ne_zero
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_trigFT_ne_zero
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If all roots of Ppoly (k_i) ξ are real, then trigFT k ξ has no zero off the real axis. -/
@[blueprint "thm:rh-connesvs-trigft-ne-zero"]
theorem trigFT_ne_zero (k : ι → ℤ) (ξ : ι → ℝ)
    (hroots : ∀ s : ℂ, Ppoly (fun i => (k i : ℝ)) ξ s = 0 → s.im = 0)
    (z : ℂ) (hz : z.im ≠ 0) : trigFT k ξ z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_trigFT_ne_zero.solution

end

end RH.ConnesVS
