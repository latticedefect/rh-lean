-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.Ppoly_eq
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_Ppoly_eq
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If x_j - s ≠ 0 for every j, then `Ppoly x ξ s` equals (∏_j (x_j - s)) · Σ_k ξ_k / (x_k - s). -/
@[blueprint "thm:rh-connesvs-ppoly-eq"]
theorem Ppoly_eq (x ξ : ι → ℝ) (s : ℂ) (hs : ∀ j, (x j : ℂ) - s ≠ 0) :
    Ppoly x ξ s = (∏ j, ((x j : ℂ) - s)) * ∑ k, (ξ k : ℂ) / ((x k : ℂ) - s) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_Ppoly_eq.solution

end

end RH.ConnesVS
