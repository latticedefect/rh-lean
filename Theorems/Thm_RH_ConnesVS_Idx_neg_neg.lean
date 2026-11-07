-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.Idx.neg_neg
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_Idx_neg_neg
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Negation on the index type `Idx N` is an involution: `i.neg.neg = i`. -/
@[blueprint "thm:rh-connesvs-idx-neg-neg"]
theorem Idx.neg_neg {N : ℕ} (i : Idx N) : i.neg.neg = i := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_Idx_neg_neg.solution

end

end RH.ConnesVS
