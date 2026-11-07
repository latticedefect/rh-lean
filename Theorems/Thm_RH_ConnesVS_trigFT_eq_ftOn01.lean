-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.trigFT_eq_ftOn01
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_trigFT_eq_ftOn01
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Filter Topology

/-- `trigFT k ξ z = ftOn01 (trigPoly k ξ) z`. -/
@[blueprint "thm:rh-connesvs-trigft-eq-fton01"]
theorem trigFT_eq_ftOn01 (k : ι → ℤ) (ξ : ι → ℝ) (z : ℂ) :
    trigFT k ξ z = ftOn01 (trigPoly k ξ) z := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_trigFT_eq_ftOn01.solution

end

end RH.ConnesVS
