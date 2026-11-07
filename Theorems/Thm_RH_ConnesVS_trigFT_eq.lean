-- GENERATED statement from intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean@be11bbea (whole file; commit be11bbea, Connes-van Suijlekom: the full file (Finite.lean is a strict subset, skipped)) :: ConnesVS.trigFT_eq
-- (intake copy intake/raw/plans_2026-10-31/connes_vansuijlekom/Full.lean; laid out at the pin as module Plans.Oct31.ConnesVSFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnesVS_trigFT_eq
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnesVS

section
open Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Complex in
/-- For `z` with nonzero imaginary part, `trigFT k ξ z` equals Σ_i ξ_i (exp(-I z) - 1) / (I (2π k_i - z)). -/
@[blueprint "thm:rh-connesvs-trigft-eq"]
theorem trigFT_eq (k : ι → ℤ) (ξ : ι → ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    trigFT k ξ z = ∑ i, (ξ i : ℂ) *
      ((Complex.exp (-(Complex.I * z)) - 1) / (Complex.I * (2 * Real.pi * (k i : ℂ) - z))) := by p2m_exact_reverting @P2MW.S_RH_ConnesVS_trigFT_eq.solution

end

end RH.ConnesVS
