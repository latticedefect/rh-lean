-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.isingZ_zero
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_isingZ_zero
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For $n=0$ the Ising partition function equals $1$. -/
@[blueprint "thm:rh-ruelle-nspinfull-isingz-zero"]
lemma isingZ_zero (J : Fin 0 → Fin 0 → ℝ) (β : ℝ) (z : Fin 0 → ℂ) :
    isingZ 0 J β z = 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_isingZ_zero.solution

end

end RH.Ruelle.NSpinFull
