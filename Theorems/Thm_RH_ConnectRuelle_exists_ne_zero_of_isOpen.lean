-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.exists_ne_zero_of_isOpen
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_exists_ne_zero_of_isOpen
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology

/-- A non-identically-zero entire function is nonzero somewhere on every nonempty open set. -/
@[blueprint "thm:rh-connectruelle-exists-ne-zero-of-isopen"]
theorem exists_ne_zero_of_isOpen {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∃ w, F w ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hU0 : U.Nonempty) : ∃ z ∈ U, F z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_exists_ne_zero_of_isOpen.solution

end

end RH.ConnectRuelle
