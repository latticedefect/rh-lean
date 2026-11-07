-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean@3fa75e06 (whole file; commit 3fa75e06, rh_of_primon_stages) :: RH.ConnectRuelle.primonZ_differentiable
-- (intake copy intake/raw/plans_2026-11-01/ruelle/PrimonStages.lean; laid out at the pin as module Plans.Nov01.Ruelle.PrimonStages = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_primonZ_differentiable
import Definitions.Def_RH_LeeYangDoors_PrimonFerromagnet
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.PrimonFerromagnet

/-- For positive `p i`, `s ↦ primonZ n J β p s` is entire. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — primonZ is entire in s. -/
@[blueprint "thm:rh-connectruelle-primonz-differentiable"]
theorem primonZ_differentiable (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) :
    Differentiable ℂ (fun s => primonZ n J β p s) := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_primonZ_differentiable.solution

end

end RH.ConnectRuelle
