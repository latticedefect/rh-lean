-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.norm_wFug
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_norm_wFug
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology

/-- The fugacity `wFug σ ω t i = exp(I σ ω_i t)` has norm `exp(-(σ * ω i * t.im))`. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — |e^{i sigma w t}| = exp(-sigma w Im t). -/
@[blueprint "thm:rh-connectruelle-norm-wfug"]
theorem norm_wFug {n : ℕ} (σ : ℝ) (ω : Fin n → ℝ) (t : ℂ) (i : Fin n) :
    ‖wFug σ ω t i‖ = Real.exp (-(σ * ω i * t.im)) := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_norm_wFug.solution

end

end RH.ConnectRuelle
