-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.ising167_centered_zeros_real
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_ising167_centered_zeros_real
import Definitions.Def_RH_LeeYangDoors_Ising167
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Thesis.Ramanujan167 Matrix

/-- For `β, σ > 0` and `c ≠ 0`, every zero `t` of the centered Lee-Yang approximant `wZ 15 Jmass β σ (fun _ => 1) c` is real. Proof path: rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — the level-167 centered approximant has only real zeros. -/
@[blueprint "thm:rh-connectruelle-ising167-centered-zeros-real"]
theorem ising167_centered_zeros_real (β σ : ℝ) (hβ : 0 < β) (hσ : 0 < σ) (c : ℂ) (hc : c ≠ 0) (t : ℂ)
    (h : wZ 15 Jmass β σ (fun _ => 1) c t = 0) : t.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_ising167_centered_zeros_real.solution

end

end RH.ConnectRuelle
