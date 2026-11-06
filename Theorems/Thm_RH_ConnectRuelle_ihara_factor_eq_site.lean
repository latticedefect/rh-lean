-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.ihara_factor_eq_site
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_ihara_factor_eq_site
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex Matrix

/-- `2u² - lam u + 1 = 1 - (lam/√2)(√2 u) + (√2 u)²`. -/
@[blueprint "thm:rh-connectruelle-ihara-factor-eq-site"]
theorem ihara_factor_eq_site (lam : ℝ) (u : ℂ) :
    2 * u ^ 2 - lam * u + 1 =
      1 - ((lam / Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * u)
        + (((Real.sqrt 2 : ℝ) : ℂ) * u) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_ihara_factor_eq_site.solution

end

end RH.ConnectRuelle
