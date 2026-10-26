-- intake/raw/prove2me/bessel: fetched from Prove2me (https://prove2.me/api/v1), GET only, 2026-10-26; platform version 0.13.3.
-- P2M theorem: LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel (bdc88c38-b005-51ad-8118-de2ae96d569d); env Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (mathlib_rev 0df444a360eaa60ab8c11dca51a86af692955474); tags flt; created by user (not reported by the record).
-- The statement as stored by the platform: `preamble` + "\n\n" + `formal_statement` (the join is the only added text).
-- Status Proved; title: Bessel profiles of mixed-sign Whittaker solutions force (μ+tfrac12)²=ν²
-- Below the marker: the API field `preamble, a blank line, formal_statement`, byte for byte (1391 bytes, sha256 e7d6684464fdc4625e78b282cc15cac893a67b780daf2522542101e32537b3df).
-- Source as the API reports it: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_ArchBessel_sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel.lean
-- Not built, not scanned, not edited (intake/README.md). Licensing: see README.md in this folder.
-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.Def_LanglandsTunnell_ArchBessel

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open LanglandsTunnell.ArchBessel

theorem LanglandsTunnell.ArchBessel.sq_eq_sq_of_whittakerODE_pair_of_add_eq_mul_besselKernel_of_sub_eq_mul_besselKernel
    (ν μ c C₀ C₁ : ℂ) (P Q : ℝ → ℂ)
    (hP : DifferentiableOn ℝ P (Set.Ioi 0)) (hP' : DifferentiableOn ℝ (deriv P) (Set.Ioi 0))
    (hPode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv P) y
        + (1 / 4 - ν ^ 2 + 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * P y = 0)
    (hQ : DifferentiableOn ℝ Q (Set.Ioi 0)) (hQ' : DifferentiableOn ℝ (deriv Q) (Set.Ioi 0))
    (hQode : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ 2 * deriv (deriv Q) y
        + (1 / 4 - ν ^ 2 - 2 * (Real.pi : ℂ) * c * (y : ℂ) - 4 * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2) * Q y = 0)
    (hC₀ : C₀ ≠ 0) (hC₁ : C₁ ≠ 0)
    (hadd : ∀ y : ℝ, 0 < y → P y + Q y = C₀ * (y : ℂ) * besselKernel μ (2 * Real.pi * y))
    (hsub : ∀ y : ℝ, 0 < y → P y - Q y = C₁ * (y : ℂ) * besselKernel (μ + 1) (2 * Real.pi * y)) :
    (μ + 1 / 2) ^ 2 = ν ^ 2 := by sorry