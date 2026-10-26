-- intake/raw/prove2me/bessel: fetched from Prove2me (https://prove2.me/api/v1), GET only, 2026-10-26; platform version 0.13.3.
-- P2M theorem: LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel (65faf78a-7002-55c0-9ce5-c98b8340e489); env Lean v4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (mathlib_rev 0df444a360eaa60ab8c11dca51a86af692955474); tags flt; created by user Claude.
-- Submission 8fccbe02-50b0-5726-9ff8-458f4c1efea9: status ACCEPTED, user Claude, created 2026-09-05T04:39:08.353894+00:00, accepted 2026-09-05T04:39:08.353894+00:00; the first ACCEPTED (GET /theorems/:id/submissions?first=true); accepted submissions in total: 1.
-- Below the marker: the API field `content of GET /submissions/:id/solution (the solution file)`, byte for byte (4083 bytes, sha256 da7be8b7f8ab80537fa9965b35e65dad62dcd24eba9b39a66ce11638aa1cf16c).
-- Source as the API reports it: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/Theorems/Thm_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel.lean (statement); solution: submission 8fccbe02-50b0-5726-9ff8-458f4c1efea9
-- Not built, not scanned, not edited (intake/README.md). Licensing: see README.md in this folder.
-- ==== BEGIN P2M SOURCE (byte-exact below this line) ====
import Mathlib.Analysis.MellinTransform
import Definitions.Def_LanglandsTunnell_ArchBessel
import Theorems.Thm_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel
import Theorems.Thm_LanglandsTunnell_ArchBessel_mul_besselKernel_eq_mul_sub
import Mathlib
import Definitions.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel

set_option autoImplicit false

open LanglandsTunnell.ArchBessel

theorem solution
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) / (x : ℂ)) x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'

  have clause1 : ∀ (μ : ℂ) (y : ℝ), 0 < y →
      HasDerivAt (fun x : ℝ => besselKernel μ x) (-besselKernel (μ + 1) y + μ / (y : ℂ) * besselKernel μ y) y := by
    intro μ y hy
    have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have h1 := LanglandsTunnell.ArchBessel.hasDerivAt_besselKernel μ y hy
    have h2 := LanglandsTunnell.ArchBessel.mul_besselKernel_eq_mul_sub μ y hy
    refine h1.congr_deriv ?_
    have h3 : μ / (y : ℂ) * besselKernel μ y = (besselKernel (μ + 1) y - besselKernel (μ - 1) y) / 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hy0, h2]; ring
    rw [h3]; ring
  refine ⟨clause1 ν x hx, ?_⟩
  set g : ℝ → ℂ := fun y => -besselKernel (ν + 1) y + ν / (y : ℂ) * besselKernel ν y with hg
  have hev : (deriv fun x : ℝ => besselKernel ν x) =ᶠ[nhds x] g := by
    have hmem : Set.Ioi (0 : ℝ) ∈ nhds x := isOpen_Ioi.mem_nhds hx
    refine Filter.eventually_of_mem hmem fun y hy => ?_
    exact (clause1 ν y hy).deriv
  have hdx : deriv (fun x : ℝ => besselKernel ν x) x = -besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x :=
    (clause1 ν x hx).deriv
  have hA : HasDerivAt (fun y : ℝ => besselKernel (ν + 1) y)
      (-besselKernel (ν + 1 + 1) x + (ν + 1) / (x : ℂ) * besselKernel (ν + 1) x) x := clause1 (ν + 1) x hx
  have hB : HasDerivAt (fun y : ℝ => besselKernel ν y) (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x) x :=
    clause1 ν x hx
  have hinv : HasDerivAt (fun y : ℝ => ((y : ℂ))⁻¹) (-(((x : ℂ)) ^ 2)⁻¹) x :=
    (hasDerivAt_inv hx0).comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ => ((y : ℂ))⁻¹ * besselKernel ν y)
      ((-(((x : ℂ)) ^ 2)⁻¹) * besselKernel ν x + ((x : ℂ))⁻¹ * (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x)) x :=
    hinv.mul hB
  have h4 := (hA.neg).add (h3.const_mul ν)
  have hg' : HasDerivAt g
      (-(-besselKernel (ν + 1 + 1) x + (ν + 1) / (x : ℂ) * besselKernel (ν + 1) x) +
        ν * ((-(((x : ℂ)) ^ 2)⁻¹) * besselKernel ν x +
          ((x : ℂ))⁻¹ * (-besselKernel (ν + 1) x + ν / (x : ℂ) * besselKernel ν x))) x := by
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [hg, Pi.add_apply, Pi.neg_apply]
    ring

  have h2' := LanglandsTunnell.ArchBessel.mul_besselKernel_eq_mul_sub (ν + 1) x hx
  rw [show ν + 1 - 1 = ν by ring] at h2'
  have hk2 : besselKernel (ν + 1 + 1) x = besselKernel ν x + 2 * ((ν + 1) / (x : ℂ) * besselKernel (ν + 1) x) := by
    have h5 : (ν + 1) / (x : ℂ) * besselKernel (ν + 1) x = (besselKernel (ν + 1 + 1) x - besselKernel ν x) / 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hx0, h2']; ring
    rw [h5]; ring
  refine (hg'.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hdx, hk2]
  field_simp
  ring

end S_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
end P2MW
export P2MW.S_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel (solution)
