-- VENDORED from intake/raw/openai_knp/Dictionary.lean@2efa5b9b (whole file, sealed as it is; source sha256 9dd10bb5f445afc41eaf57c6b439b2c77874de4a88bc119f9750ac6e11243591): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib

/-!
# The radial dictionary of the Kerr–Newman Penrose counterexample paper, in the window variable

Source: OpenAI, "Electromagnetic tails and the Kerr–Newman Penrose inequality" (2026-10-05), openai/math
`preprints/Electromagnetic-tails-and-the-Kerr-Newman-Penrose-inequality-October-5-2026/` @ adc7f124 (Apache-2.0),
copied as `paper.pdf` and `tex/` beside this file. The paper has no Lean. Its construction is radial: the conformal
factor `u` solves `−Δu = p u⁻⁷ + ℓ u⁻³` on `|x| ≥ 1` with the Robin condition `u_r + u/2 = 0` on the horizon `r = 1`,
built from the Kelvin-reflected Newton potential `N(x) + r⁻¹ N(x/r²)` (§2), on the Schwarzschild base `u₀ = 1 + 1/r`.

Here those objects are written in the variable of `RH.Thesis.IsWindow`, `w = log r`, with `u = r^(−a) φ(log r)`:
* `radial_laplacian_quarter` (n = 3, a = 1/2) and `radial_n` (any a = (n − 2)/2): the radial Laplacian of `ℝⁿ` is
  `−d²/dw² + a²`; at n = 3 this is `−d²/dw² + ¼`, the operator of `RH.Thesis.poleMoment`'s docstring;
* `kelvin_reflection`: Kelvin inversion `u ↦ r⁻¹ u(r⁻¹)` is `φ(w) ↦ φ(−w)`;
* `robin_neumann`, `even_deriv_zero`: the Robin condition on `r = 1` is `φ′(0) = 0`, met by every even `φ`;
* `schwarzschild_cosh`, `legs`: `1 + 1/r` is `2 cosh(w/2)`; the legs `e^{±w/2}` are `u = 1` and `u = 1/r`;
* `rn_profile`, `rn_kelvin`, `rn_metric`, `schwarzschild_profile`: Reissner–Nordström in isotropic radius `ρ` has
  areal radius `ρ + m + a²/ρ` (`a = √(m² − Q²)/2`), which at `ρ = a eʷ` is `m + 2a cosh w`, is unchanged by
  `ρ ↦ a²/ρ` (`w ↦ −w`), and its spatial metric `(r/ρ)²(dρ² + ρ² dΩ²)` is `r²(dw² + dΩ²)`; at `Q = 0`, `2m cosh²(w/2)`.
Checked with the lean-lsp MCP at the pin (Lean v4.33.1, Mathlib 0df444a), each `[propext, Classical.choice, Quot.sound]`.
Intake: not built, not in the DAG.
-/

open Real

namespace RH.Intake.KNPDictionary

theorem radial_laplacian_quarter (φ φ1 φ2 : ℝ → ℝ)
    (h1 : ∀ w, HasDerivAt φ (φ1 w) w) (h2 : ∀ w, HasDerivAt φ1 (φ2 w) w) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => r ^ (-(1/2:ℝ)) * φ (Real.log r))
        (r ^ (-(3/2:ℝ)) * (φ1 (Real.log r) - φ (Real.log r) / 2)) r ∧
    r ^ (2:ℝ) * r ^ (-(3/2:ℝ)) = r ^ (1/2:ℝ) ∧
    HasDerivAt (fun r : ℝ => r ^ (1/2:ℝ) * (φ1 (Real.log r) - φ (Real.log r) / 2))
        (r ^ (-(1/2:ℝ)) * (φ2 (Real.log r) - φ (Real.log r) / 4)) r := by
  have hlog := Real.hasDerivAt_log hr.ne'
  refine ⟨?_, ?_, ?_⟩
  · have hA : HasDerivAt (fun r : ℝ => r ^ (-(1/2:ℝ))) (-(1/2:ℝ) * r ^ (-(1/2:ℝ) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hB := (h1 (Real.log r)).comp r hlog
    refine (hA.mul hB).congr_deriv ?_
    have e1 : r ^ (-(1/2:ℝ) - 1) = r ^ (-(3/2:ℝ)) := by norm_num
    have e2 : r ^ (-(1/2:ℝ)) * r⁻¹ = r ^ (-(3/2:ℝ)) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; norm_num
    simp only [Function.comp_apply]
    rw [e1]
    linear_combination (φ1 (Real.log r)) * e2
  · rw [← Real.rpow_add hr]; norm_num
  · have hA : HasDerivAt (fun r : ℝ => r ^ (1/2:ℝ)) ((1/2:ℝ) * r ^ ((1/2:ℝ) - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hC := ((h2 (Real.log r)).comp r hlog).sub (((h1 (Real.log r)).comp r hlog).div_const 2)
    refine (hA.mul hC).congr_deriv ?_
    have e3 : r ^ ((1/2:ℝ) - 1) = r ^ (-(1/2:ℝ)) := by norm_num
    have e4 : r ^ (1/2:ℝ) * r⁻¹ = r ^ (-(1/2:ℝ)) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; norm_num
    simp only [Function.comp_apply, Pi.sub_apply]
    rw [e3]
    linear_combination (φ2 (Real.log r) - φ1 (Real.log r) / 2) * e4

theorem radial_n (a : ℝ) (φ φ1 φ2 : ℝ → ℝ)
    (h1 : ∀ w, HasDerivAt φ (φ1 w) w) (h2 : ∀ w, HasDerivAt φ1 (φ2 w) w) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => r ^ (-a) * φ (Real.log r))
        (r ^ (-a - 1) * (φ1 (Real.log r) - a * φ (Real.log r))) r ∧
    HasDerivAt (fun r : ℝ => r ^ a * (φ1 (Real.log r) - a * φ (Real.log r)))
        (r ^ (a - 1) * (φ2 (Real.log r) - a ^ 2 * φ (Real.log r))) r := by
  have hlog := Real.hasDerivAt_log hr.ne'
  refine ⟨?_, ?_⟩
  · have hA : HasDerivAt (fun r : ℝ => r ^ (-a)) ((-a) * r ^ (-a - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hB := (h1 (Real.log r)).comp r hlog
    refine (hA.mul hB).congr_deriv ?_
    have e : r ^ (-a) * r⁻¹ = r ^ (-a - 1) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr, sub_eq_add_neg]
    simp only [Function.comp_apply]
    linear_combination (φ1 (Real.log r)) * e
  · have hA : HasDerivAt (fun r : ℝ => r ^ a) (a * r ^ (a - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hC := ((h2 (Real.log r)).comp r hlog).sub (((h1 (Real.log r)).comp r hlog).const_mul a)
    refine (hA.mul hC).congr_deriv ?_
    have e : r ^ a * r⁻¹ = r ^ (a - 1) := by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr, sub_eq_add_neg]
    simp only [Function.comp_apply, Pi.sub_apply]
    linear_combination (φ2 (Real.log r) - a * φ1 (Real.log r)) * e

theorem kelvin_reflection (φ : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
    r⁻¹ * ((r⁻¹) ^ (-(1/2:ℝ)) * φ (Real.log r⁻¹)) = r ^ (-(1/2:ℝ)) * φ (-Real.log r) := by
  rw [Real.log_inv, Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
  have hs : r ^ (1/2:ℝ) * r ^ (1/2:ℝ) = r := by rw [← Real.rpow_add hr]; norm_num
  have ht : 0 < r ^ (1/2:ℝ) := Real.rpow_pos_of_pos hr _
  rw [← mul_assoc]
  congr 1
  nth_rewrite 1 [← hs]
  field_simp

theorem robin_neumann (φ : ℝ → ℝ) (d : ℝ) (hφ : HasDerivAt φ d 0) :
    HasDerivAt (fun r : ℝ => r ^ (-(1/2:ℝ)) * φ (Real.log r)) (d - φ 0 / 2) 1 ∧
    (d - φ 0 / 2) + ((1:ℝ) ^ (-(1/2:ℝ)) * φ (Real.log 1)) / 2 = d := by
  have hA : HasDerivAt (fun r : ℝ => r ^ (-(1/2:ℝ))) (-(1/2:ℝ) * (1:ℝ) ^ (-(1/2:ℝ) - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hφ' : HasDerivAt φ d (Real.log 1) := by simpa using hφ
  have hB := hφ'.comp (1:ℝ) (Real.hasDerivAt_log one_ne_zero)
  refine ⟨(hA.mul hB).congr_deriv ?_, by simp⟩
  simp only [Function.comp_apply, Real.log_one, Real.one_rpow, inv_one]
  ring

theorem even_deriv_zero (φ : ℝ → ℝ) (d : ℝ) (heven : ∀ w, φ (-w) = φ w) (hφ : HasDerivAt φ d 0) :
    d = 0 := by
  have h0 : HasDerivAt φ d (-(0:ℝ)) := by simpa using hφ
  have h := h0.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have h' : (φ ∘ fun x : ℝ => -x) = φ := funext heven
  rw [h'] at h
  have := hφ.unique h
  linarith

theorem schwarzschild_cosh (w : ℝ) : exp (w / 2) * (1 + (exp w)⁻¹) = 2 * cosh (w / 2) := by
  rw [cosh_eq, ← exp_neg, mul_add, mul_one, ← exp_add]
  have : w / 2 + -w = -(w / 2) := by ring
  rw [this]; ring

theorem legs (w : ℝ) : exp (-w / 2) * exp (w / 2) = 1 ∧ exp (-w / 2) * exp (-w / 2) = (exp w)⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [← exp_add, show -w / 2 + w / 2 = 0 by ring, exp_zero]
  · rw [← exp_add, ← exp_neg]; ring_nf

theorem rn_profile (m a w : ℝ) (ha : 0 < a) :
    a * exp w + m + a ^ 2 / (a * exp w) = m + 2 * a * cosh w ∧
    a ^ 2 / (a * exp w) = a * exp (-w) := by
  have he := (exp_pos w).ne'
  have hk : a ^ 2 / (a * exp w) = a * exp (-w) := by
    rw [exp_neg]; field_simp
  refine ⟨?_, hk⟩
  rw [hk, cosh_eq]; ring

theorem rn_kelvin (m a ρ : ℝ) (ha : 0 < a) (hρ : 0 < ρ) :
    a ^ 2 / ρ + m + a ^ 2 / (a ^ 2 / ρ) = ρ + m + a ^ 2 / ρ := by
  have : a ^ 2 / (a ^ 2 / ρ) = ρ := by field_simp
  rw [this]; ring

theorem rn_metric (r ρ : ℝ) (hρ : ρ ≠ 0) : (r / ρ) ^ 2 * ρ ^ 2 = r ^ 2 := by
  field_simp

theorem schwarzschild_profile (m w : ℝ) : m + 2 * (m / 2) * cosh w = 2 * m * cosh (w / 2) ^ 2 := by
  have h : cosh w = cosh (2 * (w / 2)) := by ring_nf
  rw [h, cosh_two_mul, cosh_sq]; ring

end RH.Intake.KNPDictionary
