import FLTPort.Def_AutomorphicForm_EisensteinScattering
import RHClose.PhotonLine

/-!
# The imported Eisenstein scattering coefficient and the RH target

This connects the exact FLT scattering coefficient to the existing
`RiemannHypothesis.IsNontrivialZero` predicate. It also transports the
Ramanujan-bounded local Ihara circle to the boundary `Re s = 3/4` under
`t = 2s - 1`, and proves that the numerator's functional-equation
involution pairs scattering zeros across that boundary. It does not
identify local roots with scattering zeros or
prove RH: nonvanishing in the open wedge `3/4 < Re s < 1` is precisely
the missing global assertion. The critical boundary is deliberately excluded.

Analytic obstruction to a naive local-product transfer (not formalized here):
at real `s = 7/8`, the completed numerator has the sign of
`ζ(3/4) < 0`, whereas every finite positive-prime Euler-factor quotient
for `ζ(3/4)/ζ(7/4)` is positive. Thus the ordinary Euler products cannot
converge even pointwise to this scattering value inside the wedge.
An all-level construction must include analytic continuation/renormalization
and a zero-preserving locally uniform limit.
-/

namespace RHClose.AutomorphicScattering

open Complex

noncomputable section

private theorem scattering_zero_iff_completed_zero {s : ℂ} (hs : 1 / 2 < s.re) :
    eisensteinScattering s = 0 ↔ completedRiemannZeta (2 * s - 1) = 0 := by
  have hre : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have hden : completedRiemannZeta (2 * s) ≠ 0 :=
    completedRiemannZeta_ne_zero_of_one_le_re (by rw [hre]; linarith)
  rw [eisensteinScattering_def]
  constructor
  · intro hz
    exact (div_eq_zero_iff.mp hz).resolve_right hden
  · intro hnum
    exact div_eq_zero_iff.mpr (Or.inl hnum)

/-- The exact coordinate connection: a cuspidal Ihara root under the
explicit bound `lam² ≤ 8` lies on `Re(2s-1)=1/2`, hence `Re s=3/4`.
The level-167 Brandt theorem supplies this bound but carries its existing
computation-trust axioms. This statement does not identify a local pencil
root with a zero of the global scattering coefficient. -/
theorem bounded_cusp_pencil_on_scattering_boundary
    (lam : ℝ) (hbound : lam ^ 2 ≤ 8) (s : ℂ)
    (hroot : 1 - (lam : ℂ) * (2 : ℂ) ^ (-(2 * s - 1)) +
      (2 : ℂ) * ((2 : ℂ) ^ (-(2 * s - 1))) ^ 2 = 0) :
    s.re = 3 / 4 := by
  set t : ℂ := 2 * s - 1
  set u : ℂ := (2 : ℂ) ^ (-t)
  have hcirc : (2 : ℝ) * Complex.normSq u = 1 :=
    RHClose.RuellePencil.pencil_root_on_circle
      (by norm_num : (0 : ℝ) < 2) (by norm_num at hbound ⊢; exact hbound) hroot
  have hns2 : ‖u‖ ^ 2 = 1 / 2 := by
    rw [Complex.normSq_eq_norm_sq] at hcirc
    linarith
  have hu_nonneg : 0 ≤ ‖u‖ := norm_nonneg u
  have h1 : ‖u‖ = Real.sqrt (1 / 2) := by
    rw [← hns2, Real.sqrt_sq hu_nonneg]
  have hnorm : ‖u‖ = 1 / Real.sqrt 2 := by
    rw [h1, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, one_div]
  have hline : t.re = 1 / 2 :=
    (RHClose.RuellePencil.circle_iff_re_eq_half
      (by norm_num : (1 : ℝ) < 2) t).mp hnorm
  simp [t, Complex.sub_re, Complex.mul_re] at hline
  linarith

/-- Under the same coordinate change, the two local photon pencil roots
lie on `Re s=1/2` and `Re s=1`. In particular, the right photon root
is the other boundary of the open scattering wedge. -/
theorem photon_pencil_on_scattering_edges (s : ℂ) :
    ((2 : ℂ) ^ (-(2 * s - 1)) = 1 → s.re = 1 / 2) ∧
      ((2 : ℂ) ^ (-(2 * s - 1)) = 1 / 2 → s.re = 1) := by
  have h := RHClose.PhotonLine.photon_roots_re (2 * s - 1)
  have hre : (2 * s - 1).re = 2 * s.re - 1 := by
    simp [Complex.sub_re, Complex.mul_re]
  constructor
  · intro hu
    have ht := h.1 hu
    rw [hre] at ht
    linarith
  · intro hu
    have ht := h.2 hu
    rw [hre] at ht
    linarith

/-- The zeta functional-equation involution on the numerator variable
`t = 2s-1` is `s ↦ 3/2-s`. It pairs a scattering zero in the open
right wedge with a zero in the reflected left wedge. This reflection by
itself does not exclude either zero. -/
theorem scattering_zero_reflected_across_three_quarters
    {s : ℂ} (hleft : 3 / 4 < s.re) (hright : s.re < 1)
    (hz : eisensteinScattering s = 0) :
    eisensteinScattering ((3 : ℂ) / 2 - s) = 0 := by
  have hnum : completedRiemannZeta (2 * s - 1) = 0 :=
    (scattering_zero_iff_completed_zero (by linarith)).mp hz
  have hnum' : completedRiemannZeta (2 * ((3 : ℂ) / 2 - s) - 1) = 0 := by
    calc
      completedRiemannZeta (2 * ((3 : ℂ) / 2 - s) - 1)
          = completedRiemannZeta (1 - (2 * s - 1)) := by congr 1; ring
      _ = completedRiemannZeta (2 * s - 1) :=
            completedRiemannZeta_one_sub (2 * s - 1)
      _ = 0 := hnum
  have hre : (((3 : ℂ) / 2) - s).re = 3 / 2 - s.re := by
    simp [Complex.sub_re]
  exact (scattering_zero_iff_completed_zero (by rw [hre]; linarith)).mpr hnum'

/-- RH excludes zeros of the scattering coefficient in its open right wedge. -/
theorem scattering_ne_zero_of_rh
    (hrh : RiemannHypothesis.RiemannHypothesis) {s : ℂ}
    (hleft : 3 / 4 < s.re) (hright : s.re < 1) :
    eisensteinScattering s ≠ 0 := by
  intro hz
  have hre : (2 * s - 1).re = 2 * s.re - 1 := by
    simp [Complex.sub_re, Complex.mul_re]
  have hΛ : completedRiemannZeta (2 * s - 1) = 0 :=
    (scattering_zero_iff_completed_zero (by linarith)).mp hz
  have hnontriv : RiemannHypothesis.IsNontrivialZero (2 * s - 1) :=
    RHClose.PhotonLine.completed_zero_strip (2 * s - 1)
      (by rw [hre]; linarith) (by rw [hre]; linarith)
      (by intro heq; have h := congrArg Complex.re heq; rw [hre, Complex.one_re] at h; linarith)
      hΛ
  have hline := hrh (2 * s - 1) hnontriv
  rw [hre] at hline
  linarith

private theorem no_right_zero_of_scattering
    (hscatt : ∀ s : ℂ, 3 / 4 < s.re → s.re < 1 → eisensteinScattering s ≠ 0)
    {ρ : ℂ} (hρ : RiemannHypothesis.IsNontrivialZero ρ) :
    ρ.re ≤ 1 / 2 := by
  by_contra hnot
  have hgt : 1 / 2 < ρ.re := lt_of_not_ge hnot
  obtain ⟨hζ, _, hlt⟩ := hρ
  have hρ0 : ρ ≠ 0 := by
    intro heq
    rw [heq] at hgt
    norm_num at hgt
  have hΓ : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ0] at hζ
    exact (div_eq_zero_iff.mp hζ).resolve_right hΓ
  let s : ℂ := (ρ + 1) / 2
  have hsre : s.re = (ρ.re + 1) / 2 := by
    simp [s, Complex.add_re]
  have hnum : 2 * s - 1 = ρ := by
    dsimp [s]
    ring
  have hszero : eisensteinScattering s = 0 :=
    (scattering_zero_iff_completed_zero (by rw [hsre]; linarith)).mpr
      (by rw [hnum]; exact hΛ)
  exact hscatt s (by rw [hsre]; linarith) (by rw [hsre]; linarith) hszero

/-- RH is equivalent to the scattering coefficient being zero-free in the
open wedge `3/4 < Re s < 1`. This is a reformulation, not a new proof of RH. -/
theorem rh_iff_scattering_zero_free_wedge :
    RiemannHypothesis.RiemannHypothesis ↔
      ∀ s : ℂ, 3 / 4 < s.re → s.re < 1 → eisensteinScattering s ≠ 0 := by
  constructor
  · intro hrh s hleft hright
    exact scattering_ne_zero_of_rh hrh hleft hright
  · intro hscatt ρ hρ
    have hle := no_right_zero_of_scattering hscatt hρ
    by_contra hne
    have hlt : ρ.re < 1 / 2 := lt_of_le_of_ne hle hne
    obtain ⟨hζ, hpos, hupper⟩ := hρ
    have hρ0 : ρ ≠ 0 := by
      intro heq
      rw [heq] at hpos
      simp at hpos
    have hΓ : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
    have hΛ : completedRiemannZeta ρ = 0 := by
      rw [riemannZeta_def_of_ne_zero hρ0] at hζ
      exact (div_eq_zero_iff.mp hζ).resolve_right hΓ
    have hΛ' : completedRiemannZeta (1 - ρ) = 0 := by
      rw [completedRiemannZeta_one_sub]
      exact hΛ
    have hre : (1 - ρ).re = 1 - ρ.re := by simp [Complex.sub_re]
    have hρ' : RiemannHypothesis.IsNontrivialZero (1 - ρ) :=
      RHClose.PhotonLine.completed_zero_strip (1 - ρ)
        (by rw [hre]; linarith) (by rw [hre]; linarith)
        (by intro heq; have h := congrArg Complex.re heq; rw [hre, Complex.one_re] at h; linarith)
        hΛ'
    have hle' := no_right_zero_of_scattering hscatt hρ'
    rw [hre] at hle'
    linarith

#print axioms scattering_ne_zero_of_rh
#print axioms rh_iff_scattering_zero_free_wedge
#print axioms bounded_cusp_pencil_on_scattering_boundary
#print axioms photon_pencil_on_scattering_edges
#print axioms scattering_zero_reflected_across_three_quarters
#print axioms eisensteinScattering_ne_zero_of_one_le_re
#print axioms eisensteinScattering_mul_one_sub_of_re_eq_half
#print axioms eisensteinScattering_residue_one
#print axioms norm_eisensteinScattering_critical_line

end

end RHClose.AutomorphicScattering
