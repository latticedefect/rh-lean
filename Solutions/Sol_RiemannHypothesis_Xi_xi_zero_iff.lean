-- GENERATED from thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). solution for RiemannHypothesis.Xi.xi_zero_iff: inline helpers ['xi_eq_completed', 'xi_one', 'xi_zero']; imports stubs []; node hoisted out of namespace as `theorem solution`.
-- Do not edit; regenerate.
import Definitions.Def_RiemannHypothesis_Xi
import Definitions.Def_RiemannHypothesis_Zeros
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Integral.ExpDecay
open Complex


namespace RiemannHypothesis.Xi

open Complex

@[simp] theorem xi_zero : xi 0 = 1 / 2 := by simp [xi]

@[simp] theorem xi_one : xi 1 = 1 / 2 := by simp [xi]

/-- Away from the poles of Λ, ξ is `s(s−1)/2·Λ(s)`. -/
theorem xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) / 2 * completedRiemannZeta s := by
  rw [completedRiemannZeta_eq, xi]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring
end RiemannHypothesis.Xi

open RiemannHypothesis RiemannHypothesis.Xi in
theorem solution (ρ : ℂ) : xi ρ = 0 ↔ IsNontrivialZero ρ := by
  unfold IsNontrivialZero
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · constructor
    · intro h
      rw [xi_zero] at h
      norm_num at h
    · rintro ⟨-, h, -⟩
      simp at h
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · constructor
    · intro h
      rw [xi_one] at h
      norm_num at h
    · rintro ⟨-, -, h⟩
      simp at h
  · rw [xi_eq_completed hρ0 hρ1]
    have hne : (ρ * (ρ - 1) / 2 : ℂ) ≠ 0 :=
      div_ne_zero (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)) two_ne_zero
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | hcz
      · exact absurd h1 hne
      · have hζ : riemannZeta ρ = 0 := by
          rw [riemannZeta_def_of_ne_zero hρ0, hcz, zero_div]
        refine ⟨hζ, ?_, ?_⟩
        · by_contra hle
          push_neg at hle
          have hcz' : completedRiemannZeta (1 - ρ) = 0 :=
            (completedRiemannZeta_one_sub ρ).trans hcz
          have h1ρ_ne : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
          have hζ' : riemannZeta (1 - ρ) = 0 := by
            rw [riemannZeta_def_of_ne_zero h1ρ_ne, hcz', zero_div]
          have hre : (1 : ℝ) ≤ (1 - ρ).re := by
            rw [Complex.sub_re, Complex.one_re]
            linarith
          exact riemannZeta_ne_zero_of_one_le_re hre hζ'
        · by_contra hge
          push_neg at hge
          exact riemannZeta_ne_zero_of_one_le_re hge hζ
    · rintro ⟨hζ, hre0, hre1⟩
      have hGne : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre0
      have hdef := riemannZeta_def_of_ne_zero hρ0
      rw [hζ] at hdef
      have hcz : completedRiemannZeta ρ = 0 :=
        (div_eq_zero_iff.mp hdef.symm).resolve_right hGne
      rw [mul_eq_zero]
      right
      exact hcz