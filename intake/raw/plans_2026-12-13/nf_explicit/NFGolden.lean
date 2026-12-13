import NFExplicit
import Vendor.Whole.Nov08.GoldenResidue
import Theorems.Thm_RH_Collab_Mellin_differentiable_zetaReg
import Theorems.Thm_RH_Collab_Mellin_zetaReg_of_ne

/-!
# The first node fill: Hecke's functional equation for the golden field `ℚ(√5)`

The record's `RH.GoldenResidue.dedekindZeta_eq` gives `ζ_{ℚ(√5)} = ζ · L(χ₅)` on `Re s > 1`, with `|d| = 5`, `r₁ = 2`,
`r₂ = 0` (`discr_K`, `nrRealPlaces_K`, `nrComplexPlaces_K`). So `g = (s − 1) ζ(s) L(χ₅, s)` (`gGolden`, entire through the
record's `RH.Collab.Mellin.zetaReg`) continues `(s − 1) ζ_K`, and `Λ_K = 5^{s/2} Γ_ℝ(s)² ζ(s) L(χ₅, s)` is the product of
the completed `ζ` and the completed `L(χ₅)`. Mathlib's functional equations for both (`completedRiemannZeta_one_sub`,
`DirichletCharacter.completedLFunction_one_sub`, with the root number of the real primitive `χ₅` equal to `1`) give
`HeckeFE K gGolden` (`heckeFE_gGolden`). Every continuation equals `gGolden` (`eq_gGolden`, identity theorem), so `HeckeFE`
holds for OpenAI's continuation at `ℚ(√5)` (`heckeFE_golden`).
-/

set_option autoImplicit false

namespace RH.NFGolden

open RH.NFExplicit RH.GoldenResidue

/-- The golden continuation `g(s) = (s − 1) ζ(s) L(χ₅, s)`, entire. -/
noncomputable def gGolden (s : ℂ) : ℂ :=
  RH.Collab.Mellin.zetaReg s * DirichletCharacter.LFunction RH.Golden.chi5 s

/-- `gGolden` continues `(s − 1) ζ_{ℚ(√5)}`. -/
theorem isContinuation_gGolden : IsContinuation K gGolden := by
  refine ⟨RH.Collab.Mellin.differentiable_zetaReg.mul
    (DirichletCharacter.differentiable_LFunction chi5_ne_one), ?_, ?_⟩
  · have h1 : RH.Collab.Mellin.zetaReg 1 = 1 := by simp [RH.Collab.Mellin.zetaReg]
    rw [gGolden, h1, one_mul]
    exact DirichletCharacter.LFunction_apply_one_ne_zero chi5_ne_one
  · intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    rw [gGolden, RH.Collab.Mellin.zetaReg_of_ne hs1, dedekindZeta_eq s hs]
    ring

/-- `χ₅` is primitive (its conductor divides `5` and is not `1`): the hypothesis of Mathlib's functional equation for
`L(χ₅)`, used in `heckeFE_gGolden`. -/
theorem chi5_isPrimitive : RH.Golden.chi5.IsPrimitive := by
  have hd := RH.Golden.chi5.conductor_dvd_level
  have h1 : RH.Golden.chi5.conductor ≠ 1 := fun h =>
    chi5_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.2 h)
  rcases (Nat.dvd_prime Nat.prime_five).1 hd with h | h
  · exact absurd h h1
  · exact h

/-- `χ₅` is even, `χ₅(−1) = 1`: its gamma factor is `Γ_ℝ(s)`, the one in `Λ_{ℚ(√5)}`. -/
theorem chi5_even : RH.Golden.chi5.Even := by
  have h : RH.Golden.chi5 ((4 : ℕ) : ZMod 5) = 1 := chi5_of_isSquare (by decide) (by decide)
  have h4 : ((4 : ℕ) : ZMod 5) = -1 := by decide
  rw [h4] at h
  exact h

/-- `χ₅⁻¹ = χ₅` (a quadratic character): the functional equation of `L(χ₅)` returns `L(χ₅)`. -/
theorem chi5_inv : RH.Golden.chi5⁻¹ = RH.Golden.chi5 :=
  ((quadraticChar_isQuadratic (ZMod 5)).comp _).inv

/-- The Gauss sum of `χ₅` is `√5`: `e(1/5) − e(2/5) − e(3/5) + e(4/5) = 2 cos(2π/5) − 2 cos(4π/5) = √5`. It makes the root
number of `L(χ₅)` equal to `1` (`rootNumber_chi5`). -/
theorem gaussSum_chi5 :
    gaussSum RH.Golden.chi5 (ZMod.stdAddChar (N := 5)) = ((Real.sqrt 5 : ℝ) : ℂ) := by
  have hu : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
  rw [gaussSum, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have c0 : RH.Golden.chi5 (0 : ZMod 5) = 0 := MulChar.map_zero _
  have c1 : RH.Golden.chi5 (1 : ZMod 5) = 1 := MulChar.map_one _
  have c2 : RH.Golden.chi5 (2 : ZMod 5) = -1 := by
    simpa using chi5_of_not_isSquare (n := 2) (by decide)
  have c3 : RH.Golden.chi5 (3 : ZMod 5) = -1 := by
    simpa using chi5_of_not_isSquare (n := 3) (by decide)
  have c4 : RH.Golden.chi5 (4 : ZMod 5) = 1 := by
    simpa using chi5_of_isSquare (n := 4) (by decide) (by decide)
  have e : ∀ k : ℕ, ZMod.stdAddChar ((k : ℕ) : ZMod 5) =
      ((Real.cos (2 * Real.pi * k / 5) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * k / 5) : ℝ) : ℂ) * Complex.I := by
    intro k
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / ((5 : ℕ) : ℂ) =
        ((2 * Real.pi * k / 5 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  simp only [Nat.cast_ofNat, Nat.cast_one] at e1 e2 e3 e4
  rw [c0, c1, c2, c3, c4, e1, e2, e3, e4]
  have a1 : 2 * Real.pi * 1 / 5 = 2 * (Real.pi / 5) := by ring
  have a2 : 2 * Real.pi * 2 / 5 = Real.pi - Real.pi / 5 := by ring
  have a3 : 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi := by ring
  have a4 : 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * (Real.pi / 5) := by ring
  rw [a1, a2, a3, a4, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (1 / 4 : ℂ) * h5

/-- The root number of `L(χ₅)` is `1`: `Λ(χ₅, 1 − s) = 5^{s − ½} Λ(χ₅, s)`, the sign in Hecke's equation for `ℚ(√5)`. -/
theorem rootNumber_chi5 : RH.Golden.chi5.rootNumber = 1 := by
  rw [DirichletCharacter.rootNumber, if_pos chi5_even, gaussSum_chi5, pow_zero, div_one]
  have h : ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt 5 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; push_cast; ring_nf
  rw [h, div_self]
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne'

/-- Off the integers, `Λ_{ℚ(√5)}` through `gGolden` is `ξ(s) · 5^{s/2} Λ(χ₅, s)`: the completed `ζ` times the completed
`L(χ₅)` with its conductor factor, the two pieces whose functional equations give `heckeFE_gGolden`. -/
theorem completed_gGolden (s : ℂ) (hs : ∀ n : ℤ, s ≠ n) :
    completed K gGolden s = completedRiemannZeta s *
      ((5 : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction RH.Golden.chi5 s) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : s ≠ 1 := by simpa using hs 1
  have hG : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    exact hs (-(2 * n)) (by push_cast; ring)
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor RH.Golden.chi5 s
    (Or.inr (by norm_num))
  rw [chi5_even.gammaFactor_def] at hL
  have hZ := riemannZeta_def_of_ne_zero hs0
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  unfold completed gGolden
  rw [discr_K, nrRealPlaces_K, nrComplexPlaces_K, RH.Collab.Mellin.zetaReg_of_ne hs1, hL, hZ,
    abs_of_pos (by norm_num)]
  push_cast
  field_simp

/-- **Hecke's functional equation for `ℚ(√5)`.** -/
theorem heckeFE_gGolden : HeckeFE K gGolden := by
  intro s hs
  have hs' : ∀ n : ℤ, 1 - s ≠ n := fun n h => hs (1 - n) (by push_cast; linear_combination -h)
  rw [completed_gGolden (1 - s) hs', completed_gGolden s hs, completedRiemannZeta_one_sub,
    chi5_isPrimitive.completedLFunction_one_sub, rootNumber_chi5, chi5_inv]
  have h5 : (5 : ℂ) ^ ((1 - s) / 2) * (5 : ℂ) ^ (s - 1 / 2) = (5 : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (by norm_num)]; congr 1; ring
  push_cast
  rw [← h5]
  ring

/-- Every continuation of `(s − 1) ζ_{ℚ(√5)}` is `gGolden`. -/
theorem eq_gGolden (g : ℂ → ℂ) (hg : IsContinuation K g) : g = gGolden := by
  have h := isContinuation_gGolden
  have hU : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2) (fun z _ => hg.1.analyticAt z)
    (fun z _ => h.1.analyticAt z) ?_
  filter_upwards [hU] with s hs
  rw [hg.2.2 s hs, h.2.2 s hs]

/-- **Hecke's functional equation holds for every continuation at `ℚ(√5)`**, OpenAI's included. -/
theorem heckeFE_golden (g : ℂ → ℂ) (hg : IsContinuation K g) : HeckeFE K g := by
  rw [eq_gGolden g hg]
  exact heckeFE_gGolden

end RH.NFGolden
