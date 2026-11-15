-- VENDORED from intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean@3b734e16 (whole file; commit 3b734e16, plans 2026-11-12/weil criterion k: ChiZeroFamily): the module laid out at Gate A as Plans.Nov12.ChiZeroFamily, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov08.DedekindGaussian
import Definitions.Def_U63_DedekindGaussian

-- rh-lean's own. Builds on the intake `RH.Plans.DedekindGaussian` (`../../plans_2026-11-08/dedekind_gaussian/`, its
-- module in .lake/intake_build/) and Mathlib's Dirichlet L-functions. Compiled as the module `ChiZeroFamily` into
-- .lake/intake_build_wck/ by `build.sh`, so that `WeilCriterionK.lean` can import it.
/-!
# The zero side of the twisted form `weilFormChi`

The Weil form of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` is `weilFormK = weilForm + weilFormChi`. `ζ`'s part has its explicit formula
in the thesis (`weilForm x g = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of `ξ`, with `Z_g(ρ) = ∫ A_g(w) e^{(ρ−½)w} dw`). This file
states the same shape for `weilFormChi`:

* `zeroTransformK`: the zero transform `Z_g(ρ)` (the thesis's `zeroTransform`, stated over `RH.Thesis.autocorr`).
* `ChiZeroFamily`: a family of points of the open strip `0 < Re < 1` with multiplicities, summable against `‖ρ‖⁻²`, whose
  zero transforms sum to `weilFormChi x g` on every window. This is all the window argument uses about `L(·, χ₋₄)`.
* `ExplicitFormulaChi`: the Weil explicit formula of the completed `Λ(s, χ₋₄)` in this normalisation, over its zeros
  counted by `analyticOrderNatAt`, with the summability of `m_ρ/‖ρ‖²`.
* `lZero_re_pos`, `lZero_re_lt_one`: every zero of `Λ(·, χ₋₄)` lies in `0 < Re < 1` (Mathlib's nonvanishing on
  `Re ≥ 1` and the functional equation of the primitive character); with them `chiZeroFamily_of_explicitFormulaChi`
  turns `ExplicitFormulaChi` into a `ChiZeroFamily`.

None of these statements places the zeros of `L(·, χ₋₄)` inside the strip.
-/

set_option autoImplicit false
noncomputable section

namespace RH.WCK

open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian

/-- The zero transform of a window at a point, `Z_g(ρ) = ∫ A_g(w) e^{(ρ−½)w} dw`. Proof path: the zero side of the
explicit formulas of `ζ` and of `L(·, χ₋₄)`; it is the thesis's `zeroTransform` (equal by `rfl`). -/
def zeroTransformK (g : ℝ → ℝ) (ρ : ℂ) : ℂ :=
  ∫ w : ℝ, (autocorr g w : ℂ) * Complex.exp ((ρ - 1 / 2) * (w : ℂ))

/-- A zero family for `weilFormChi`: points `val z` of the strip `0 < Re < 1` with multiplicities `mult z`, the weights
`mult z / ‖val z‖²` summable, and `weilFormChi x g = Σ_z mult z · Re Z_g(val z)` (absolutely summable) on every window at
every level `x > 1`. Proof path: the `L(·, χ₋₄)` input of the window argument for `WeilCriterionK`. -/
structure ChiZeroFamily where
  /-- the index type of the zeros -/
  Z : Type
  /-- the zero -/
  val : Z → ℂ
  /-- its multiplicity -/
  mult : Z → ℕ
  re_pos : ∀ z, 0 < (val z).re
  re_lt_one : ∀ z, (val z).re < 1
  summable_weight : Summable fun z => (mult z : ℝ) / ‖val z‖ ^ 2
  summable_term : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    Summable fun z => (mult z : ℝ) * (zeroTransformK g (val z)).re
  formula : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    weilFormChi x g = ∑' z, (mult z : ℝ) * (zeroTransformK g (val z)).re

/-- The zeros of the completed `Λ(s, χ₋₄)` (Mathlib's `completedLFunction`). -/
def LZeros : Type := {u : ℂ // DirichletCharacter.completedLFunction chiC u = 0}

/-- The multiplicity of a zero of `Λ(·, χ₋₄)`. -/
def lDivisor (u : ℂ) : ℕ := analyticOrderNatAt (DirichletCharacter.completedLFunction chiC) u

/-- **The explicit formula of `L(·, χ₋₄)` in the thesis normalisation**: `Σ_ρ m_ρ/‖ρ‖² < ∞` over the zeros of
`Λ(·, χ₋₄)`, and on every window `g` at every level `x > 1`, `weilFormChi x g = Σ_ρ m_ρ Re Z_g(ρ)` with the sum absolutely
convergent. Proof path: the hypothesis of `weilCriterionK_of_explicitFormulaChi`, the zero side of `weilFormChi` (no pole
term; archimedean kernel `archKernelChi`); it does not constrain where the zeros lie in the strip. -/
def ExplicitFormulaChi : Prop :=
  Summable (fun u : LZeros => (lDivisor u.val : ℝ) / ‖u.val‖ ^ 2) ∧
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    Summable (fun u : LZeros => (lDivisor u.val : ℝ) * (zeroTransformK g u.val).re) ∧
    weilFormChi x g = ∑' u : LZeros, (lDivisor u.val : ℝ) * (zeroTransformK g u.val).re

/-! ## The zeros of `Λ(·, χ₋₄)` lie in the open strip -/

/-- `χ₋₄` is not the trivial character: `χ₋₄(3) = −1`. -/
theorem chiC_ne_one_vendored : chiC ≠ 1 := by
  intro h
  have := congrArg (fun χ : DirichletCharacter ℂ 4 => χ (3 : ZMod 4)) h
  simp [chiC, MulChar.ringHomComp_apply] at this
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at this
  norm_num at this

/-- Every Dirichlet character modulo 2 is trivial. -/
theorem dirichletCharacter_two_eq_one_vendored (χ₀ : DirichletCharacter ℂ 2) : χ₀ = 1 := by
  refine MulChar.ext fun u => ?_
  have hu : u = 1 := by
    have : ∀ v : (ZMod 2)ˣ, v = 1 := by decide
    exact this u
  rw [hu, Units.val_one, MulChar.map_one, MulChar.map_one]

/-- `χ₋₄` is primitive: its conductor is `4`. Proof path: the functional equation of `Λ(·, χ₋₄)`. -/
theorem chiC_isPrimitive_vendored : chiC.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiC.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level _
  have hne1 : chiC.conductor ≠ 1 := fun h => chiC_ne_one_vendored (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have hne2 : chiC.conductor ≠ 2 := by
    intro h2
    obtain ⟨hd, χ₀, hχ₀⟩ := DirichletCharacter.factorsThrough_conductor chiC
    revert hd χ₀ hχ₀
    rw [h2]
    intro hd χ₀ hχ₀
    rw [dirichletCharacter_two_eq_one_vendored χ₀, DirichletCharacter.changeLevel_one] at hχ₀
    exact chiC_ne_one_vendored hχ₀
  have hle : chiC.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne0 : chiC.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero _
  interval_cases h : chiC.conductor <;> simp_all

/-- `Λ(s, χ) ≠ 0` for `Re s ≥ 1` and `χ` non-trivial, from Mathlib's `LFunction_ne_zero_of_one_le_re` and
`L = Λ / γ`. -/
theorem completedLFunction_ne_zero_of_one_le_re_vendored {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 ≤ s.re) : DirichletCharacter.completedLFunction χ s ≠ 0 := by
  intro h0
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr (by norm_num))
  rw [h0, zero_div] at hL
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs hL

/-- Every zero of `Λ(·, χ₋₄)` has `Re ρ < 1`. Proof path: the strip property of `ChiZeroFamily`. -/
theorem lZero_re_lt_one_vendored {u : ℂ} (hu : DirichletCharacter.completedLFunction chiC u = 0) : u.re < 1 := by
  by_contra h
  exact completedLFunction_ne_zero_of_one_le_re_vendored chiC_ne_one_vendored (not_lt.mp h) hu

/-- Every zero of `Λ(·, χ₋₄)` has `Re ρ > 0`: the functional equation `Λ(χ, 1 − s) = 4^{s−½} ε Λ(χ⁻¹, s)` moves it to
`Re ≥ 1`, where `Λ(χ⁻¹, ·)` does not vanish (`ε ≠ 0` read off the same equation at `s = −1`). Proof path: the strip
property of `ChiZeroFamily`. -/
theorem lZero_re_pos_vendored {u : ℂ} (hu : DirichletCharacter.completedLFunction chiC u = 0) : 0 < u.re := by
  by_contra h
  have hre : 1 ≤ (1 - u).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [not_lt.mp h]
  have hinv : chiC⁻¹ ≠ 1 := inv_ne_one.mpr chiC_ne_one_vendored
  have hFE := DirichletCharacter.IsPrimitive.completedLFunction_one_sub chiC_isPrimitive_vendored (1 - u)
  rw [sub_sub_cancel, hu] at hFE
  have hpow : ((4 : ℕ) : ℂ) ^ ((1 - u) - 1 / 2) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero]
    · norm_num
    · intro h0
      have := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
      norm_num at this
      linarith [not_lt.mp h]
  -- the root number is nonzero: the same equation at `s = −1` reads `Λ(χ, 2) = 4^{−3/2} ε Λ(χ⁻¹, −1)`
  have hroot : DirichletCharacter.rootNumber chiC ≠ 0 := by
    intro hε
    have h2 := DirichletCharacter.IsPrimitive.completedLFunction_one_sub chiC_isPrimitive_vendored (-1)
    rw [hε, mul_zero, zero_mul] at h2
    refine completedLFunction_ne_zero_of_one_le_re_vendored chiC_ne_one_vendored (s := 1 - (-1)) ?_ h2
    norm_num
  have hz : DirichletCharacter.completedLFunction chiC⁻¹ (1 - u) = 0 := by
    have := hFE.symm
    rcases mul_eq_zero.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h3 | h3
      · exact absurd h3 hpow
      · exact absurd h3 hroot
    · exact h1
  exact completedLFunction_ne_zero_of_one_le_re_vendored hinv hre hz

/-- **`ExplicitFormulaChi` gives a zero family for `weilFormChi`**: the zeros of `Λ(·, χ₋₄)` with their multiplicities,
in the strip by `lZero_re_pos` and `lZero_re_lt_one`. Proof path: from the explicit formula of `L(·, χ₋₄)` to the window
argument for `WeilCriterionK`. -/
def chiZeroFamily_of_explicitFormulaChi (h : ExplicitFormulaChi) : ChiZeroFamily where
  Z := LZeros
  val := Subtype.val
  mult := fun u => lDivisor u.val
  re_pos := fun u => lZero_re_pos_vendored u.property
  re_lt_one := fun u => lZero_re_lt_one_vendored u.property
  summable_weight := h.1
  summable_term := fun x hx g hg => (h.2 x hx g hg).1
  formula := fun x hx g hg => (h.2 x hx g hg).2

end RH.WCK

#print axioms RH.WCK.chiC_ne_one_vendored
#print axioms RH.WCK.dirichletCharacter_two_eq_one_vendored
#print axioms RH.WCK.chiC_isPrimitive_vendored
#print axioms RH.WCK.completedLFunction_ne_zero_of_one_le_re_vendored
#print axioms RH.WCK.lZero_re_lt_one_vendored
#print axioms RH.WCK.lZero_re_pos_vendored
#print axioms RH.WCK.chiZeroFamily_of_explicitFormulaChi
