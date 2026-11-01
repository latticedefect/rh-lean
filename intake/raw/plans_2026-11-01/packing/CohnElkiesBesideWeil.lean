import Mathlib
import SpherePacking.CohnElkies.LPBound
import SpherePacking.CohnElkies.PoissonSummationGeneral
import Definitions.Def_RH_Thesis_WeilForm

/-!
# Cohn-Elkies beside the Weil form: two positivity problems, side by side

Tom: "8 and 24... are the densest", "yeah go".  Packing intake, Task 3.

## Sources
* Cohn-Elkies: the Math Inc. Sphere-Packing-Lean development as vendored in the thesis,
  `thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/{CohnElkies,Basic,ForMathlib}` (Lean v4.28.0), ported
  to the pin by copy-and-fix as modules `SpherePacking.*` under `packing/SpherePacking/` (25 files; drift fixes in
  `NOTES.md`).  `SpherePacking.CohnElkies.LPBound` proves `LinearProgrammingBound`, the Cohn-Elkies LP inequality, and
  `SpherePacking.CohnElkies.PoissonSummationGeneral` proves `SchwartzMap.poissonSummation_lattice`.
* Weil side: the sealed `Definitions/Def_RH_Thesis_WeilForm.lean` (`RH.Thesis.weilForm`, `IsWindow`,
  `StabilityHypothesis`).
* The newest OpenAI repo (`openai-math/lean`) has no CohnElkies Lean of its own: `OAI/Thesis/RHProof/LPBridge.lean` states
  the LP-Weil bridge with two unproved postulates (`CKMRVd32`, `lp_yields_lemmaL`); the thesis's
  `Framework/NumberTheory/CohnElkiesWeilBridge.lean` states it as a docstring dictionary.  Neither is ported.

## The two positivity problems, as Props
* `CohnElkiesAdmissible f` (Cohn-Elkies): `f` Schwartz on `ℝ^d`, nonzero, real, with real Fourier transform, `f ≤ 0`
  outside the unit ball, `𝓕 f ≥ 0`.  Consequence, `cohnElkies_lp`: the sphere-packing density in dimension `d` is at most
  `f(0)/𝓕f(0) · vol B(0,1/2)`.  Proved (from the ported `LinearProgrammingBound`).
* `WeilPositive` (Weil): for every `x > 1` and every window `g` at level `x`, `0 ≤ weilForm x g`.  This is
  `RH.Thesis.StabilityHypothesis` verbatim; it is not proved here (it is the RH-hard side).

## What is shared, and what is only an analogy
Shared and proved here (`cosTransform_autocorr_of_even`): for a continuous, compactly supported, even real `g`, the cosine
transform of its autocorrelation is the square of its cosine transform, `\widehat{g ⋆ g̃} = ĝ²`, so it is nonnegative
(`cosTransform_autocorr_nonneg`).  Consequence (`weilForm_eq_autocorr`): the Weil form is the linear functional
`f ↦ 2 M₀² + (1/π) ∫ f̂ k − 2 Σ Λ(n) n^{-1/2} f(log n)` evaluated at `f = g ⋆ g̃`, whose Fourier side is `f̂ = ĝ² ≥ 0`
automatically.  That is exactly the Fourier-side half of a Cohn-Elkies certificate (`𝓕 f ≥ 0`), and the standard way to
produce such `f` (Cohn-Elkies themselves do not need it for the LP bound; the Lean LP bound takes `𝓕 f ≥ 0` as a hypothesis).

NOT shared in Lean: Poisson summation.  `poissonSummation_lattice` drives the LP bound (sum over a lattice equals sum of the
Fourier transform over the dual lattice).  Its Weil counterpart is the explicit formula (Poisson summation on the idele class
group), which is not in Lean; the Weil form here is defined directly, with the prime comb and the digamma kernel.  The
dictionary below is an ANALOGY, not a theorem:

| Cohn-Elkies | Weil |
|---|---|
| `f` on `ℝ^d` | window `g` on `ℝ` (log coordinate) |
| `𝓕 f ≥ 0` | `ĝ² ≥ 0` (automatic, `cosTransform_autocorr_nonneg`) |
| `f ≤ 0` off the unit ball (sparse side) | `-2 Σ Λ(n) n^{-1/2} A_g(log n)` (prime comb, sign from `Λ ≥ 0`) |
| dual-lattice sum of `𝓕 f` | `(1/π) ∫ ĝ² k`, `k` indefinite in sign |
| Poisson summation on a lattice | explicit formula (not in Lean) |
| LP bound `density ≤ f(0)/𝓕f(0) · vol` | `weilForm ≥ 0` for all windows ⇔ RH (not proved) |

There is no theorem here that an admissible `f` yields `WeilPositive`, or conversely.
-/

set_option autoImplicit false

open scoped FourierTransform SchwartzMap
open MeasureTheory RH.Thesis

namespace RH.Thesis.PackingCE

/-! ## Cohn-Elkies admissibility, as a Prop -/

/-- The Cohn-Elkies conditions on a Schwartz function `f` on `ℝ^d` (hypotheses of `LinearProgrammingBound`, bundled). -/
def CohnElkiesAdmissible {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Prop :=
  f ≠ 0 ∧ (∀ x, ((f x).re : ℂ) = f x) ∧ (∀ x, ((𝓕 f x).re : ℂ) = 𝓕 f x) ∧
    (∀ x, ‖x‖ ≥ 1 → (f x).re ≤ 0) ∧ (∀ x, (𝓕 f x).re ≥ 0)

/-- **The Cohn-Elkies LP inequality** from admissibility (the ported `LinearProgrammingBound`). -/
theorem cohnElkies_lp {d : ℕ} {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} (hf : CohnElkiesAdmissible f) (hd : 0 < d) :
    SpherePackingConstant d ≤
      (f 0).re.toNNReal / (𝓕 ⇑f 0).re.toNNReal * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
  LinearProgrammingBound hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2 hd

/-! ## Weil positivity, as a Prop -/

/-- Weil positivity: the truncated Weil form is nonnegative on every window.  This is `StabilityHypothesis`. -/
def WeilPositive : Prop := ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

theorem weilPositive_iff : WeilPositive ↔ StabilityHypothesis := Iff.rfl

/-! ## The shared Fourier-positivity lemma -/

/-- `\widehat{g ⋆ g̃}(τ) = ĝ(τ)²` for continuous, compactly supported, even real `g`. -/
theorem cosTransform_autocorr_of_even {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (he : ∀ w, g (-w) = g w) (τ : ℝ) :
    cosTransform (autocorr g) τ = cosTransform g τ ^ 2 := by
  have hgc : ∀ (h : ℝ → ℝ), Continuous h → Integrable (fun u => g u * h u) := fun h hh =>
    (hc.mul hh).integrable_of_hasCompactSupport (hs.mul_right)
  -- the sine moment vanishes
  have hS : ∫ w, g w * Real.sin (τ * w) = 0 := by
    have h1 : ∫ w, g w * Real.sin (τ * w) = - ∫ w, g w * Real.sin (τ * w) := by
      conv_lhs => rw [← integral_neg_eq_self (fun w => g w * Real.sin (τ * w)) volume]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp [he, mul_neg, Real.sin_neg]
    linarith
  -- compact support of the integrand on the plane
  have hK := hs.isCompact
  have hK2 : IsCompact ((fun p : ℝ × ℝ => p.2 - p.1) '' (tsupport g ×ˢ tsupport g)) :=
    (hK.prod hK).image (by fun_prop)
  have hcs : HasCompactSupport (fun p : ℝ × ℝ => g p.1 * g (p.1 + p.2) * Real.cos (τ * p.2)) := by
    refine HasCompactSupport.intro (hK.prod hK2) fun p hp => ?_
    by_cases h1 : p.1 ∈ tsupport g
    · have h2 : p.1 + p.2 ∉ tsupport g := fun h2 => hp ⟨h1, ⟨(p.1, p.1 + p.2), ⟨h1, h2⟩, by simp⟩⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  have hint : Integrable (Function.uncurry fun (w t : ℝ) => g w * g (w + t) * Real.cos (τ * t)) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => g p.1 * g (p.1 + p.2) * Real.cos (τ * p.2)).integrable_of_hasCompactSupport hcs
  have hshift : ∀ w, ∫ t, g (w + t) * Real.cos (τ * t) = Real.cos (τ * w) * ∫ u, g u * Real.cos (τ * u) := by
    intro w
    have h0 : ∫ t, g (w + t) * Real.cos (τ * t) = ∫ u, g u * Real.cos (τ * (u - w)) := by
      have := integral_add_left_eq_self (μ := volume) (fun u => g u * Real.cos (τ * (u - w))) w
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp
    rw [h0]
    have h1 : ∀ u, g u * Real.cos (τ * (u - w)) =
        Real.cos (τ * w) * (g u * Real.cos (τ * u)) + Real.sin (τ * w) * (g u * Real.sin (τ * u)) := by
      intro u
      have : τ * (u - w) = τ * u - τ * w := by ring
      rw [this, Real.cos_sub]; ring
    simp_rw [h1]
    rw [integral_add, integral_const_mul, integral_const_mul, hS, mul_zero, add_zero]
    · exact (hgc _ (by fun_prop)).const_mul _
    · exact (hgc _ (by fun_prop)).const_mul _
  unfold cosTransform autocorr
  have h2 : ∀ t, (∫ w, g w * g (w + t)) * Real.cos (τ * t) = ∫ w, g w * g (w + t) * Real.cos (τ * t) := by
    intro t; rw [integral_mul_const]
  simp_rw [h2]
  rw [← integral_integral_swap hint]
  have h3 : ∀ w, ∫ t, g w * g (w + t) * Real.cos (τ * t) = g w * (Real.cos (τ * w) * ∫ u, g u * Real.cos (τ * u)) := by
    intro w
    rw [← hshift w, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    ring
  simp_rw [h3]
  have : ∀ w, g w * (Real.cos (τ * w) * ∫ u, g u * Real.cos (τ * u)) = (g w * Real.cos (τ * w)) * ∫ u, g u * Real.cos (τ * u) := by
    intro w; ring
  simp_rw [this]
  rw [integral_mul_const]; ring


/-- The Fourier side of an autocorrelation is nonnegative: `ĝ² ≥ 0`. -/
theorem cosTransform_autocorr_nonneg {g : ℝ → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (he : ∀ w, g (-w) = g w) (τ : ℝ) : 0 ≤ cosTransform (autocorr g) τ := by
  rw [cosTransform_autocorr_of_even hc hs he]; exact sq_nonneg _

/-- A window at level `x` is continuous, compactly supported and even. -/
theorem window_continuous {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Continuous g :=
  hg.smooth.continuous

theorem window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2)) fun w hw => ?_
  refine hg.support w ?_
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
  rcases hw with h | h
  · exact lt_of_lt_of_le (by linarith : Real.log x / 2 < -w) (neg_le_abs w)
  · exact lt_of_lt_of_le h (le_abs_self w)

/-- **The Weil form as a functional of the autocorrelation `f = g ⋆ g̃`**, whose Fourier side `f̂ = ĝ²` is nonnegative. -/
theorem weilForm_eq_autocorr {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform (autocorr g) τ * archKernel τ)
      - 2 * primeComb x g := by
  have h : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform (autocorr g) τ * archKernel τ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    show cosTransform g τ ^ 2 * archKernel τ = cosTransform (autocorr g) τ * archKernel τ
    rw [cosTransform_autocorr_of_even (window_continuous hg) (window_hasCompactSupport hg) hg.even]
  unfold weilForm
  rw [h]

end RH.Thesis.PackingCE
