import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The golden step in kernel form (2026-10-31; Tom: "try the prime cosine sum comparison in lean")

On the frozen `Def_RH_Thesis_WeilForm`, LSP-checked at the pin (pure trio):
* `combAt_eq_integral`: given the cosine representation of the autocorrelation, the comb at `log n / λ` is
  `(1/π) ∫₀^∞ ĝ² P_{λ,y}` with the prime cosine sum `P_{λ,y}(τ) = Σ_{n≤y} Λ(n) n^{−1/2} cos(τ log n / λ)`.
* `comb_energy_of_kernel`: the comb-and-energy part of the golden step follows from the pointwise kernel inequality
  `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` on `τ > 0`.
* `primeCos_zero_le`: at `τ = 0` the comparison goes the wrong way (`P_{1,x}(0) ≤ P_{φ,x^φ}(0)`).
Intake (not built).
-/

open RH.Thesis MeasureTheory

namespace RH.Thesis.GoldenKernel

noncomputable def combAt (lam y : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * autocorr h (Real.log n / lam)

/-- The prime cosine sum `P_{λ,y}(τ)`. -/
noncomputable def primeCos (lam y τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam))

theorem combAt_eq_integral (g : ℝ → ℝ) (lam y : ℝ)
    (hinv : ∀ t, autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t))
    (hint : ∀ t, IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0)) :
    combAt lam y g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * primeCos lam y τ := by
  unfold combAt primeCos
  simp_rw [hinv]
  have hfin : ∀ τ, cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * Real.cos (τ * (Real.log n / lam))
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
          (cosTransform g τ ^ 2 * Real.cos (τ * (Real.log n / lam))) := by
    intro τ; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
  simp_rw [hfin]
  rw [integral_finsetSum _ (fun n _ => (hint _).const_mul _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  ring

theorem primeCos_zero_le {x : ℝ} (hx : 1 < x) :
    primeCos 1 x 0 ≤ primeCos Real.goldenRatio (x ^ Real.goldenRatio) 0 := by
  unfold primeCos
  simp only [zero_mul, Real.cos_zero, mul_one]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.Icc_subset_Icc le_rfl
    apply Nat.floor_le_floor
    exact Real.self_le_rpow_of_one_le hx.le Real.one_lt_goldenRatio.le
  · intro n _ _
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

theorem comb_energy_of_kernel (g : ℝ → ℝ) (x : ℝ)
    (hinv : ∀ t, autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t))
    (hint : ∀ t, IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0))
    (hA : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel u) (Set.Ioi 0))
    (hB : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) (Set.Ioi 0))
    (hP1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * primeCos 1 x τ) (Set.Ioi 0))
    (hPφ : IntegrableOn (fun τ => cosTransform g τ ^ 2 * primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ)
      (Set.Ioi 0))
    (hker : ∀ τ, 0 < τ → (archKernel τ - archKernel (τ / Real.goldenRatio)) / 2
        ≤ primeCos 1 x τ - primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ) :
    (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u)
        - ∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio))
      ≤ combAt 1 x g - combAt Real.goldenRatio (x ^ Real.goldenRatio) g := by
  rw [combAt_eq_integral g 1 x hinv hint, combAt_eq_integral g _ _ hinv hint, ← mul_sub, ← integral_sub hP1 hPφ,
    ← integral_sub hA hB]
  have hpi := Real.pi_pos
  have hmono : (∫ u in Set.Ioi (0 : ℝ), (cosTransform g u ^ 2 * archKernel u
        - cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) / 2)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 * primeCos 1 x τ
        - cosTransform g τ ^ 2 * primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ) := by
    apply setIntegral_mono_on ((hA.sub hB).div_const 2) (hP1.sub hPφ) measurableSet_Ioi
    intro τ hτ
    simp only [Pi.sub_apply]
    have := hker τ hτ
    have hsq : 0 ≤ cosTransform g τ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hsq]
  rw [integral_div] at hmono
  have : (1 / (2 * Real.pi)) * (∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u
        - cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio))
      = (1 / Real.pi) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u
        - cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) / 2) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

end RH.Thesis.GoldenKernel
