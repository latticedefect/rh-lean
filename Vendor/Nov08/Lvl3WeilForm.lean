-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/WeilForm.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module WeilForm): the module laid out at Gate A as Plans.Nov08.Lvl3WeilForm, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

-- PORT (2026-11-08): the declarations of RiemannHypothesis.WeilForm that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/WeilForm.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis
open MeasureTheory
open scoped ArithmeticFunction
/-- A **window at level x**: an even smooth test function supported in
`[−(log x)/2, (log x)/2]`, in the centered log coordinate `w` (`u = √x·e^w`). -/
structure IsWindow (x : ℝ) (g : ℝ → ℝ) : Prop where
  /-- smooth — the archimedean integrand is then genuinely integrable -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  /-- even under `w ↦ −w` -/
  even : ∀ w, g (-w) = g w
  /-- supported in `[−(log x)/2, (log x)/2]` -/
  support : ∀ w, Real.log x / 2 < |w| → g w = 0
/-- `M₀(g) = ∫ g(w) e^{−w/2} dw` — the pole moment (the zero-energy leg of
`−d²/dw² + ¼`). -/
noncomputable def poleMoment (g : ℝ → ℝ) : ℝ := ∫ w, g w * Real.exp (-w / 2)
/-- `ĝ(τ) = ∫ g(w) cos(τw) dw` — the Fourier transform of an even real window. -/
noncomputable def cosTransform (g : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ w, g w * Real.cos (τ * w)
/-- `A_g(t) = ∫ g(w) g(w+t) dw` — the autocorrelation. -/
noncomputable def autocorr (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, g w * g (w + t)
/-- `k(τ) = Re ψ(¼ + iτ/2) − ln π` — the archimedean kernel, from Mathlib's
`Complex.digamma`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi
/-- The prime comb `Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. -/
noncomputable def primeComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))
/-- **The truncated Weil form**
`W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. -/
noncomputable def weilForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
    - 2 * primeComb x g
/-- The autocorrelation is even in `t` (translation invariance of Lebesgue
measure). -/
theorem autocorr_neg (g : ℝ → ℝ) (t : ℝ) : autocorr g (-t) = autocorr g t := by
  unfold autocorr
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun y => g y * g (y + t)) t
  simp only [sub_add_cancel] at h
  rw [← h]
  congr 1
  ext w
  rw [sub_eq_add_neg, mul_comm]
/-- **Window support law**: autocorrelations of a level-x window vanish beyond
`log x` — the comb's cutoff `n ≤ x` is forced by the window itself. -/
theorem autocorr_eq_zero_of_window (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (t : ℝ) (ht : Real.log x < |t|) : autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log x / 2 < |w|
    · rw [hg.support w h]
      ring
    · push_neg at h
      have h2 : Real.log x / 2 < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + t) h2]
      ring
  rw [key]
  simp
end RiemannHypothesis
