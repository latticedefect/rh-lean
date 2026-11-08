-- rh-lean's own test (2026-11-08; Tom: "stop lets bring in his window and see"). Seth Schultz's gate read by our Weil form.
-- His two definitions are copied verbatim from seth-schultz/lattice-collab @ bf2ab0ad7704b62da3f9610159157b12a8c3886e:
-- `DesertTransfer.gateWeight` (formal/modern/OriginalDeterministicTransfer.lean:60-62) and
-- `DesertOctavian.originalMangoldtGate` (formal/modern/ActualGate.lean:28-30). His window is the taper
-- `n^(-1/2) (1 - log n / log X) cos(t log n)` (`DesertRoot.taperedClock`, RectangularReadout.lean:78-80). On our log line it is
-- the autocorrelation of a box of width `log X`, so `boxWave X t` below is the box carrying the wave `cos(t w)`.
-- Intake only: not built, not in the DAG.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm

open MeasureTheory Set Real
open scoped ArithmeticFunction

namespace DesertTransfer

noncomputable def gateWeight (X : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (n : ℝ)^(-(1 : ℝ)/2) *
    (1-Real.log (n : ℝ)/Real.log X)

end DesertTransfer

namespace DesertOctavian

/-- The original cosine gate, retaining all integers and therefore all prime powers. -/
noncomputable def originalMangoldtGate (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    DesertTransfer.gateWeight X n * Real.cos (t*Real.log n)

end DesertOctavian

namespace RH.Connections.SethWindow

/-- Seth's window on our log line: the box `|w| ≤ (log X)/2`, normalised so that `∫ φ² = 1`, carrying the wave `cos(t w)`. -/
noncomputable def boxWave (X t : ℝ) (w : ℝ) : ℝ :=
  if |w| ≤ Real.log X / 2 then (Real.sqrt (Real.log X))⁻¹ * Real.cos (t * w) else 0

lemma cos_mul_cos_eq (a b : ℝ) : Real.cos a * Real.cos b = (Real.cos (b - a) + Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

lemma boxWave_mul {X t u : ℝ} (hu : 0 ≤ u) (w : ℝ) :
    boxWave X t w * boxWave X t (w + u) =
      Set.indicator (Set.Icc (-(Real.log X / 2)) (Real.log X / 2 - u))
        (fun w => (Real.sqrt (Real.log X))⁻¹ ^ 2 * (Real.cos (t * w) * Real.cos (t * (w + u)))) w := by
  unfold boxWave
  by_cases h1 : |w| ≤ Real.log X / 2 <;> by_cases h2 : |w + u| ≤ Real.log X / 2
  · rw [if_pos h1, if_pos h2, Set.indicator_of_mem]
    · ring
    · rw [abs_le] at h1 h2
      exact ⟨h1.1, by linarith [h2.2]⟩
  · rw [if_pos h1, if_neg h2, mul_zero, Set.indicator_of_notMem]
    intro hm
    apply h2
    rw [abs_le]
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · rw [if_neg h1, zero_mul, Set.indicator_of_notMem]
    intro hm
    apply h1
    rw [abs_le]
    exact ⟨hm.1, by linarith [hm.2]⟩
  · rw [if_neg h1, zero_mul, Set.indicator_of_notMem]
    intro hm
    apply h1
    rw [abs_le]
    exact ⟨hm.1, by linarith [hm.2]⟩

/-- The autocorrelation of Seth's window at `0 ≤ u ≤ log X`: half his taper times the wave, plus an oscillating edge term. -/
theorem autocorr_boxWave {X t u : ℝ} (hX : 1 < X) (ht : t ≠ 0) (hu : 0 ≤ u) (huL : u ≤ Real.log X) :
    RH.Thesis.autocorr (boxWave X t) u =
      (1 - u / Real.log X) * Real.cos (t * u) / 2 +
        Real.sin (t * (Real.log X - u)) / (2 * t * Real.log X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  set L := Real.log X with hLdef
  unfold RH.Thesis.autocorr
  have hfun : (fun w => boxWave X t w * boxWave X t (w + u)) =
      Set.indicator (Set.Icc (-(L / 2)) (L / 2 - u))
        (fun w => (Real.sqrt L)⁻¹ ^ 2 * (Real.cos (t * w) * Real.cos (t * (w + u)))) := by
    funext w; exact boxWave_mul hu w
  rw [hfun, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun w => (Real.sqrt L)⁻¹ ^ 2 * (w * Real.cos (t * u) / 2 + Real.sin (t * (2 * w + u)) / (4 * t)))
      ((Real.sqrt L)⁻¹ ^ 2 * (Real.cos (t * w) * Real.cos (t * (w + u)))) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => t * (2 * w + u)) (t * 2) w := by
      have := (((hasDerivAt_id w).const_mul (2 : ℝ)).add_const u).const_mul t
      simpa using this
    have h2 := (Real.hasDerivAt_sin (t * (2 * w + u))).comp w h1
    have h3 := ((hasDerivAt_id w).mul_const (Real.cos (t * u))).div_const 2
    have h4 := (h3.add (h2.div_const (4 * t))).const_mul ((Real.sqrt L)⁻¹ ^ 2)
    have h5 : HasDerivAt
        (fun w => (Real.sqrt L)⁻¹ ^ 2 * (w * Real.cos (t * u) / 2 + Real.sin (t * (2 * w + u)) / (4 * t)))
        ((Real.sqrt L)⁻¹ ^ 2 * (1 * Real.cos (t * u) / 2 + Real.cos (t * (2 * w + u)) * (t * 2) / (4 * t))) w := h4
    refine h5.congr_deriv ?_
    rw [cos_mul_cos_eq]
    have e1 : t * (w + u) - t * w = t * u := by ring
    have e2 : t * w + t * (w + u) = t * (2 * w + u) := by ring
    rw [e1, e2]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hsq : (Real.sqrt L)⁻¹ ^ 2 = 1 / L := by
    rw [inv_pow, Real.sq_sqrt hL.le, one_div]
  have e3 : t * (2 * (L / 2 - u) + u) = t * (L - u) := by ring
  have e4 : t * (2 * -(L / 2) + u) = -(t * (L - u)) := by ring
  simp only [hsq, e3, e4, Real.sin_neg]
  field_simp
  ring

/-- **Seth's gate is our prime comb on his window.** For `X > 1` and `t ≠ 0`, twice the prime comb of the Weil form at level `X`
on `boxWave X t` is Seth's `originalMangoldtGate X t` plus the edge sum `Σ_{n ≤ X} Λ(n) n^{-1/2} sin(t log(X/n)) / (t log X)`. -/
theorem two_primeComb_boxWave {X t : ℝ} (hX : 1 < X) (ht : t ≠ 0) :
    2 * RH.Thesis.primeComb X (boxWave X t) =
      DesertOctavian.originalMangoldtGate X t +
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n * (n : ℝ) ^ (-(1 : ℝ) / 2) *
          Real.sin (t * (Real.log X - Real.log n)) / (t * Real.log X) := by
  have hL : 0 < Real.log X := Real.log_pos hX
  -- the gate over `Icc 1`, the `n = 1` term being `Λ 1 = 0`
  have hgate : DesertOctavian.originalMangoldtGate X t =
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, DesertTransfer.gateWeight X n * Real.cos (t * Real.log n) := by
    unfold DesertOctavian.originalMangoldtGate
    apply Finset.sum_subset
    · intro n hn
      have h := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    · intro n hn hnot
      have h := Finset.mem_Icc.mp hn
      have hn1 : n = 1 := by
        have h' : ¬(2 ≤ n ∧ n ≤ ⌊X⌋₊) := by simpa only [Finset.mem_Icc] using hnot
        omega
      subst hn1
      simp [DesertTransfer.gateWeight]
  rw [hgate]
  unfold RH.Thesis.primeComb
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have h := Finset.mem_Icc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1
  have hnX : (n : ℝ) ≤ X := le_trans (by exact_mod_cast h.2) (Nat.floor_le (by linarith))
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
  rw [autocorr_boxWave hX ht hlog0 hlogX]
  have hrp : (n : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt n)⁻¹ := by
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow]
  unfold DesertTransfer.gateWeight
  rw [hrp]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  field_simp

end RH.Connections.SethWindow

#print axioms RH.Connections.SethWindow.autocorr_boxWave
#print axioms RH.Connections.SethWindow.two_primeComb_boxWave
