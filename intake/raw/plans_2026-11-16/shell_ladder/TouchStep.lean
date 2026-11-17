import Mathlib
import Vendor.Whole.Nov07.KerrComplexTime
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_LeeYangPrimes_Sites
import Definitions.Def_RH_LeeYangHurwitz_Stage
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq_of_vonMangoldt_zero
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_ConnectLeeYang_widenCore_of_leeYang_stages
import Theorems.Thm_RH_LeeYangPrimes_norm_fugacity

/-!
# The touch angle of a rung is the edge of a window: primes enter at the touch

On the fold rung `D` the two ergosurfaces of its Kerr black hole meet at the imaginary polar angle
`touch D = ½ log(r₊/r₋) = ½ log(D − 1)`. A window of level `D − 1` is a smooth even function supported inside that
angle. The integer `n` enters the prime sum of the Weil form at the point `log n = 2 · touch (n + 1)`: twice the touch
angle of the rung `n + 1`. Passing from rung `n + 1` to rung `n + 2` adds exactly the term of `n + 1`, which is zero
unless `n + 1` is a prime power, and which enters with weight zero on the windows of that rung, at the edge of their
autocorrelation.

Doors: `rh_iff_touch_step` (the Riemann hypothesis is the step from each rung to the next: positivity at rung `n + 1`
gives positivity of the same form on the pole-free windows inside the touch angle of rung `n + 2`), from the sealed
`RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`; `touch_step_of_leeYang_stages`, the sealed Lee–Yang stages giving
that step. On the Ising side the fugacity of the prime `p` has size `exp(2 · touch (p + 1) · (½ − Re s))`: it is on the
Lee–Yang circle exactly on the critical line.

The open input of the first door is the step itself (the live path's `widen_core_ge_three`); of the second, the
convergence of the stages.
-/

namespace RH.TouchStep

open RH.Thesis RH.KerrComplexTime
open scoped ArithmeticFunction

/-- The imaginary polar angle at which the two ergosurfaces of the rung-`D` Kerr black hole (`M = D/4`,
`a = √(D − 1)/2`) meet: `½ log(r₊/r₋)`. -/
noncomputable def touch (D : ℝ) : ℝ :=
  Real.log (rp (D / 4) (Real.sqrt (D - 1) / 2) / rm (D / 4) (Real.sqrt (D - 1) / 2)) / 2

/-- The touch angle of rung `D` is `½ log(D − 1)`. It is what lets a rung be read as a window's level. -/
theorem touch_eq {D : ℝ} (hD : 2 < D) : touch D = Real.log (D - 1) / 2 := foldKerr_touch hD

/-- At the touch angle the spin times `cosh` is the mass, `a cosh(touch D) = M`: both ergosurfaces are at the radius
`M = D/4` that the flip fixes. -/
theorem ergospheres_touch {D : ℝ} (hD : 2 < D) :
    Real.sqrt (D - 1) / 2 * Real.cosh (touch D) = D / 4 := by
  have ha : 0 < Real.sqrt (D - 1) / 2 := by
    have := Real.sqrt_pos.mpr (show (0:ℝ) < D - 1 by linarith); linarith
  have hlt : Real.sqrt (D - 1) / 2 < D / 4 := by
    have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (Real.sqrt (D - 1) - 2), Real.sqrt_nonneg (D - 1)]
  exact (ergo_touch hlt ha).1

/-- A window of level `D − 1` is a smooth even function vanishing beyond the touch angle of rung `D`. -/
theorem isWindow_iff_touch {D : ℝ} (hD : 2 < D) (g : ℝ → ℝ) :
    IsWindow (D - 1) g ↔
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ w, g (-w) = g w) ∧ ∀ w, touch D < |w| → g w = 0 := by
  rw [touch_eq hD]
  exact ⟨fun h => ⟨h.smooth, h.even, h.support⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The same for the integer levels of the step: a window of level `n + 1` lives inside the touch angle of rung
`n + 2`. -/
theorem isWindow_succ_iff_touch {n : ℕ} (hn : 2 ≤ n) (g : ℝ → ℝ) :
    IsWindow ((n : ℝ) + 1) g ↔
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ w, g (-w) = g w) ∧ ∀ w, touch ((n : ℝ) + 2) < |w| → g w = 0 := by
  have hD : (2 : ℝ) < (n : ℝ) + 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := isWindow_iff_touch hD g
  rwa [show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring] at h

/-- The frequency of `n` in the prime sum, `log n`, is twice the touch angle of rung `n + 1`. -/
theorem frequency_eq_touch {n : ℝ} (hn : 1 < n) : Real.log n = 2 * touch (n + 1) := by
  rw [touch_eq (by linarith), add_sub_cancel_right]; ring

/-- From level `n` to level `n + 1` the prime sum gains exactly the term of `n + 1`. -/
theorem primeComb_succ (n : ℕ) (g : ℝ → ℝ) :
    primeComb ((n : ℝ) + 1) g = primeComb (n : ℝ) g +
      Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) * autocorr g (Real.log ((n + 1 : ℕ) : ℝ)) := by
  unfold primeComb
  have h1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]; exact Nat.floor_natCast _
  rw [h1, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega)]

/-- The step changes the prime sum only at prime powers: if `n + 1` is not a prime power the sum at level `n + 1` is
the sum at level `n`, for every function. -/
theorem primeComb_succ_of_not_primePow {n : ℕ} (h : ¬ IsPrimePow (n + 1)) (g : ℝ → ℝ) :
    primeComb ((n : ℝ) + 1) g = primeComb (n : ℝ) g := by
  rw [primeComb_succ, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]; simp

/-- The Weil form does not change across a rung whose level is not a prime power. -/
theorem weilForm_succ_of_not_primePow {n : ℕ} (h : ¬ IsPrimePow (n + 1)) (g : ℝ → ℝ) :
    weilForm ((n : ℝ) + 1) g = weilForm (n : ℝ) g :=
  RH.Stitch.TransferStep.weilForm_succ_eq_of_vonMangoldt_zero
    (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h) g

/-- The new term enters at the touch with weight zero: on a window inside the touch angle of rung `n + 2` the
autocorrelation vanishes at twice that angle, the point `log(n + 1)` where `n + 1` enters. -/
theorem prime_enters_at_touch {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    autocorr g (2 * touch ((n : ℝ) + 2)) = 0 := by
  have h1 : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := RH.Stitch.B2.autocorr_endpoint_zero h1 hg
  rw [frequency_eq_touch h1, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at h
  exact h

/-- **The Riemann hypothesis is the step from each rung to the next.** RH holds exactly when, for every `n ≥ 2`,
positivity on the pole-free windows of level `n` gives `0 ≤ weilForm n g` for every smooth even pole-free `g` supported
inside the touch angle of rung `n + 2`. The open input is that step. -/
theorem rh_iff_touch_step :
    _root_.RiemannHypothesis ↔ ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → (∀ w, g (-w) = g w) →
        (∀ w, touch ((n : ℝ) + 2) < |w| → g w = 0) → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  rw [← RH.ConnectLeeYang.widen_core_iff_riemannHypothesis]
  constructor
  · intro H n hn hpf g hs he hsupp hpole
    exact H n hn hpf g ((isWindow_succ_iff_touch hn g).mpr ⟨hs, he, hsupp⟩) hpole
  · intro H n hn hpf g hw hpole
    obtain ⟨hs, he, hsupp⟩ := (isWindow_succ_iff_touch hn g).mp hw
    exact H n hn hpf g hs he hsupp hpole

/-- **The Lee–Yang stages give the step.** If the inverse products of Hecke sites with coefficients inside the
Ramanujan bound converge, locally uniformly on `Re s > ½`, to an analytic function vanishing at the zeros of `ζ` and
not at 2, then the step of `rh_iff_touch_step` holds at every rung. The open input is that convergence. -/
theorem touch_step_of_leeYang_stages (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L Filter.atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → (∀ w, g (-w) = g w) →
        (∀ w, touch ((n : ℝ) + 2) < |w| → g w = 0) → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  intro n hn hpf g hs he hsupp hpole
  exact RH.ConnectLeeYang.widenCore_of_leeYang_stages a ha L hL hL2 hLζ hconv n hn hpf g
    ((isWindow_succ_iff_touch hn g).mpr ⟨hs, he, hsupp⟩) hpole

/-- The size of the Ising fugacity of the prime `p` at `s` is `exp(2 · touch (p + 1) · (½ − Re s))`: the touch angle
of rung `p + 1` is the rate at which the fugacity leaves the unit circle as `s` leaves the critical line. -/
theorem norm_fugacity_touch {p : ℕ} (hp : 1 < p) (s : ℂ) :
    ‖RH.LeeYangPrimes.fugacity p s‖ = Real.exp (2 * touch ((p : ℝ) + 1) * (1 / 2 - s.re)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [RH.LeeYangPrimes.norm_fugacity (by omega), ← frequency_eq_touch hp1,
    Real.rpow_def_of_pos (by linarith)]

/-- The fugacity of a prime is on the Lee–Yang circle exactly on the critical line. -/
theorem fugacity_on_circle_iff {p : ℕ} (hp : 1 < p) (s : ℂ) :
    ‖RH.LeeYangPrimes.fugacity p s‖ = 1 ↔ s.re = 1 / 2 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have ht : 0 < 2 * touch ((p : ℝ) + 1) := by rw [← frequency_eq_touch hp1]; exact Real.log_pos hp1
  rw [norm_fugacity_touch hp, Real.exp_eq_one_iff]
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left ht.ne'
    linarith
  · intro h; rw [h]; ring

end RH.TouchStep
