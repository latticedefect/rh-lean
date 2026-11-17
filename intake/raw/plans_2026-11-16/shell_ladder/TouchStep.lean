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
import Theorems.Thm_RH_DLadder_rE8_eq
import Theorems.Thm_RH_FoldOrbits_spinAxis_eight
import Theorems.Thm_RH_Connect_Octavians_Omega_e8_distribution
import Definitions.Def_RH_Widen_WidenHammer
import Theorems.Thm_RH_Hammer_WidenHammer_widen_iff_dilation
import Theorems.Thm_RH_Hammer_WidenHammer_weilForm_step_eq
import Theorems.Thm_RH_Hammer_WidenHammer_arch_drop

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

The last section reads the shells of `E₈` in the same quantities: a root meets 126 roots at 90° and 56 at 60°; the
shell of a prime `p` holds `240 · e^{3τ} · 2 cosh(3τ)` vectors, `τ` the touch angle of rung `p + 1` and 3 the gap between
the horizons of rung 8; and the Hecke value `σ₃(p)` is `e^{3τ}(x³ − 3x)` with `x = 2 cosh τ`, twice the mass-to-spin
ratio that the touch equation gives. These are statements about the photon of rung 8; no door applies them.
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

/-! ## The shells of `E₈` in the same quantities: roots, the touch equation, Hecke values -/

/-- The touch equation of rung `p + 1`: its spin `√p/2` times `cosh` of the touch angle is its mass `(p + 1)/4`. So
`2 cosh(touch (p + 1))` is twice the mass-to-spin ratio of that rung. -/
theorem touch_equation {p : ℕ} (hp : 1 < p) :
    Real.sqrt p / 2 * Real.cosh (touch ((p : ℝ) + 1)) = ((p : ℝ) + 1) / 4 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h := ergospheres_touch (D := (p : ℝ) + 1) (by linarith)
  rwa [add_sub_cancel_right] at h

/-- The rung-8 Kerr black hole, the rung of `E₈`, has horizons `7/2` and `½`: the gap between them is 3. -/
theorem rung8_gap :
    rp (8 / 4) (Real.sqrt (8 - 1) / 2) - rm (8 / 4) (Real.sqrt (8 - 1) / 2) = 3 := by
  obtain ⟨h1, h2⟩ := foldKerr_horizons (D := 8) (by norm_num)
  rw [h1, h2, RH.FoldOrbits.spinAxis_eight]; norm_num

/-- A root of `E₈` meets 126 roots at 90° and 56 at 60° (pairings 0 and 1): the interactions that fill the shells of 2
and of 3. -/
theorem root_interactions : ∀ u ∈ RH.Connect.Octavians.Omega,
    (RH.Connect.Octavians.pairings u).count 0 = 126 ∧ (RH.Connect.Octavians.pairings u).count 1 = 56 := by
  intro u hu
  have h := RH.Connect.Octavians.Omega_e8_distribution u hu
  simp only [List.cons.injEq] at h
  exact ⟨h.2.2.1, h.2.1⟩

/-- At a prime `p` the photon's Hecke value on rung 8, `σ₃(p) = 1 + p³`, is `e^{3τ} · 2 cosh(3τ)`, with `τ` the touch
angle of rung `p + 1` and 3 the gap between the horizons of rung 8. -/
theorem e8_hecke_frequency {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 3 p : ℕ) : ℝ) =
      Real.exp (3 * touch ((p : ℝ) + 1)) * (2 * Real.cosh (3 * touch ((p : ℝ) + 1))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : touch ((p : ℝ) + 1) = Real.log p / 2 := by rw [touch_eq (by linarith), add_sub_cancel_right]
  have hσ : ArithmeticFunction.sigma 3 p = p ^ 3 + 1 := by
    rw [ArithmeticFunction.sigma_apply, hp.sum_divisors]; simp
  rw [hσ, ht, Real.cosh_eq]
  have hE : Real.exp (3 * (Real.log p / 2)) * Real.exp (3 * (Real.log p / 2)) = (p : ℝ) ^ 3 := by
    rw [← Real.exp_add,
      show 3 * (Real.log p / 2) + 3 * (Real.log p / 2) = ((3 : ℕ) : ℝ) * Real.log p by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hp0]
  have hE' : Real.exp (3 * (Real.log p / 2)) * Real.exp (-(3 * (Real.log p / 2))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  push_cast
  linear_combination (-1 : ℝ) * hE - hE'

/-- The number of vectors of `E₈` on the shell of a prime `p` is the number of roots, 240, times
`e^{3τ} · 2 cosh(3τ)`. -/
theorem e8_shell_touch {p : ℕ} (hp : p.Prime) :
    (RH.DLadder.rE8 p : ℝ) =
      240 * (Real.exp (3 * touch ((p : ℝ) + 1)) * (2 * Real.cosh (3 * touch ((p : ℝ) + 1)))) := by
  rw [RH.DLadder.rE8_eq p hp.one_lt.le, ← e8_hecke_frequency hp]; push_cast; ring

/-- The Hecke value on rung 8 at a prime is `e^{3τ}` times the cubic `x³ − 3x` of `x = 2 cosh τ`, twice the
mass-to-spin ratio of rung `p + 1` (`touch_equation`). -/
theorem e8_hecke_cubic {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 3 p : ℕ) : ℝ) = Real.exp (3 * touch ((p : ℝ) + 1)) *
      ((2 * Real.cosh (touch ((p : ℝ) + 1))) ^ 3 - 3 * (2 * Real.cosh (touch ((p : ℝ) + 1)))) := by
  rw [e8_hecke_frequency hp, Real.cosh_three_mul]; ring

/-- The interaction counts against the shell counts: `E₈` has 240 roots, the shell of 2 holds `240 · 126 / 14` vectors
and the shell of 3 holds `240 · 56 / 2`. The divisors 14 and 2 are not derived from the roots here. -/
theorem roots_to_shells :
    RH.DLadder.rE8 1 = 240 ∧ RH.DLadder.rE8 2 * 14 = 240 * 126 ∧ RH.DLadder.rE8 3 * 2 = 240 * 56 := by
  have h1 : ArithmeticFunction.sigma 3 1 = 1 := by decide
  have h2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
  have h3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [RH.DLadder.rE8_eq 1 le_rfl, h1]
  · rw [RH.DLadder.rE8_eq 2 (by norm_num), h2]
  · rw [RH.DLadder.rE8_eq 3 (by norm_num), h3]

/-- The two ends of the chain at the primes 2 and 3: the 90° count over 14 and the 60° count over 2 are the cubic of
the touch equation. -/
theorem chain_two_three :
    ((126 : ℝ) / 14 = Real.exp (3 * touch ((2 : ℕ) + 1)) *
        ((2 * Real.cosh (touch ((2 : ℕ) + 1))) ^ 3 - 3 * (2 * Real.cosh (touch ((2 : ℕ) + 1))))) ∧
    ((56 : ℝ) / 2 = Real.exp (3 * touch ((3 : ℕ) + 1)) *
        ((2 * Real.cosh (touch ((3 : ℕ) + 1))) ^ 3 - 3 * (2 * Real.cosh (touch ((3 : ℕ) + 1))))) := by
  have h2 : ArithmeticFunction.sigma 3 2 = 9 := by decide
  have h3 : ArithmeticFunction.sigma 3 3 = 28 := by decide
  constructor
  · rw [← e8_hecke_cubic Nat.prime_two, h2]; norm_num
  · rw [← e8_hecke_cubic Nat.prime_three, h3]; norm_num

/-! ## The step as a dilation by the ratio of touch angles -/

/-- The stretch from rung `n + 1` to rung `n + 2`: the ratio of their touch angles is `log(n + 1)/log n`, the factor
of the dilation step. -/
theorem touch_ratio {n : ℕ} (hn : 2 ≤ n) :
    touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1) = Real.log ((n : ℝ) + 1) / Real.log n := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [touch_eq (by linarith), touch_eq (by linarith),
    show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring, add_sub_cancel_right]
  field_simp

/-- The stretch is more than 1: the next rung's touch angle is larger. -/
theorem one_lt_touch_ratio {n : ℕ} (hn : 2 ≤ n) : 1 < touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  rw [touch_ratio hn, one_lt_div hlog]
  exact Real.log_lt_log (by linarith) (by linarith)

/-- Compressing by the stretch brings a window of rung `n + 2` back inside the touch angle of rung `n + 1`: if `g` is a
window of level `n + 1` then `w ↦ g(λw)`, `λ` the ratio of touch angles, is a window of level `n`. -/
theorem isWindow_compress {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    IsWindow (n : ℝ) (fun w => g (touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1) * w)) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlam : 0 < touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1) := lt_trans one_pos (one_lt_touch_ratio hn)
  refine ⟨hg.smooth.comp (contDiff_const.mul contDiff_id), fun w => ?_, fun w hw => ?_⟩
  · show g (_ * -w) = g (_ * w)
    rw [mul_neg, hg.even]
  · apply hg.support
    rw [abs_mul, abs_of_pos hlam, touch_ratio hn]
    have : Real.log ((n : ℝ) + 1) / Real.log n * (Real.log n / 2) = Real.log ((n : ℝ) + 1) / 2 := by
      field_simp
    rw [← this]
    exact mul_lt_mul_of_pos_left hw (div_pos (Real.log_pos (by linarith)) hlog)

/-- The residual of the step at stretch `λ`: the archimedean term at the compressed frequency `u/λ` minus twice the
prime sum at the compressed points `log m/λ`, on the compressed window. -/
noncomputable def stepResidual (lam : ℝ) (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ u in Set.Ioi (0:ℝ), cosTransform (fun w => g (lam * w)) u ^ 2 * archKernel (u / lam))
    - 2 * RH.Thesis.Fib.combAt lam ((n : ℝ) + 1) (fun w => g (lam * w))

/-- On a pole-free window of rung `n + 2` the Weil form of level `n` is the stretch times the residual at that
stretch. -/
theorem weilForm_eq_stretch_residual {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hM : poleMoment g = 0) :
    weilForm (n : ℝ) g = touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1) *
      stepResidual (touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1)) n g := by
  rw [touch_ratio hn]
  exact RH.Hammer.WidenHammer.weilForm_step_eq n hn g hg hM

/-- The stretch lowers the archimedean kernel: at the compressed frequency it is at most its value at the frequency. -/
theorem arch_drop_touch {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    archKernel (u / (touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1))) ≤ archKernel u :=
  RH.Hammer.WidenHammer.arch_drop _ u (one_lt_touch_ratio hn).le hu

/-- Under the stretch the top term sits at the edge: the point of `n + 1`, compressed, is `log n`, twice the touch
angle of rung `n + 1`. -/
theorem top_point_at_edge {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) + 1) / (touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1)) = 2 * touch ((n : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  rw [touch_ratio hn, ← frequency_eq_touch (by linarith)]
  field_simp

/-- **The Riemann hypothesis is the non-negativity of the residual of every stretch.** RH holds exactly when, for
every `n ≥ 2`, positivity on the pole-free windows of level `n` gives a non-negative residual, at the stretch
`touch (n + 2)/touch (n + 1)`, on every pole-free window of level `n + 1`. The open input is that non-negativity. -/
theorem rh_iff_stretch_residual :
    _root_.RiemannHypothesis ↔ ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        0 ≤ stepResidual (touch ((n : ℝ) + 2) / touch ((n : ℝ) + 1)) n g := by
  rw [← RH.ConnectLeeYang.widen_core_iff_riemannHypothesis]
  constructor
  · intro H n hn hpf g hg hM
    have h := (RH.Hammer.WidenHammer.widen_iff_dilation n hn).mp (H n hn hpf) g hg hM
    rw [touch_ratio hn]
    exact h
  · intro H n hn hpf
    refine (RH.Hammer.WidenHammer.widen_iff_dilation n hn).mpr (fun g hg hM => ?_)
    have h := H n hn hpf g hg hM
    rw [touch_ratio hn] at h
    exact h

end RH.TouchStep
