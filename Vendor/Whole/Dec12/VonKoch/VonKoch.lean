-- MOVED from intake/raw/plans_2026-12-12/von_koch/VonKoch.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_OneSided_riemannHypothesis_of_oneSided_sharp
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Von Koch's door

`|ψ(x) − x| ≤ C √x (log x)²` for all large `x` gives `RiemannHypothesis`, and so does the same bound in the `lcm` form
`|log lcm(1, …, N) − N| ≤ C √N (log N)²` (the form of the Poincaré-sphere paper, p.22; the two forms are equivalent,
`lcmBound_iff_psiBound`). Both go through the sharp one-sided door `RH.OneSided.riemannHypothesis_of_oneSided_sharp`
(Landau's theorem for the prime sum), which needs much less: one side of `ψ(x) − x` bounded by `C x^(½ + ε)` for every
`ε > 0` (`riemannHypothesis_of_psi_sub_le`, `riemannHypothesis_of_sub_psi_le`).
-/

namespace RH.VonKoch

open Real Filter Finset
open scoped ArithmeticFunction

/-- Von Koch's bound in the `lcm` form: `|log lcm(1, …, N) − N| ≤ C √N (log N)²` for all large `N`. Input of
`riemannHypothesis_of_lcmBound`; RH-equivalent (von Koch), the converse is not built. -/
def LcmBound : Prop :=
  ∃ C X₀ : ℝ, ∀ N : ℕ, X₀ ≤ N → |Real.log (Nat.lcmUpto N) - N| ≤ C * Real.sqrt N * Real.log N ^ 2

/-- Von Koch's bound on Chebyshev's `ψ`: `|ψ(x) − x| ≤ C √x (log x)²` for all large `x`. Input of
`riemannHypothesis_of_psiBound`; RH-equivalent (von Koch), the converse is not built. -/
def PsiBound : Prop :=
  ∃ C X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → |Chebyshev.psi x - x| ≤ C * Real.sqrt x * Real.log x ^ 2

/-- `1 < log 3`. -/
theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- The two forms of von Koch's bound are the same: `log lcm(1, …, N) = ψ(N)` and `ψ(x) = ψ(⌊x⌋)`. -/
theorem lcmBound_iff_psiBound : LcmBound ↔ PsiBound := by
  constructor
  · rintro ⟨C, X₀, h⟩
    refine ⟨|C| + 1, max (X₀ + 1) 3, fun x hx => ?_⟩
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hxX : X₀ + 1 ≤ x := le_trans (le_max_left _ _) hx
    set N := ⌊x⌋₊ with hN
    have hx0 : 0 ≤ x := by linarith
    have hNle : (N : ℝ) ≤ x := Nat.floor_le hx0
    have hNlt : x < N + 1 := Nat.lt_floor_add_one x
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have hX₀N : X₀ ≤ N := by linarith
    have hpsi : Chebyshev.psi x = Real.log (Nat.lcmUpto N) := by
      rw [Chebyshev.psi_eq_psi_coe_floor, ← hN, Chebyshev.psi_eq_log_lcmUpto]
    have hb := h N hX₀N
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hlogle : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) hNle
    have hsq : Real.sqrt N ≤ Real.sqrt x := Real.sqrt_le_sqrt hNle
    have hsqx : 1 ≤ Real.sqrt x := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hlogx : 1 ≤ Real.log x :=
      le_trans one_lt_log_three.le (Real.log_le_log (by norm_num) hx3)
    have hmain : C * Real.sqrt N * Real.log N ^ 2 ≤ |C| * Real.sqrt x * Real.log x ^ 2 := by
      calc C * Real.sqrt N * Real.log N ^ 2 ≤ |C| * (Real.sqrt N * Real.log N ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (Real.sqrt x * Real.log x ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
            exact mul_le_mul hsq (pow_le_pow_left₀ hlogN hlogle 2) (by positivity) (by positivity)
        _ = |C| * Real.sqrt x * Real.log x ^ 2 := by ring
    have hone : 1 ≤ Real.sqrt x * Real.log x ^ 2 := by
      have : 1 ≤ Real.log x ^ 2 := one_le_pow₀ hlogx
      nlinarith
    calc |Chebyshev.psi x - x| = |(Real.log (Nat.lcmUpto N) - N) + (N - x)| := by rw [hpsi]; ring_nf
      _ ≤ |Real.log (Nat.lcmUpto N) - N| + |(N : ℝ) - x| := abs_add_le _ _
      _ ≤ C * Real.sqrt N * Real.log N ^ 2 + 1 := by
          gcongr
          rw [abs_le]; constructor <;> linarith
      _ ≤ |C| * Real.sqrt x * Real.log x ^ 2 + Real.sqrt x * Real.log x ^ 2 := by linarith
      _ = (|C| + 1) * Real.sqrt x * Real.log x ^ 2 := by ring
  · rintro ⟨C, X₀, h⟩
    refine ⟨C, X₀, fun N hN => ?_⟩
    have := h N hN
    rwa [Chebyshev.psi_eq_log_lcmUpto] at this

/-- The record's sharp error is `ψ(x) − ⌊x⌋`. -/
theorem err0_eq (x : ℝ) : RH.OneSided.err0 x = Chebyshev.psi x - ⌊x⌋₊ := by
  unfold RH.OneSided.err0 Chebyshev.psi
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp; omega
  rw [this]
  norm_num

/-- `(log x)² ≤ x^ε` for all large `x`, for each `ε > 0`. -/
theorem exists_log_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ^ 2 ≤ x ^ ε := by
  have h := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) hε).bound zero_lt_one).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hb, hx1⟩ := hX x hx
  have hxpos : 0 < x := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le ε)] at hb
  have h2 : Real.log x ^ (2 : ℝ) = Real.log x ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2] at hb
  exact le_trans (Real.le_norm_self _) hb

/-- `√x · x^ε = x^(½ + ε)` for `x > 0`. -/
theorem sqrt_mul_rpow {x ε : ℝ} (hx : 0 < x) : Real.sqrt x * x ^ ε = x ^ (1 / 2 + ε) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]

/-- Von Koch's bound gives the sharp door's input at the sign `σ = 1`: `ψ(x) − ⌊x⌋ ≤ C' x^(½ + ε)` for every `ε > 0`. -/
theorem err0_le_of_psiBound (h : PsiBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → 1 * RH.OneSided.err0 x ≤ C * x ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, X₀, hC⟩ := h
  obtain ⟨X₂, hX₂⟩ := exists_log_sq_le_rpow hε
  refine ⟨|C| + 1, max (max X₀ X₂) 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX₀ : X₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := by linarith
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hpsi := hC x hxX₀
  have hlog := hX₂ x hxX₂
  have hone : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hkey : C * Real.sqrt x * Real.log x ^ 2 ≤ |C| * x ^ (1 / 2 + ε) := by
    rw [← sqrt_mul_rpow hxpos]
    calc C * Real.sqrt x * Real.log x ^ 2 ≤ |C| * (Real.sqrt x * Real.log x ^ 2) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * (Real.sqrt x * x ^ ε) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          exact mul_le_mul_of_nonneg_left hlog hsq
  rw [one_mul, err0_eq]
  have := (abs_le.mp hpsi).2
  nlinarith [abs_nonneg C]

/-- **Von Koch's door.** `|ψ(x) − x| ≤ C √x (log x)²` for all large `x` gives RH. It applies the sharp one-sided door
`RH.OneSided.riemannHypothesis_of_oneSided_sharp` at the sign `σ = 1` (route: one-sided readers). -/
theorem riemannHypothesis_of_psiBound (h : PsiBound) : RiemannHypothesis :=
  RH.OneSided.riemannHypothesis_of_oneSided_sharp 1 (Or.inl rfl) (err0_le_of_psiBound h)

/-- **Von Koch's door in the `lcm` form** (the Poincaré-sphere paper's p.22): `|log lcm(1, …, N) − N| ≤ C √N (log N)²`
for all large `N` gives RH. -/
theorem riemannHypothesis_of_lcmBound (h : LcmBound) : RiemannHypothesis :=
  riemannHypothesis_of_psiBound (lcmBound_iff_psiBound.mp h)

/-- **One side from above suffices.** If `ψ(x) − x ≤ C x^(½ + ε)` for all large `x`, for every `ε > 0`, then RH. -/
theorem riemannHypothesis_of_psi_sub_le
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Chebyshev.psi x - x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine RH.OneSided.riemannHypothesis_of_oneSided_sharp 1 (Or.inl rfl) (fun ε hε => ?_)
  obtain ⟨C, X0, hC⟩ := h ε hε
  refine ⟨|C| + 1, max X0 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hC x (le_trans (le_max_left _ _) hx)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hone : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hpos : 0 ≤ x ^ (1 / 2 + ε) := by linarith
  rw [one_mul, err0_eq]
  nlinarith [le_abs_self C, abs_nonneg C]

/-- **One side from below suffices.** If `x − ψ(x) ≤ C x^(½ + ε)` for all large `x`, for every `ε > 0`, then RH. -/
theorem riemannHypothesis_of_sub_psi_le
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → x - Chebyshev.psi x ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine RH.OneSided.riemannHypothesis_of_oneSided_sharp (-1) (Or.inr rfl) (fun ε hε => ?_)
  obtain ⟨C, X0, hC⟩ := h ε hε
  refine ⟨C, max X0 0, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hC x (le_trans (le_max_left _ _) hx)
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  rw [err0_eq]
  linarith

end RH.VonKoch
