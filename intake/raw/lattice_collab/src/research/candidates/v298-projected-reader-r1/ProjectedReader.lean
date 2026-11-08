import WindowLPFindings

/-!
V298 source-only candidate. Exact ordinary-log projection of the V282 reader.
This module has not yet been compiled. The quantitative variance estimate,
combined arithmetic bound and conditional RH endpoint remain separate tasks.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V298

/-- Ordinary arithmetic mean on the literal half-open block. -/
def logMean (x w : ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, Real.log n) / (V282.blk x w).card

def ell (x w : ℝ) (n : ℕ) : ℝ := Real.log n - logMean x w

def variance (x w : ℝ) : ℝ := ∑ n ∈ V282.blk x w, (ell x w n)^2

def b (x w : ℝ) : ℝ :=
  (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) / variance x w

def ktilde (x w : ℝ) (n : ℕ) : ℝ := V282.kW x w n - b x w * ell x w n

def Dtilde (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ V282.blk x w, ktilde x w n * g n

/-- The literal all-epsilon two-width hypothesis; it is not asserted. -/
def ProjectedTwoWidthBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    |Dtilde x 2 V282.f| + |Dtilde x 4 V282.f| ≤ C * x ^ ε

def B0 : ℝ := 8192 * Real.log 4 / (Real.log (7 / 5 : ℝ))^2
def M0 : ℝ := 8 + B0 * Real.log 4
def J0 : ℝ := 6 + B0
def C0 : ℝ := 2 * M0 + 3 * J0

theorem ell_sum_zero (x w : ℝ) : ∑ n ∈ V282.blk x w, ell x w n = 0 := by
  by_cases he : V282.blk x w = ∅
  · simp [he]
  have hc : ((V282.blk x w).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  simp only [ell, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, logMean]
  field_simp
  ring

theorem ell_log_moment (x w : ℝ) :
    ∑ n ∈ V282.blk x w, ell x w n * Real.log n = variance x w := by
  calc
    _ = ∑ n ∈ V282.blk x w,
        ((ell x w n)^2 + logMean x w * ell x w n) := by
      apply Finset.sum_congr rfl
      intro n _
      dsimp [ell]
      ring
    _ = variance x w := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ell_sum_zero, mul_zero, add_zero]
      rfl

theorem variance_nonneg (x w : ℝ) : 0 ≤ variance x w :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Two distinct positive sample points already force a positive denominator. -/
theorem variance_pos_of_two {x w : ℝ} {m n : ℕ}
    (hm : m ∈ V282.blk x w) (hn : n ∈ V282.blk x w)
    (hm0 : 0 < (m : ℝ)) (hn0 : 0 < (n : ℝ)) (hmn : m ≠ n) :
    0 < variance x w := by
  by_contra h
  have hv : variance x w = 0 := le_antisymm (not_lt.mp h) (variance_nonneg x w)
  have hs : ∀ j ∈ V282.blk x w, (ell x w j)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (ell x w j))).mp hv
  have hmz : ell x w m = 0 := by nlinarith [hs m hm]
  have hnz : ell x w n = 0 := by nlinarith [hs n hn]
  have heq : Real.log (m : ℝ) = Real.log (n : ℝ) := by
    dsimp [ell] at hmz hnz
    linarith
  have hcast := Real.log_injOn_pos hm0 hn0 heq
  exact hmn (Nat.cast_injective hcast)

/-- Positivity for every allowed real endpoint, without rounding it first. -/
theorem variance_pos {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < variance x w := by
  have hx0 : 0 < x := by linarith
  have hw2 : 2 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hl : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hu : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hwidth : 2 * x ≤ w * x := mul_le_mul_of_nonneg_right hw2 hx0.le
  have hm : ⌈x⌉₊ ∈ V282.blk x w := (V282.mem_blk x w _).mpr ⟨hl, by linarith⟩
  have hn : ⌈x⌉₊ + 1 ∈ V282.blk x w := by
    apply (V282.mem_blk x w _).mpr
    push_cast
    constructor <;> linarith
  exact variance_pos_of_two hm hn (by linarith) (by push_cast; linarith) (by omega)

theorem ktilde_sum_zero {x : ℝ} (w : ℝ) (hx : 0 < x) :
    ∑ n ∈ V282.blk x w, ktilde x w n = 0 := by
  simp only [ktilde, Finset.sum_sub_distrib, ← Finset.mul_sum,
    V282.kW_sum_zero x w hx, ell_sum_zero, mul_zero, sub_zero]

theorem ktilde_log_moment_of_ne {x w : ℝ} (hv : variance x w ≠ 0) :
    ∑ n ∈ V282.blk x w, ktilde x w n * Real.log n = 0 := by
  simp only [ktilde, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [ell_log_moment, b, div_mul_cancel₀ _ hv, sub_self]

theorem ktilde_log_moment {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    ∑ n ∈ V282.blk x w, ktilde x w n * Real.log n = 0 :=
  ktilde_log_moment_of_ne (variance_pos hx hw).ne'

theorem Dtilde_const {x : ℝ} (w c : ℝ) (hx : 0 < x) :
    Dtilde x w (fun _ => c) = 0 := by
  rw [Dtilde, ← Finset.sum_mul, ktilde_sum_zero w hx, zero_mul]

theorem Dtilde_sub (x w : ℝ) (f g : ℕ → ℝ) :
    Dtilde x w (fun n => f n - g n) = Dtilde x w f - Dtilde x w g := by
  simp only [Dtilde, mul_sub, Finset.sum_sub_distrib]

theorem Dtilde_f_eq_vonMangoldt {x : ℝ} (w : ℝ) (hx : 0 < x) :
    Dtilde x w V282.f = Dtilde x w ArithmeticFunction.vonMangoldt := by
  unfold V282.f
  rw [Dtilde_sub, Dtilde_const w 1 hx, sub_zero]

end DesertTargetAudit.V298
