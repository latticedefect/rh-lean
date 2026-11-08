import FullConvolutionInverse
import WindowLPFindings

/-! Literal real-parent cutoff and full finite lower-column support. -/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V295

def E (x : ℝ) : ℕ := ⌊Real.sqrt x⌋₊
def Q (x w : ℝ) : ℕ := ⌈w * x / ((E x : ℝ) + 1)⌉₊ - 1

def lowerColumn (x w : ℝ) (q : ℕ) : ℝ :=
  ∑ m ∈ Ico (E x + 1) ⌈w * x⌉₊ with q * m ∈ V282.blk x w,
    V282.kW x w (q * m) * F_E (E x) m

def fullWeighted (x w : ℝ) : ℝ :=
  V282.deltaW x w (fun n => (vonMangoldt * F_E (E x)) n)

theorem E_le_sqrt (x : ℝ) : (E x : ℝ) ≤ Real.sqrt x :=
  Nat.floor_le (Real.sqrt_nonneg x)

theorem sqrt_lt_E_add_one (x : ℝ) : Real.sqrt x < (E x : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem sixteen_le_E {x : ℝ} (hx : 256 ≤ x) : 16 ≤ E x := by
  apply Nat.le_floor
  exact Real.le_sqrt_of_sq_le (by norm_num; exact hx)

theorem lower_support_bounds {x w : ℝ} {q m : ℕ}
    (hq : 1 ≤ q) (hm : E x < m) (hmem : q * m ∈ V282.blk x w) :
    m < ⌈w * x⌉₊ ∧ q ≤ Q x w := by
  have hu := (V282.mem_blk x w (q * m)).mp hmem
  have hmq : m ≤ q * m := by
    calc m = 1 * m := by simp
         _ ≤ q * m := Nat.mul_le_mul_right m hq
  have hmUpper : (m : ℝ) < w * x :=
    lt_of_le_of_lt (by exact_mod_cast hmq) hu.2
  have hmLower : (E x : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (show E x + 1 ≤ m by omega)
  have hd : 0 < (E x : ℝ) + 1 := by positivity
  have hqRatio : (q : ℝ) < w * x / ((E x : ℝ) + 1) := by
    apply (lt_div_iff₀ hd).mpr
    calc (q : ℝ) * ((E x : ℝ) + 1) ≤ (q : ℝ) * m :=
           mul_le_mul_of_nonneg_left hmLower (Nat.cast_nonneg q)
         _ < w * x := by exact_mod_cast hu.2
  have hqc := Nat.lt_ceil.mpr hqRatio
  exact ⟨Nat.lt_ceil.mpr hmUpper, by unfold Q; omega⟩

/-- The finite interval in `lowerColumn` discards no m from its paper support. -/
theorem lower_support_exact (x w : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    {m : ℕ | E x < m ∧ q * m ∈ V282.blk x w} =
      ↑((Ico (E x + 1) ⌈w * x⌉₊).filter (fun m => q * m ∈ V282.blk x w)) := by
  ext m
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · intro hm
    exact ⟨⟨by omega, (lower_support_bounds hq hm.1 hm.2).1⟩, hm.2⟩
  · rintro ⟨⟨hm, _⟩, hb⟩
    exact ⟨by omega, hb⟩

theorem Q_lt_ratio {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (Q x w : ℝ) < w * x / ((E x : ℝ) + 1) := by
  have ht : 0 < w * x / ((E x : ℝ) + 1) := by positivity
  have hc : 0 < ⌈w * x / ((E x : ℝ) + 1)⌉₊ := Nat.ceil_pos.mpr ht
  apply Nat.lt_ceil.mp
  unfold Q
  omega

theorem Q_lt_four_sqrt {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    (Q x w : ℝ) < 4 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by rcases hw with rfl | rfl <;> norm_num
  have hw4 : w ≤ 4 := by rcases hw with rfl | rfl <;> norm_num
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2 := Real.sq_sqrt hx0.le
  have he := sqrt_lt_E_add_one x
  have hd : 0 < (E x : ℝ) + 1 := by positivity
  apply (Q_lt_ratio hx0 hw0).trans
  apply (div_lt_iff₀ hd).mpr
  have hwx : w * x ≤ 4 * x := mul_le_mul_of_nonneg_right hw4 hx0.le
  nlinarith [mul_pos hs (sub_pos.mpr he)]

theorem four_sqrt_lt_parent {x : ℝ} (hx : 256 ≤ x) : 4 * Real.sqrt x < x := by
  have hs : 16 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  have hs2 := Real.sq_sqrt (show 0 ≤ x by linarith)
  nlinarith

theorem strict_descent_support {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    (Q x w : ℝ) < 4 * Real.sqrt x ∧ 4 * Real.sqrt x < x :=
  ⟨Q_lt_four_sqrt hx hw, four_sqrt_lt_parent hx⟩

end DesertTargetAudit.V295
