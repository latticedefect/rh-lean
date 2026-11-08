import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace DesertOctavian.V169

/-- A finite set injecting into at most four integer coordinates in the raw
`12 * sqrt n` box has quadratic cardinality. Empty source types and zero axes
are allowed. -/
theorem card_le_box_four {A I : Type*} [Fintype A] [Fintype I]
    (f : A → I → ℤ) (hf : Function.Injective f)
    (hI : Fintype.card I ≤ 4) (n : ℕ) (hn : 1 ≤ n)
    (hbound : ∀ a i, |(f a i : ℝ)| ≤ 12 * Real.sqrt (n : ℝ)) :
    (Fintype.card A : ℝ) ≤ (27 : ℝ) ^ 4 * (n : ℝ) ^ 2 := by
  classical
  let M : ℕ := ⌈12 * Real.sqrt (n : ℝ)⌉₊
  let B : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hM : 12 * Real.sqrt (n : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hMlt : (M : ℝ) < 12 * Real.sqrt (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hmem (a : A) (i : I) : f a i ∈ B := by
    apply Finset.mem_Icc.mpr
    have hb := abs_le.mp ((hbound a i).trans hM)
    constructor
    · exact_mod_cast hb.1
    · exact_mod_cast hb.2
  let g : A → I → B := fun a i => ⟨f a i, hmem a i⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply hf
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have hcard : Fintype.card A ≤ (2 * M + 1) ^ Fintype.card I := by
    have hB : Fintype.card B = 2 * M + 1 := by
      simp only [Fintype.card_coe, B, Int.card_Icc]
      omega
    simpa only [Fintype.card_fun, hB] using Fintype.card_le_of_injective g hg
  have hs : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hside : (2 * M + 1 : ℕ) ≤ (27 : ℝ) * Real.sqrt (n : ℝ) := by
    push_cast
    linarith
  calc
    (Fintype.card A : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) ^ Fintype.card I := by
      exact_mod_cast hcard
    _ ≤ ((2 * M + 1 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 2 * M + 1 by omega)) hI
    _ ≤ ((27 : ℝ) * Real.sqrt (n : ℝ)) ^ 4 := by gcongr
    _ = (27 : ℝ) ^ 4 * (n : ℝ) ^ 2 := by
      rw [mul_pow]
      congr 1
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]

end DesertOctavian.V169
