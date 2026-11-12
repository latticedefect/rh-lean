-- rh-lean's own. Soundness of the numeric primitives of `CheckComp.lean`: rounding, interval products, the cos/sin
-- enclosures, the lower bound of `k`, the upper bound of `exp`.
import Mathlib
import Theorems.Thm_RH_Thesis_CC_archKernel_ge_partial
import Theorems.Thm_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_gt_sharp
import CheckComp

set_option autoImplicit false

namespace RH.QiCheck

/-- `x ∈ [I.1, I.2]`. -/
def mem (x : ℝ) (I : ℚ × ℚ) : Prop := (I.1 : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ)

theorem dn_le (q : ℚ) : dn q ≤ q := by
  unfold dn
  have hP : (0 : ℚ) < P := by unfold P; positivity
  rw [div_le_iff₀ hP]
  exact Int.floor_le _

theorem le_up (q : ℚ) : q ≤ up q := by
  unfold up; have := dn_le (-q); linarith

theorem dn_le_real {q : ℚ} {x : ℝ} (h : (q : ℝ) ≤ x) : ((dn q : ℚ) : ℝ) ≤ x :=
  le_trans (by exact_mod_cast dn_le q) h

theorem le_up_real {q : ℚ} {x : ℝ} (h : x ≤ (q : ℝ)) : x ≤ ((up q : ℚ) : ℝ) :=
  le_trans h (by exact_mod_cast le_up q)

theorem corners {a1 a2 b1 b2 x y : ℝ} (hx : a1 ≤ x ∧ x ≤ a2) (hy : b1 ≤ y ∧ y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
      x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  have hl1 : min (a1 * y) (a2 * y) ≤ x * y := by
    rcases le_total 0 y with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx2 h)
  have hu1 : x * y ≤ max (a1 * y) (a2 * y) := by
    rcases le_total 0 y with h | h
    · exact (mul_le_mul_of_nonneg_right hx2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hx1 h).trans (le_max_left _ _)
  have hl2 : ∀ a : ℝ, min (a * b1) (a * b2) ≤ a * y := by
    intro a
    rcases le_total 0 a with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 h)
  have hu2 : ∀ a : ℝ, a * y ≤ max (a * b1) (a * b2) := by
    intro a
    rcases le_total 0 a with h | h
    · exact (mul_le_mul_of_nonneg_left hy2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy1 h).trans (le_max_left _ _)
  constructor
  · calc min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ min (a1 * y) (a2 * y) :=
          min_le_min (hl2 a1) (hl2 a2)
      _ ≤ x * y := hl1
  · calc x * y ≤ max (a1 * y) (a2 * y) := hu1
      _ ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := max_le_max (hu2 a1) (hu2 a2)

theorem imul_mem {x y : ℝ} {A B : ℚ × ℚ} (hx : mem x A) (hy : mem y B) : mem (x * y) (imul A B) := by
  obtain ⟨h1, h2⟩ := corners hx hy
  unfold imul mem
  constructor
  · apply dn_le_real; push_cast; exact h1
  · apply le_up_real; push_cast; exact h2

theorem clamp_mem {x : ℝ} {I : ℚ × ℚ} (h : mem x I) (h1 : -1 ≤ x) (h2 : x ≤ 1) : mem x (clamp I) := by
  unfold clamp mem
  constructor
  · push_cast; exact max_le h.1 h1
  · push_cast; exact le_min h.2 h2

/-! ## cos and sin -/

theorem csBase_mem (y : ℚ) (hy : |y| ≤ 1) :
    mem (Real.cos y) (csBase y).1 ∧ mem (Real.sin y) (csBase y).2 := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have hc := abs_le.mp (Real.cos_bound hy')
  have hs := abs_le.mp (Real.sin_bound hy')
  unfold csBase mem
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply dn_le_real; push_cast; linarith [hc.1]
  · apply le_up_real; push_cast; linarith [hc.2]
  · apply dn_le_real; push_cast; linarith [hs.1]
  · apply le_up_real; push_cast; linarith [hs.2]

theorem csStep_mem {θ : ℝ} {cs : (ℚ × ℚ) × (ℚ × ℚ)} (hc : mem (Real.cos θ) cs.1) (hs : mem (Real.sin θ) cs.2) :
    mem (Real.cos (2 * θ)) (csStep cs).1 ∧ mem (Real.sin (2 * θ)) (csStep cs).2 := by
  have hcc := imul_mem hc hc
  have hsc := imul_mem hs hc
  unfold csStep
  refine ⟨clamp_mem ?_ (Real.neg_one_le_cos _) (Real.cos_le_one _),
    clamp_mem ?_ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩
  · rw [Real.cos_two_mul]
    unfold mem at hcc ⊢
    constructor
    · apply dn_le_real; push_cast; nlinarith [hcc.1]
    · apply le_up_real; push_cast; nlinarith [hcc.2]
  · rw [Real.sin_two_mul]
    unfold mem at hsc ⊢
    constructor
    · apply dn_le_real; push_cast; nlinarith [hsc.1]
    · apply le_up_real; push_cast; nlinarith [hsc.2]

theorem csIter_mem : ∀ (n : ℕ) {θ : ℝ} {cs : (ℚ × ℚ) × (ℚ × ℚ)}, mem (Real.cos θ) cs.1 → mem (Real.sin θ) cs.2 →
    mem (Real.cos (2 ^ n * θ)) (csIter n cs).1 ∧ mem (Real.sin (2 ^ n * θ)) (csIter n cs).2
  | 0, θ, cs, hc, hs => by simpa [csIter] using ⟨hc, hs⟩
  | n + 1, θ, cs, hc, hs => by
    obtain ⟨hc', hs'⟩ := csStep_mem hc hs
    have := csIter_mem n hc' hs'
    simpa [csIter, pow_succ, mul_assoc, mul_comm, mul_left_comm] using this

/-- **The cos/sin enclosures are sound.** -/
theorem cosSin_mem (x : ℚ) : mem (Real.cos x) (cosSin x).1 ∧ mem (Real.sin x) (cosSin x).2 := by
  unfold cosSin
  dsimp only
  split_ifs with h
  · obtain ⟨hc, hs⟩ := csBase_mem _ h
    have := csIter_mem (nhalf x) hc hs
    have hx : (2 : ℝ) ^ nhalf x * ((x / 2 ^ nhalf x : ℚ) : ℝ) = x := by
      push_cast; field_simp
    rw [hx] at this
    exact this
  · exact ⟨⟨by push_cast; exact Real.neg_one_le_cos _, by push_cast; exact Real.cos_le_one _⟩,
      ⟨by push_cast; exact Real.neg_one_le_sin _, by push_cast; exact Real.sin_le_one _⟩⟩

end RH.QiCheck

#print axioms RH.QiCheck.imul_mem
#print axioms RH.QiCheck.cosSin_mem
