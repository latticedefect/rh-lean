import RHClose.IntegrandBounds
import RHClose.QuadComposite
import RHClose.RuleData18

/-!
# Brick 4d: the quadrature of `∫₀⁴⁵ gᵢ gₗ (m − μ)` with an explicit error

`B_F(k) ≤ 21·k!·2^k` (`BF_le`: `M_b(c) ≤ (15/2)c!2^c`, `C(k,j)(k−j)! ≤ k!`, and `∑_j (11/20)^j ≤ 20/9`). With 120 panels of
half-width `3/16` on `[0, 45]` and the certified 18-point rule (`RuleData18`), `QuadComposite.composite_error` gives
**`|∫₀⁴⁵ gᵢgₗ(m−μ) − ∑_p (3/16)∑ⱼ ωⱼ (gᵢgₗ(m−μ))(c_p + (3/16)yⱼ)| ≤ 3/10¹⁴`** (`quad_entry`), uniformly in `i, l` and in
`0 < a ≤ 11/20`; the bound is `120·21·(3/16)·(2^{−60}∑_{k≤35}(3/8)^k + (3/8)^{36}(2/37 + 11/200)) ≈ 2.4·10⁻¹⁴`.
-/

namespace RHClose.QuadEntry

open Finset RHClose.IntegrandBounds RHClose.QuadComposite RHClose.RuleData18
open scoped Nat

noncomputable section

theorem Mb_le (c : ℕ) : Mb c ≤ 15 / 2 * (c ! : ℝ) * 2 ^ c := by
  rcases c with _ | c
  · simp [Mb]
  · simp only [Mb, Nat.succ_ne_zero, if_false]
    have hf : (1 : ℝ) ≤ ((c + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℝ) ≤ 2 ^ (c + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (c + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h7 : (7 / 10 : ℝ) ^ (c + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : ((c + 1)! : ℝ) * (4 ^ (c + 1 + 1) + 2) / 2 ^ (c + 1) =
        ((c + 1)! : ℝ) * (4 * 2 ^ (c + 1)) + ((c + 1)! : ℝ) * (2 / 2 ^ (c + 1)) := by
      rw [show (4 : ℝ) ^ (c + 1 + 1) = 4 * (2 ^ (c + 1)) ^ 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_succ]; ring_nf]
      field_simp
    have h3 : (2 : ℝ) / 2 ^ (c + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
    rw [e]
    have hfp : (0 : ℝ) ≤ ((c + 1)! : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hfp, mul_le_mul_of_nonneg_left h2 hfp]

theorem BF_le (k : ℕ) : BF k ≤ 21 * (k ! : ℝ) * 2 ^ k := by
  unfold BF
  have hterm : ∀ j ∈ range (k + 1), (k.choose j : ℝ) * (121 / 100 * (11 / 10) ^ j) * Mb (k - j) ≤
      121 / 100 * (15 / 2) * ((k ! : ℝ) * 2 ^ k) * (11 / 20) ^ j := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hc : (k.choose j : ℝ) * ((k - j)! : ℝ) ≤ (k ! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial hjk
      have : k.choose j * (k - j)! ≤ k ! := by
        rw [← h]; nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j), Nat.zero_le (k.choose j * (k - j)!)]
      exact_mod_cast this
    have hM := Mb_le (k - j)
    have hpow : (11 / 10 : ℝ) ^ j * 2 ^ (k - j) = 2 ^ k * (11 / 20) ^ j := by
      rw [show (11 / 10 : ℝ) ^ j = 2 ^ j * (11 / 20) ^ j by rw [← mul_pow]; norm_num,
        show (2 : ℝ) ^ k = 2 ^ j * 2 ^ (k - j) by rw [← pow_add]; congr 1; omega]
      ring
    calc (k.choose j : ℝ) * (121 / 100 * (11 / 10) ^ j) * Mb (k - j)
        ≤ (k.choose j : ℝ) * (121 / 100 * (11 / 10) ^ j) * (15 / 2 * ((k - j)! : ℝ) * 2 ^ (k - j)) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 121 / 100 * (15 / 2) * ((k.choose j : ℝ) * ((k - j)! : ℝ)) * ((11 / 10 : ℝ) ^ j * 2 ^ (k - j)) := by ring
      _ ≤ 121 / 100 * (15 / 2) * (k ! : ℝ) * ((11 / 10 : ℝ) ^ j * 2 ^ (k - j)) := by gcongr
      _ = 121 / 100 * (15 / 2) * ((k ! : ℝ) * 2 ^ k) * (11 / 20) ^ j := by rw [hpow]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hgeom : ∑ j ∈ range (k + 1), (11 / 20 : ℝ) ^ j ≤ 20 / 9 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (11 / 20) ^ (k + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  have hpos : (0 : ℝ) ≤ (k ! : ℝ) * 2 ^ k := by positivity
  calc 121 / 100 * (15 / 2) * ((k ! : ℝ) * 2 ^ k) * ∑ j ∈ range (k + 1), (11 / 20 : ℝ) ^ j
      ≤ 121 / 100 * (15 / 2) * ((k ! : ℝ) * 2 ^ k) * (20 / 9) := by gcongr
    _ ≤ 21 * (k ! : ℝ) * 2 ^ k := by nlinarith

/-- The quadrature sum. -/
def quadSum (a : ℝ) (i l : ℕ) : ℝ :=
  ∑ p ∈ range 120, 3 / 16 * ∑ j : Fin 18, rω j *
    (gfun a i * gfun a l * RHClose.MNode.mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry j)

/-- **The quadrature of `∫₀⁴⁵ gᵢgₗ(m−μ)`.** -/
theorem quad_entry {a : ℝ} (ha : 0 < a) (ha' : a ≤ 11 / 20) (i l : ℕ) :
    |(∫ τ in (0 : ℝ)..45, (gfun a i * gfun a l * RHClose.MNode.mmu) τ) - quadSum a i l| ≤ 3 / 10 ^ 14 := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (gfun a i * gfun a l * RHClose.MNode.mmu) :=
    ((contDiff_g a i).mul (contDiff_g a l)).mul contDiff_mmu
  have h45 : (2 * (120 : ℕ) * (3 / 16 : ℝ)) = 45 := by norm_num
  have hB : ∀ k ≤ 35 + 1, ∀ x ∈ Set.Icc (0 : ℝ) (2 * (120 : ℕ) * (3 / 16)),
      |iteratedDeriv k (gfun a i * gfun a l * RHClose.MNode.mmu) x| ≤ 21 * (k ! : ℝ) * 2 ^ k := by
    intro k _ x hx
    rw [h45] at hx
    exact (abs_iteratedDeriv_F_le ha ha' i l k hx.1 hx.2).trans (BF_le k)
  have hc := composite_error hF 120 35 (by norm_num : (0 : ℝ) ≤ 3 / 16) (fun k => 21 * (k ! : ℝ) * 2 ^ k) hB
    ry rω abs_ry_le (fun _ => 1 / 2 ^ 60) rule_defect
  rw [h45] at hc
  unfold quadSum
  refine hc.trans ?_
  unfold panelBound
  have hS := rule_S36
  have hsum : ∑ k ∈ range (35 + 1), 21 * (k ! : ℝ) * 2 ^ k * (3 / 16) ^ (k + 1) * (1 / 2 ^ 60) / k ! =
      21 * (3 / 16) / 2 ^ 60 * ∑ k ∈ range 36, (3 / 8 : ℝ) ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    rw [show (3 / 8 : ℝ) ^ k = 2 ^ k * (3 / 16) ^ k by rw [← mul_pow]; norm_num, pow_succ]
    field_simp
  rw [hsum]
  have hlast : 21 * ((35 + 1)! : ℝ) * 2 ^ (35 + 1) * (3 / 16) ^ (35 + 2) / ((35 + 1)! : ℝ) =
      21 * (3 / 16) * (3 / 8 : ℝ) ^ 36 := by
    have hk : ((35 + 1)! : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  rw [hlast]
  have hgeom : ∑ k ∈ range 36, (3 / 8 : ℝ) ^ k ≤ 8 / 5 := by
    rw [geom_sum_eq (by norm_num)]
    norm_num
  have hd : (0 : ℝ) ≤ 21 * (3 / 16) / 2 ^ 60 := by positivity
  calc (120 : ℕ) * (21 * (3 / 16) / 2 ^ 60 * ∑ k ∈ range 36, (3 / 8 : ℝ) ^ k +
        21 * (3 / 16) * (3 / 8 : ℝ) ^ 36 * (2 / ((35 : ℕ) + 2 : ℝ) + ∑ j : Fin 18, |rω j| * |ry j| ^ (35 + 1)))
      ≤ (120 : ℕ) * (21 * (3 / 16) / 2 ^ 60 * (8 / 5) + 21 * (3 / 16) * (3 / 8 : ℝ) ^ 36 * (2 / 37 + 11 / 200)) := by
        gcongr
        · norm_num
    _ ≤ 3 / 10 ^ 14 := by norm_num

end
end RHClose.QuadEntry

#print axioms RHClose.QuadEntry.Mb_le
#print axioms RHClose.QuadEntry.BF_le
#print axioms RHClose.QuadEntry.quad_entry
