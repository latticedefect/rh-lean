import RHClose.NodeValue
import RHClose.MNode
import RHClose.RuleData18
import RHClose.MomentTable192
import RHClose.IntegrandBounds
import RHClose.HValue

/-!
# Brick 4d: node data at the 2 160 rule nodes

Node `(p, j)`, `p < 120`, `j < 18`: `τ = nodeP/2^68`, `nodeP = 3((2p+1)2^64 + Yⱼ)`, i.e. `τ = (2p+1)·3/16 + (3/16)yⱼ`
(`node_tau`), `0 ≤ τ ≤ 45` (`node_le`). Values and error counts:
* `gv p j i = gVal 192 (tList 160 (a₋·nodeP) (10²⁴·2^68) 90) row_i` at `u₀ = a₋τ`, and
  **`|gᵢ(τ) − a₋·gv/2^160| ≤ ge/2^160`** (`g_node`), `ge = gErr + ⌊3|gv|/10²⁴⌋ + 1 + Kc` — the factor `a ∈ [a₋, a₊]`,
  the Lipschitz term `τ|a − a₋| ≤ 135/10²⁴` and the truncation `tailCos 1 25 90` folded into `Kc = 162774744857729312514935400`;
* `mv p j = Mval nodeP 2^68`, **`|(m − μ)(τ) − mv/2^200| ≤ me/2^200`** (`m_node`).
-/

namespace RHClose.NodeData

open Finset RHClose.NodeTransform RHClose.NodeValue RHClose.RuleData18 RHClose.MomentTable192
open RHClose.IntegrandBounds RHClose.MNode RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open RHClose.MomentTable192Data RHClose.LegendreBlock
open scoped Nat RealInnerProductSpace

def nodeZ (p j : ℕ) : ℤ := 3 * ((2 * p + 1) * 2 ^ 64 + YN.getD j 0)

def nodeP (p j : ℕ) : ℕ := (nodeZ p j).toNat

theorem nodeZ_nonneg (p j : ℕ) (hj : j < 18) : 0 ≤ nodeZ p j := by
  have h := ynode_ok j hj
  unfold nodeZ
  have := (abs_le.mp h).1
  nlinarith

theorem nodeP_cast (p j : ℕ) (hj : j < 18) : (nodeP p j : ℝ) = 3 * ((2 * p + 1) * 2 ^ 64 + (YN.getD j 0 : ℝ)) := by
  unfold nodeP
  have h := nodeZ_nonneg p j hj
  rw [show ((nodeZ p j).toNat : ℝ) = ((nodeZ p j : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg h]
  unfold nodeZ; push_cast; ring

theorem node_tau (p j : ℕ) (hj : j < 18) :
    (nodeP p j : ℝ) / 2 ^ 68 = (2 * p + 1) * (3 / 16) + 3 / 16 * ry ⟨j, hj⟩ := by
  rw [nodeP_cast p j hj]; unfold ry; field_simp; ring

theorem node_le (p j : ℕ) (hp : p < 120) (hj : j < 18) :
    0 ≤ (nodeP p j : ℝ) / 2 ^ 68 ∧ (nodeP p j : ℝ) / 2 ^ 68 ≤ 45 := by
  rw [node_tau p j hj]
  have hy := abs_le.mp (abs_ry_le ⟨j, hj⟩)
  have hp' : (p : ℝ) ≤ 119 := by exact_mod_cast Nat.lt_succ_iff.mp hp
  have hp0 : (0 : ℝ) ≤ p := p.cast_nonneg
  constructor <;> nlinarith [hy.1, hy.2]

theorem nodeP_le (p j : ℕ) (hp : p < 120) (hj : j < 18) : nodeP p j ≤ 45 * 2 ^ 68 := by
  have h := (node_le p j hp hj).2
  rw [div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

def QN : ℕ := 2 ^ 68

def Kc : ℕ := 162774744857729312514935400

def gv (p j i : ℕ) : ℤ :=
  gVal 192 (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90) (rowsT.getD i [])

def ge (p j i : ℕ) : ℕ :=
  gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90) (rowsT.getD i []) +
    3 * (gv p j i).natAbs / 10 ^ 24 + 1 + Kc

def mv (p j : ℕ) : ℤ := Mval (nodeP p j) QN

def me (p j : ℕ) : ℕ := Merr (nodeP p j) QN

noncomputable section

/-- The half-width `a = halfWidth(2.99)`. -/
abbrev aw : ℝ := halfWidth (299 / 100)

theorem aw_bounds : (RHClose.HValue.ALO : ℝ) / 10 ^ 24 ≤ aw ∧ aw ≤ (RHClose.HValue.AHI : ℝ) / 10 ^ 24 := by
  have := RHClose.CertifiedConstants24.halfWidth_299_bounds
  unfold RHClose.HValue.ALO RHClose.HValue.AHI; push_cast; exact this

theorem Kc_bound : (11 / 20 : ℝ) * (3 / 2 * (2 * (2 * (25 : ℝ) ^ (2 * 90) / ((2 * 90)! : ℝ))) + 3 / 2 * 1 * (45 * (3 / 10 ^ 24))) ≤
    (Kc : ℝ) / 2 ^ 160 := by
  unfold Kc
  norm_num [Nat.factorial]

/-- The truncation constant. -/
theorem tailCos_25_le : tailCos 1 25 90 ≤ 2 * (2 * (25 : ℝ) ^ (2 * 90) / ((2 * 90)! : ℝ)) := by
  have e : tailCos 1 25 90 = Real.sqrt 2 * (2 * (25 : ℝ) ^ (2 * 90) / ((2 * 90)! : ℝ)) := by
    unfold tailCos; rw [mul_one, mul_one]
  rw [e]
  have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem a_gap : (RHClose.HValue.AHI : ℝ) / 10 ^ 24 - (RHClose.HValue.ALO : ℝ) / 10 ^ 24 = 3 / 10 ^ 24 := by
  unfold RHClose.HValue.AHI RHClose.HValue.ALO; norm_num

/-- **A node value of `gᵢ`.** -/
theorem g_node (p j i : ℕ) (hp : p < 120) (hj : j < 18) (hi : i < 45) :
    |gfun aw i ((nodeP p j : ℝ) / 2 ^ 68) - (RHClose.HValue.ALO : ℝ) / 10 ^ 24 * ((gv p j i : ℝ) / 2 ^ 160)| ≤
      (ge p j i : ℝ) / 2 ^ 160 := by
  obtain ⟨a1, a2⟩ := aw_bounds
  obtain ⟨t0, t45⟩ := node_le p j hp hj
  have ha : 0 < aw := lt_of_lt_of_le (by unfold RHClose.HValue.ALO; positivity) a1
  have ha' : aw ≤ 11 / 20 := (RHClose.BandHypotheses299.halfWidth_299_lt).le
  have hgap := a_gap
  have hQ' : 0 < 10 ^ 24 * QN := by unfold QN; positivity
  have hu : ((RHClose.HValue.ALO * nodeP p j : ℕ) : ℝ) / ((10 ^ 24 * QN : ℕ) : ℝ) =
      (RHClose.HValue.ALO : ℝ) / 10 ^ 24 * ((nodeP p j : ℝ) / 2 ^ 68) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; unfold QN
    rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp
  have hU : ((RHClose.HValue.ALO * nodeP p j : ℕ) : ℝ) / ((10 ^ 24 * QN : ℕ) : ℝ) ≤ 25 := by
    rw [hu]
    have : (RHClose.HValue.ALO : ℝ) / 10 ^ 24 ≤ 11 / 20 := by unfold RHClose.HValue.ALO; norm_num
    nlinarith [this, t45, t0]
  have hJ : (25 : ℝ) ^ 2 ≤ ((2 * (90 : ℕ) + 1) * (2 * (90 : ℕ) + 2) : ℝ) / 2 := by norm_num
  have hmain := abs_g_sub_node_le 160 192 ha t0 hQ' i 90 hU hJ (rowsT.getD i []) (length_rowsT i hi)
    (fun k hk => getD_rowsT i hi k hk)
  have hc : Real.sqrt (2 / (4 * (i : ℝ) + 1)) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  have hs23 : Real.sqrt (2 / 3) ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hlip : |aw * ((nodeP p j : ℝ) / 2 ^ 68) - ((RHClose.HValue.ALO * nodeP p j : ℕ) : ℝ) / ((10 ^ 24 * QN : ℕ) : ℝ)| ≤
      45 * (3 / 10 ^ 24) := by
    rw [hu, ← sub_mul, abs_mul, abs_of_nonneg t0]
    have : |aw - (RHClose.HValue.ALO : ℝ) / 10 ^ 24| ≤ 3 / 10 ^ 24 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (aw - (RHClose.HValue.ALO : ℝ) / 10 ^ 24)]
  have htc := tailCos_25_le
  have htc0 : 0 ≤ tailCos 1 25 90 := tailCos_nonneg zero_le_one (by norm_num) 90
  have hgE0 : (0 : ℝ) ≤ (gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90)
      (rowsT.getD i []) : ℝ) / 2 ^ 160 := by positivity
  have hinner : Real.sqrt (2 / (4 * (i : ℝ) + 1)) * tailCos 1 25 90 +
      Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) *
        |aw * ((nodeP p j : ℝ) / 2 ^ 68) - ((RHClose.HValue.ALO * nodeP p j : ℕ) : ℝ) / ((10 ^ 24 * QN : ℕ) : ℝ)| ≤
      3 / 2 * (2 * (2 * (25 : ℝ) ^ (2 * 90) / ((2 * 90)! : ℝ))) + 3 / 2 * 1 * (45 * (3 / 10 ^ 24)) := by
    have e1 := mul_le_mul hc htc htc0 (by norm_num)
    have e2 : Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) ≤ 3 / 2 * 1 :=
      mul_le_mul hc hs23 (Real.sqrt_nonneg _) (by norm_num)
    have e3 := mul_le_mul e2 hlip (abs_nonneg _) (by norm_num)
    linarith
  have hA : |aw * ((gv p j i : ℝ) / 2 ^ 160) - (RHClose.HValue.ALO : ℝ) / 10 ^ 24 * ((gv p j i : ℝ) / 2 ^ 160)| ≤
      3 / 10 ^ 24 * (((gv p j i).natAbs : ℝ) / 2 ^ 160) := by
    rw [← sub_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 160),
      show |(gv p j i : ℝ)| = ((gv p j i).natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [abs_le]; constructor <;> linarith
  have hKc := Kc_bound
  have hN := div_le_nat_div_add_one (3 * (gv p j i).natAbs) (D := 10 ^ 24) (by positivity)
  -- assemble
  have hgv : (gv p j i : ℝ) = (gVal 192 (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90)
      (rowsT.getD i []) : ℝ) := rfl
  unfold gfun
  have hsplit : ⟪legLp aw i, cosLp aw ((nodeP p j : ℝ) / 2 ^ 68)⟫ -
      (RHClose.HValue.ALO : ℝ) / 10 ^ 24 * ((gv p j i : ℝ) / 2 ^ 160) =
      (⟪legLp aw i, cosLp aw ((nodeP p j : ℝ) / 2 ^ 68)⟫ - aw * ((gv p j i : ℝ) / 2 ^ 160)) +
        (aw * ((gv p j i : ℝ) / 2 ^ 160) - (RHClose.HValue.ALO : ℝ) / 10 ^ 24 * ((gv p j i : ℝ) / 2 ^ 160)) := by
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [hgv] at hA ⊢
  have hm2 := mul_le_mul_of_nonneg_left hinner ha.le
  have hmain' := hmain
  have hag : aw * ((gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90)
      (rowsT.getD i []) : ℝ) / 2 ^ 160) ≤ (gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90)
      (rowsT.getD i []) : ℝ) / 2 ^ 160 := by nlinarith
  have hconst : aw * (3 / 2 * (2 * (2 * (25 : ℝ) ^ (2 * 90) / ((2 * 90)! : ℝ))) + 3 / 2 * 1 * (45 * (3 / 10 ^ 24))) ≤
      (Kc : ℝ) / 2 ^ 160 := le_trans (mul_le_mul_of_nonneg_right ha' (by positivity)) hKc
  have h3 : 3 / 10 ^ 24 * (((gv p j i).natAbs : ℝ) / 2 ^ 160) ≤
      (((3 * (gv p j i).natAbs / 10 ^ 24 : ℕ) : ℝ) + 1) / 2 ^ 160 := by
    have e : 3 / 10 ^ 24 * (((gv p j i).natAbs : ℝ) / 2 ^ 160) =
        ((3 * (gv p j i).natAbs : ℕ) : ℝ) / ((10 ^ 24 : ℕ) : ℝ) / 2 ^ 160 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]; ring
    rw [e]
    rw [Nat.cast_add, Nat.cast_one] at hN
    exact div_le_div_of_nonneg_right hN (by positivity)
  unfold ge
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have hsum : (((gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90) (rowsT.getD i []) : ℕ) : ℝ) +
      ((3 * (gv p j i).natAbs / 10 ^ 24 : ℕ) : ℝ) + 1 + (Kc : ℝ)) / 2 ^ 160 =
      ((gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90) (rowsT.getD i []) : ℕ) : ℝ) / 2 ^ 160 +
        (((3 * (gv p j i).natAbs / 10 ^ 24 : ℕ) : ℝ) + 1) / 2 ^ 160 + (Kc : ℝ) / 2 ^ 160 := by ring
  rw [hsum]
  have hmul : aw * ((gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90) (rowsT.getD i []) : ℝ) /
      2 ^ 160 + Real.sqrt (2 / (4 * (i : ℝ) + 1)) * tailCos 1 25 90 +
      Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) *
        |aw * ((nodeP p j : ℝ) / 2 ^ 68) - ((RHClose.HValue.ALO * nodeP p j : ℕ) : ℝ) / ((10 ^ 24 * QN : ℕ) : ℝ)|) =
      aw * ((gErr 192 i (tList 160 (RHClose.HValue.ALO * nodeP p j) (10 ^ 24 * QN) 90) (rowsT.getD i []) : ℝ) / 2 ^ 160) +
        aw * (Real.sqrt (2 / (4 * (i : ℝ) + 1)) * tailCos 1 25 90 +
          Real.sqrt (2 / (4 * (i : ℝ) + 1)) * Real.sqrt (2 / 3) *
            |aw * ((nodeP p j : ℝ) / 2 ^ 68) - ((RHClose.HValue.ALO * nodeP p j : ℕ) : ℝ) / ((10 ^ 24 * QN : ℕ) : ℝ)|) := by
    ring
  rw [hmul] at hmain'
  linarith [hmain', hm2, hag, hconst, h3, hA]

/-- **A node value of `m − μ`.** -/
theorem m_node (p j : ℕ) (hp : p < 120) (hj : j < 18) :
    |mmu ((nodeP p j : ℝ) / 2 ^ 68) - (mv p j : ℝ) / 2 ^ 200| ≤ (me p j : ℝ) / 2 ^ 200 := by
  have h := mmu_node_encl (P := nodeP p j) (Q := QN) (by unfold QN; positivity) (by unfold QN; exact nodeP_le p j hp hj)
  unfold mv me
  have e : ((QN : ℕ) : ℝ) = 2 ^ 68 := by unfold QN; push_cast; ring
  rw [e] at h
  exact h

end
end RHClose.NodeData

#print axioms RHClose.NodeData.node_tau
#print axioms RHClose.NodeData.g_node
#print axioms RHClose.NodeData.m_node
