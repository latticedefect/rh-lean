import RHClose.NodeData
import RHClose.QuadEntry
import Mathlib.Algebra.BigOperators.Fin

/-!
# Brick 4d: the quadrature sum of an entry as an exact integer fraction with a radius

At node `(p, j)`: `ĝᵢ = GN/(10²⁴·2^160)` with error `GE/(10²⁴·2^160)` (`NodeData.g_node`, `GN = a₋·gv`, `GE = 10²⁴·ge`),
`m̂ = mv/2^200` with error `me/2^200` (`m_node`), weight `(3/16)ωⱼ = 3Wⱼ/(16·2^64)`. The triple product obeys
`|xyz − x₀y₀z₀| ≤ (|x₀|+eₓ)(|y₀|+e_y)(|z₀|+e_z) − |x₀||y₀||z₀|` (`abs_triple_sub_le`). Hence
**`|quadSum a i l − Cnum i l/DEN| ≤ Rnum i l/DEN`** (`quadSum_encl`), `DEN = 16·2^64·(10²⁴·2^160)²·2^200`, with the
integer sums `Cnum = ∑_{p,j} 3Wⱼ·GNᵢ·GNₗ·mv` and `Rnum = ∑_{p,j} 3|Wⱼ|·((|GNᵢ|+GEᵢ)(|GNₗ|+GEₗ)(|mv|+me) − |GNᵢGNₗmv|)`.
-/

namespace RHClose.EntrySum

open Finset RHClose.NodeTransform RHClose.NodeData RHClose.RuleData18 RHClose.QuadEntry RHClose.IntegrandBounds
open RHClose.MNode RHClose.CertifiedHurwitz500

/-- `ĝ` numerator at scale `10²⁴·2^160`. -/
def GN (p j i : ℕ) : ℤ := (RHClose.HValue.ALO : ℤ) * gv p j i

/-- `ĝ` error numerator at the same scale. -/
def GE (p j i : ℕ) : ℕ := 10 ^ 24 * ge p j i

/-- Centre contribution of node `(p, j)` to entry `(i, l)`. -/
def cNode (p j i l : ℕ) : ℤ := 3 * WN.getD j 0 * GN p j i * GN p j l * mv p j

/-- Radius contribution. -/
def rNode (p j i l : ℕ) : ℕ :=
  3 * (WN.getD j 0).natAbs *
    (((GN p j i).natAbs + GE p j i) * ((GN p j l).natAbs + GE p j l) * ((mv p j).natAbs + me p j) -
      (GN p j i).natAbs * (GN p j l).natAbs * (mv p j).natAbs)

def Cnum (i l : ℕ) : ℤ := sumTo (fun p => sumTo (fun j => cNode p j i l) 18) 120

def Rnum (i l : ℕ) : ℕ := natSumTo (fun p => natSumTo (fun j => rNode p j i l) 18) 120

/-- The common denominator. -/
def DEN : ℕ := 16 * 2 ^ 64 * (10 ^ 24 * 2 ^ 160) ^ 2 * 2 ^ 200

theorem abs_triple_sub_le {x y z x₀ y₀ z₀ eₓ e_y e_z : ℝ} (hx : |x - x₀| ≤ eₓ) (hy : |y - y₀| ≤ e_y)
    (hz : |z - z₀| ≤ e_z) :
    |x * y * z - x₀ * y₀ * z₀| ≤ (|x₀| + eₓ) * (|y₀| + e_y) * (|z₀| + e_z) - |x₀| * |y₀| * |z₀| := by
  have hex : 0 ≤ eₓ := (abs_nonneg _).trans hx
  have hey : 0 ≤ e_y := (abs_nonneg _).trans hy
  have hez : 0 ≤ e_z := (abs_nonneg _).trans hz
  have hy' : |y| ≤ |y₀| + e_y := by
    have := abs_sub_abs_le_abs_sub y y₀; linarith
  have hz' : |z| ≤ |z₀| + e_z := by
    have := abs_sub_abs_le_abs_sub z z₀; linarith
  have hsplit : x * y * z - x₀ * y₀ * z₀ = (x - x₀) * y * z + x₀ * (y - y₀) * z + x₀ * y₀ * (z - z₀) := by ring
  rw [hsplit]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  have h1 : |x - x₀| * |y| * |z| ≤ eₓ * (|y₀| + e_y) * (|z₀| + e_z) :=
    mul_le_mul (mul_le_mul hx hy' (abs_nonneg _) hex) hz' (abs_nonneg _) (by positivity)
  have h2 : |x₀| * |y - y₀| * |z| ≤ |x₀| * e_y * (|z₀| + e_z) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hy (abs_nonneg _)) hz' (abs_nonneg _) (by positivity)
  have h3 : |x₀| * |y₀| * |z - z₀| ≤ |x₀| * |y₀| * e_z := mul_le_mul_of_nonneg_left hz (by positivity)
  nlinarith [h1, h2, h3]

noncomputable section

theorem ghat_eq (p j i : ℕ) :
    (RHClose.HValue.ALO : ℝ) / 10 ^ 24 * ((gv p j i : ℝ) / 2 ^ 160) = (GN p j i : ℝ) / (10 ^ 24 * 2 ^ 160) := by
  unfold GN; push_cast; ring

theorem gerr_eq (p j i : ℕ) : (ge p j i : ℝ) / 2 ^ 160 = (GE p j i : ℝ) / (10 ^ 24 * 2 ^ 160) := by
  unfold GE; push_cast; field_simp; norm_num

/-- **One node, one entry.** -/
theorem node_encl (p j i l : ℕ) (hp : p < 120) (hj : j < 18) (hi : i < 45) (hl : l < 45) :
    |3 / 16 * (rω ⟨j, hj⟩ * (gfun aw i * gfun aw l * mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry ⟨j, hj⟩)) -
        (cNode p j i l : ℝ) / DEN| ≤ (rNode p j i l : ℝ) / DEN := by
  rw [← node_tau p j hj]
  have hgi := g_node p j i hp hj hi
  have hgl := g_node p j l hp hj hl
  have hm := m_node p j hp hj
  rw [ghat_eq, gerr_eq] at hgi hgl
  have ht := abs_triple_sub_le hgi hgl hm
  set τ : ℝ := (nodeP p j : ℝ) / 2 ^ 68
  have hD : (DEN : ℝ) = 16 * 2 ^ 64 * (10 ^ 24 * 2 ^ 160) ^ 2 * 2 ^ 200 := by unfold DEN; push_cast; ring
  have hw : rω ⟨j, hj⟩ = (WN.getD j 0 : ℝ) / 2 ^ 64 := rfl
  have hcen : (cNode p j i l : ℝ) / DEN = 3 / 16 * (rω ⟨j, hj⟩ *
      ((GN p j i : ℝ) / (10 ^ 24 * 2 ^ 160) * ((GN p j l : ℝ) / (10 ^ 24 * 2 ^ 160)) * ((mv p j : ℝ) / 2 ^ 200))) := by
    rw [hw, hD]; unfold cNode; push_cast; field_simp
  have hN : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by rw [Nat.cast_natAbs, Int.cast_abs]
  have hsubN : (((GN p j i).natAbs + GE p j i) * ((GN p j l).natAbs + GE p j l) * ((mv p j).natAbs + me p j) -
      (GN p j i).natAbs * (GN p j l).natAbs * (mv p j).natAbs : ℕ) =
      ((((GN p j i).natAbs + GE p j i) * ((GN p j l).natAbs + GE p j l) * ((mv p j).natAbs + me p j) : ℕ) : ℝ) -
        (((GN p j i).natAbs * (GN p j l).natAbs * (mv p j).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sub]
    apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hrad : (rNode p j i l : ℝ) / DEN = 3 / 16 * (|rω ⟨j, hj⟩| *
      ((|(GN p j i : ℝ) / (10 ^ 24 * 2 ^ 160)| + (GE p j i : ℝ) / (10 ^ 24 * 2 ^ 160)) *
        (|(GN p j l : ℝ) / (10 ^ 24 * 2 ^ 160)| + (GE p j l : ℝ) / (10 ^ 24 * 2 ^ 160)) *
          (|(mv p j : ℝ) / 2 ^ 200| + (me p j : ℝ) / 2 ^ 200) -
        |(GN p j i : ℝ) / (10 ^ 24 * 2 ^ 160)| * |(GN p j l : ℝ) / (10 ^ 24 * 2 ^ 160)| * |(mv p j : ℝ) / 2 ^ 200|)) := by
    have e1 : ∀ z : ℤ, |(z : ℝ) / (10 ^ 24 * 2 ^ 160)| = (z.natAbs : ℝ) / (10 ^ 24 * 2 ^ 160) := fun z => by
      rw [abs_div, hN, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 24 * 2 ^ 160)]
    have e3 : |(mv p j : ℝ) / 2 ^ 200| = ((mv p j).natAbs : ℝ) / 2 ^ 200 := by
      rw [abs_div, hN, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 200)]
    have e4 : |(WN.getD j 0 : ℝ) / 2 ^ 64| = ((WN.getD j 0).natAbs : ℝ) / 2 ^ 64 := by
      rw [abs_div, hN, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64)]
    rw [hw, hD, e1, e1, e3, e4]
    unfold rNode
    generalize (GN p j i).natAbs = A
    generalize (GN p j l).natAbs = B
    generalize (mv p j).natAbs = C
    generalize GE p j i = E1
    generalize GE p j l = E2
    generalize me p j = E3
    generalize (WN.getD j 0).natAbs = Wa
    have hle : A * B * C ≤ (A + E1) * (B + E2) * (C + E3) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    field_simp
  rw [hcen, hrad, ← mul_sub, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Pi.mul_apply] using ht

/-- The node lemma over `Fin 18`. -/
theorem node_encl' (p : ℕ) (j : Fin 18) (i l : ℕ) (hp : p < 120) (hi : i < 45) (hl : l < 45) :
    |3 / 16 * (rω j * (gfun aw i * gfun aw l * mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry j)) -
        (cNode p j i l : ℝ) / DEN| ≤ (rNode p j i l : ℝ) / DEN :=
  node_encl p j i l hp j.isLt hi hl

/-- **The quadrature sum of an entry, enclosed.** -/
theorem quadSum_encl (i l : ℕ) (hi : i < 45) (hl : l < 45) :
    |quadSum aw i l - (Cnum i l : ℝ) / DEN| ≤ (Rnum i l : ℝ) / DEN := by
  unfold quadSum Cnum Rnum
  rw [sumTo_eq, natSumTo_eq]
  push_cast
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hp' : p < 120 := Finset.mem_range.mp hp
  rw [sumTo_eq, natSumTo_eq]
  push_cast
  rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => (cNode p j i l : ℝ) / DEN) 18,
    ← Fin.sum_univ_eq_sum_range (fun j => (rNode p j i l : ℝ) / DEN) 18, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact node_encl' p j i l hp' hi hl

end
end RHClose.EntrySum

#print axioms RHClose.EntrySum.abs_triple_sub_le
#print axioms RHClose.EntrySum.node_encl
#print axioms RHClose.EntrySum.quadSum_encl
