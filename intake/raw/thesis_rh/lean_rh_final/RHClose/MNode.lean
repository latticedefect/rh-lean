import RHClose.DNode
import RHClose.CosNode
import RHClose.CertifiedFarFloor
import RHClose.ArchKernel45
import RHClose.verification.September21DirichletKernel299

/-!
# Brick 4d: a node value of `m(τ) − μ` in integers

`m − μ = collapsedMultiplier(2.99) − farFloor(2.99, 45) = (archKernel(τ) − archKernel(45)) + √2 log 2·(1 − cos(τ log 2))`
(`mmu_eq`: `DirichletKernel299.collapsedMultiplier_299`, `ArchKernel45.two_combMass_299_eq`, `2/√2 = √2`) — `γ` and
`log π` cancel. Node value `Mval = Dval + ⌊κ₀(2^200 − cosV)/1⌋`, `κ₀ = √2₋·ℓ₋ = KL/10⁴¹` (lower ends of
`CertifiedFarFloor.sqrt_two_bounds` and `CertifiedConstants24.log_two_bounds`); charge `Merr = Derr + 2 cosE + C0 + 1`,
`C0 = ⌈(2·32^{130}/130! + 90/10²⁴ + 3(κ₊ − κ₋))·2^200⌉` (literal from `verification/September27Engine/mnode_const.txt`).
**`|m(P/Q) − μ − Mval/2^200| ≤ Merr/2^200`** for `0 ≤ P ≤ 45Q` (`mmu_node_encl`).
-/

namespace RHClose.MNode

open RiemannHypothesis RHClose.DNode RHClose.CosNode RHClose.NodeTransform
open scoped Nat

noncomputable section

/-- `m(τ) − μ` at `x = 2.99`, `T = 45`. -/
def mmu (τ : ℝ) : ℝ := Collapse.collapsedMultiplier (299 / 100) τ - StabilityBand.farFloor (299 / 100) 45

theorem mmu_eq (τ : ℝ) : mmu τ = (archKernel τ - archKernel 45) +
    Real.sqrt 2 * Real.log 2 * (1 - Real.cos (τ * Real.log 2)) := by
  unfold mmu StabilityBand.farFloor
  rw [RHClose.Verification.DirichletKernel299.collapsedMultiplier_299, RHClose.ArchKernel45.two_combMass_299_eq]
  have hrpow : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  have hk : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by rw [← div_eq_mul_inv]; exact Real.div_sqrt
  rw [hrpow]
  have e : 2 * (Real.log 2 * (Real.sqrt 2)⁻¹ * Real.cos (τ * Real.log 2)) =
      Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) := by
    rw [show 2 * (Real.log 2 * (Real.sqrt 2)⁻¹ * Real.cos (τ * Real.log 2)) =
      (2 * (Real.sqrt 2)⁻¹) * Real.log 2 * Real.cos (τ * Real.log 2) by ring, hk]
  rw [e]; ring

end

/-- `√2₋ · ℓ₋ · 10⁴¹`. -/
def KL : ℕ := 98025814346854718561303441430165617663424

/-- The node-independent charge. -/
def C0 : ℕ := 33415497822969016295149845647184361483287823

def Mval (P Q : ℕ) : ℤ := Dval P Q + (KL : ℤ) * (2 ^ 200 - cosV P Q) / (10 ^ 41 : ℤ)

def Merr (P Q : ℕ) : ℕ := Derr P Q + 2 * cosE P Q + C0 + 1

theorem C0_bound : 2 * (2 * ((32 : ℝ) ^ (2 * 65) / ((2 * 65)! : ℝ)) + 45 * (2 / 10 ^ 24)) +
    2 * ((141421356237309505 / 10 ^ 17 : ℝ) * (693147180559945309417233 / 10 ^ 24) -
      (141421356237309504 / 10 ^ 17 : ℝ) * (693147180559945309417231 / 10 ^ 24)) ≤ (C0 : ℝ) / 2 ^ 200 := by
  unfold C0
  norm_num [Nat.factorial]

/-- **A node value of `m − μ`.** -/
theorem mmu_node_encl {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ≤ 45 * Q) :
    |mmu ((P : ℝ) / Q) - (Mval P Q : ℝ) / 2 ^ 200| ≤ (Merr P Q : ℝ) / 2 ^ 200 := by
  have hD := D_encl P hQ hPQ
  have hc := cos_node_encl hQ hPQ
  obtain ⟨s1, s2⟩ := RHClose.CertifiedFarFloor.sqrt_two_bounds
  obtain ⟨l1, l2⟩ := RHClose.CertifiedConstants24.log_two_bounds
  have hC0 := C0_bound
  have hS : (0 : ℝ) < 2 ^ 200 := by positivity
  set S : ℝ := 2 ^ 200
  set κ := Real.sqrt 2 * Real.log 2
  set κlo : ℝ := (141421356237309504 / 10 ^ 17 : ℝ) * (693147180559945309417231 / 10 ^ 24)
  set κhi : ℝ := (141421356237309505 / 10 ^ 17 : ℝ) * (693147180559945309417233 / 10 ^ 24)
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hκ1 : κlo ≤ κ := mul_le_mul s1.le l1 (by norm_num) (by positivity)
  have hκ2 : κ ≤ κhi := mul_le_mul s2.le l2 hl2.le (by norm_num)
  have hκhi : κhi ≤ 1 := by norm_num [κhi]
  have hdk : κhi - κlo ≤ 1 := by norm_num [κhi, κlo]
  set w := 1 - Real.cos ((P : ℝ) / Q * Real.log 2)
  set w0 : ℝ := (S - (cosV P Q : ℝ)) / S
  set ew : ℝ := (cosE P Q : ℝ) / S + 2 * ((32 : ℝ) ^ (2 * 65) / ((2 * 65)! : ℝ)) + 45 * (2 / 10 ^ 24)
  have hw : |w - w0| ≤ ew := by
    have : w - w0 = -(Real.cos ((P : ℝ) / Q * Real.log 2) - (cosV P Q : ℝ) / S) := by
      simp only [w, w0]; field_simp; ring
    rw [this, abs_neg]; exact hc
  have hw02 : |w| ≤ 2 := by
    have := Real.abs_cos_le_one ((P : ℝ) / Q * Real.log 2)
    rw [abs_le] at this ⊢; constructor <;> linarith
  have hew0 : 0 ≤ ew := le_trans (abs_nonneg _) hw
  -- `|κ w − κlo w0| ≤ 2 ew + 2 (κhi − κlo)`
  have hprod : |κ * w - κlo * w0| ≤ 2 * ew + 2 * (κhi - κlo) := by
    have hsplit : κ * w - κlo * w0 = κ * (w - w0) + (κ - κlo) * w0 := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hκ0 : 0 ≤ κ := by positivity
    have h1 : |κ * (w - w0)| ≤ ew := by
      rw [abs_mul, abs_of_nonneg hκ0]
      calc κ * |w - w0| ≤ 1 * ew := mul_le_mul (hκ2.trans hκhi) hw (abs_nonneg _) (by norm_num)
        _ = ew := one_mul _
    have hw0 : |w0| ≤ 2 + ew := by
      have h3 := abs_sub_abs_le_abs_sub w0 w
      have h4 : |w0 - w| = |w - w0| := abs_sub_comm _ _
      linarith
    have h2 : |(κ - κlo) * w0| ≤ (κhi - κlo) * (2 + ew) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul (by linarith) hw0 (abs_nonneg _) (by linarith)
    nlinarith
  -- the floor
  have hfl : |κlo * w0 - (((KL : ℤ) * (2 ^ 200 - cosV P Q) / (10 ^ 41 : ℤ) : ℤ) : ℝ) / S| ≤ 1 / S := by
    have h := abs_div_sub_floor_div_le ((KL : ℤ) * (2 ^ 200 - cosV P Q)) (D := 10 ^ 41) (by positivity)
    have e : κlo * w0 - (((KL : ℤ) * (2 ^ 200 - cosV P Q) / (10 ^ 41 : ℤ) : ℤ) : ℝ) / S =
        ((((KL : ℤ) * (2 ^ 200 - cosV P Q) : ℤ) : ℝ) / ((10 ^ 41 : ℕ) : ℝ) -
          (((KL : ℤ) * (2 ^ 200 - cosV P Q) / ((10 ^ 41 : ℕ) : ℤ) : ℤ) : ℝ)) / S := by
      simp only [κlo, w0, S, KL]
      push_cast
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h hS.le
  have hM : (Mval P Q : ℝ) = (Dval P Q : ℝ) + (((KL : ℤ) * (2 ^ 200 - cosV P Q) / (10 ^ 41 : ℤ) : ℤ) : ℝ) := by
    simp only [Mval, Int.cast_add]
  have hE : (Merr P Q : ℝ) = (Derr P Q : ℝ) + 2 * (cosE P Q : ℝ) + (C0 : ℝ) + 1 := by
    simp only [Merr]; push_cast; ring
  have hewdef : ew = (cosE P Q : ℝ) / S + 2 * ((32 : ℝ) ^ (2 * 65) / ((2 * 65)! : ℝ)) + 45 * (2 / 10 ^ 24) := rfl
  have hκw : κ * w = Real.sqrt 2 * Real.log 2 * (1 - Real.cos ((P : ℝ) / Q * Real.log 2)) := rfl
  rw [mmu_eq, hM, hE, ← hκw]
  set F : ℝ := (((KL : ℤ) * (2 ^ 200 - cosV P Q) / (10 ^ 41 : ℤ) : ℤ) : ℝ)
  set A : ℝ := archKernel ((P : ℝ) / Q) - archKernel 45
  have key : A + κ * w - ((Dval P Q : ℝ) + F) / S =
      (A - (Dval P Q : ℝ) / S) + (κ * w - κlo * w0) + (κlo * w0 - F / S) := by ring
  rw [key]
  calc |(A - (Dval P Q : ℝ) / S) + (κ * w - κlo * w0) + (κlo * w0 - F / S)|
      ≤ |A - (Dval P Q : ℝ) / S| + |κ * w - κlo * w0| + |κlo * w0 - F / S| := abs_add_three _ _ _
    _ ≤ (Derr P Q : ℝ) / S + (2 * ew + 2 * (κhi - κlo)) + 1 / S := add_le_add_three hD hprod hfl
    _ ≤ ((Derr P Q : ℝ) + 2 * (cosE P Q : ℝ) + (C0 : ℝ) + 1) / S := by
        rw [hewdef, add_div, add_div, add_div]
        have e : 2 * (cosE P Q : ℝ) / S = 2 * ((cosE P Q : ℝ) / S) := by ring
        rw [e]
        linarith [hC0]

end RHClose.MNode

#print axioms RHClose.MNode.mmu_eq
#print axioms RHClose.MNode.C0_bound
#print axioms RHClose.MNode.mmu_node_encl
