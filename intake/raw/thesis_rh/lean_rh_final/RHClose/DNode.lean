import RHClose.ArchKernelNode
import RHClose.CertifiedHurwitz500
import RHClose.NodeTransform

/-!
# Brick 4d: a node value of `D(τ) = archKernel(τ) − archKernel(45)` at rational `τ = P/Q`, in integers

`dₙ(τ/2) = 16A(P² − 2025Q²)/((A²+8100)(A²Q²+4P²))`, `A = 4n+1` (`dTerm_eq`); the head `n < 500` as floors at
scale `2^200` (`dHead`); the tail `∑_{r=1}^{5}(−1)^r(C^{2r} − (τ/2)^{2r}) Z_{2r+1}(500)` with coefficient
`K_r/(4^rQ^{2r})`, `K_r = (−1)^r(2025^rQ^{2r} − P^{2r})`, each term floored against the lower end of the certified
window of `CertifiedHurwitz500` and charged `|K_r|·width/(4^rQ^{2r}) + 2` ulps (`tail_term_encl`); the remainder
`2(45/2)^{12} Z₁₃(500)` by the window's upper end. **`|D(P/Q) − Dval/2^200| ≤ Derr/2^200`** for `P ≤ 45Q`
(`D_encl`).
-/

namespace RHClose.DNode

open Finset RiemannHypothesis RHClose.ArchKernelNode RHClose.HurwitzTail RHClose.CertifiedHurwitz500
open RHClose.NodeTransform

noncomputable section

/-- Certified lower ends of `Z_j(500)` at scale `2^200` (from `CertifiedHurwitz500`). -/
def zLo : ℕ → ℕ
  | 3 => 3217089156317116038622643145185795377709676420699652035
  | 5 => 6440602276637568182578641723740300323825165940086
  | 7 => 17192063899649980672462563188030694510476172
  | 9 => 51627393286182198466429544774388202015
  | 11 => 165151314301257656748809383758974
  | 13 => 545221180861949008423397667
  | _ => 0

/-- Certified upper ends. -/
def zHi : ℕ → ℕ
  | 3 => 3217089156317161017282259230327638013279233169097019157
  | 5 => 6440602276819618260799875296690713609576236908048
  | 7 => 17192064367586453992290703854342658502997544
  | 9 => 51627705306903731529108402447710605073
  | 11 => 165596286574421921846212861211815
  | 13 => 558471486110303477225856543
  | _ => 0

theorem zWindow (r : ℕ) (hr : r ∈ Ico 1 7) :
    (zLo (2 * r + 1) : ℝ) / 2 ^ 200 ≤ zTail (2 * r + 1) 500 ∧ zTail (2 * r + 1) 500 ≤ (zHi (2 * r + 1) : ℝ) / 2 ^ 200 := by
  rcases mem_Ico.mp hr with ⟨h1, h2⟩
  interval_cases r
  · exact Z3_bounds
  · exact Z5_bounds
  · exact Z7_bounds
  · exact Z9_bounds
  · exact Z11_bounds
  · exact Z13_bounds

end

/-- `16A(P² − 2025Q²)`. -/
def dNum (P Q n : ℕ) : ℤ := 16 * (4 * n + 1 : ℤ) * ((P : ℤ) ^ 2 - 2025 * (Q : ℤ) ^ 2)

/-- `(A²+8100)(A²Q²+4P²)`. -/
def dDen (P Q n : ℕ) : ℕ := ((4 * n + 1) ^ 2 + 8100) * ((4 * n + 1) ^ 2 * Q ^ 2 + 4 * P ^ 2)

theorem dDen_pos {P Q : ℕ} (hQ : 0 < Q) (n : ℕ) : 0 < dDen P Q n := by unfold dDen; positivity

/-- The floored head. -/
def dHead (P Q : ℕ) : ℤ := sumTo (fun n => dNum P Q n * 2 ^ 200 / (dDen P Q n : ℤ)) 500

/-- `K_r = (−1)^r(2025^r Q^{2r} − P^{2r})`. -/
def kCoef (P Q r : ℕ) : ℤ := (-1) ^ r * (2025 ^ r * (Q : ℤ) ^ (2 * r) - (P : ℤ) ^ (2 * r))

/-- `4^r Q^{2r}`. -/
def kDen (Q r : ℕ) : ℕ := 4 ^ r * Q ^ (2 * r)

/-- One tail term, floored against the lower end. -/
def tailVal (P Q r : ℕ) : ℤ := kCoef P Q r * (zLo (2 * r + 1) : ℤ) / (kDen Q r : ℤ)

/-- Its charge in ulps. -/
def tailErr (P Q r : ℕ) : ℕ := (kCoef P Q r).natAbs * (zHi (2 * r + 1) - zLo (2 * r + 1)) / kDen Q r + 2

/-- The remainder charge `⌊2·2025⁶·Z₁₃⁺/4⁶⌋ + 1`. -/
def remErr : ℕ := 2 * 2025 ^ 6 * zHi 13 / 4 ^ 6 + 1

def Dval (P Q : ℕ) : ℤ := dHead P Q + (tailVal P Q 1 + tailVal P Q 2 + tailVal P Q 3 + tailVal P Q 4 + tailVal P Q 5)

def Derr (P Q : ℕ) : ℕ :=
  500 + (tailErr P Q 1 + tailErr P Q 2 + tailErr P Q 3 + tailErr P Q 4 + tailErr P Q 5) + remErr

theorem dTerm_eq (P : ℕ) {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    dTerm n ((P : ℝ) / Q / 2) = (dNum P Q n : ℝ) / (dDen P Q n : ℝ) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hD : (dDen P Q n : ℝ) ≠ 0 := by exact_mod_cast (dDen_pos hQ n).ne'
  unfold dTerm ArchKernelNode.α dNum dDen
  unfold dDen at hD
  push_cast at hD ⊢
  have h1 : ((n : ℝ) + 1 / 4) ^ 2 + (45 / 2) ^ 2 ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1 / 4) ^ 2 + ((P : ℝ) / Q / 2) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem head_encl (P : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    |∑ n ∈ range 500, dTerm n ((P : ℝ) / Q / 2) - (dHead P Q : ℝ) / 2 ^ 200| ≤ 500 / 2 ^ 200 := by
  unfold dHead
  rw [sumTo_eq]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS : (0 : ℝ) < 2 ^ 200 := by positivity
  have : ∀ n ∈ range 500, |dTerm n ((P : ℝ) / Q / 2) - ((dNum P Q n * 2 ^ 200 / (dDen P Q n : ℤ) : ℤ) : ℝ) / 2 ^ 200| ≤
      1 / 2 ^ 200 := by
    intro n _
    rw [dTerm_eq P hQ n]
    have h := abs_div_sub_floor_div_le (dNum P Q n * 2 ^ 200) (dDen_pos (P := P) hQ n)
    have e : (dNum P Q n : ℝ) / (dDen P Q n : ℝ) - ((dNum P Q n * 2 ^ 200 / (dDen P Q n : ℤ) : ℤ) : ℝ) / 2 ^ 200 =
        (((dNum P Q n * 2 ^ 200 : ℤ) : ℝ) / (dDen P Q n : ℝ) - ((dNum P Q n * 2 ^ 200 / (dDen P Q n : ℤ) : ℤ) : ℝ)) /
          2 ^ 200 := by
      rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp
    rw [e, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right h hS.le
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring

theorem kappa_eq (P : ℕ) {Q : ℕ} (hQ : 0 < Q) (r : ℕ) :
    (-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - ((P : ℝ) / Q / 2) ^ (2 * r)) = (kCoef P Q r : ℝ) / (kDen Q r : ℝ) := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e1 : ((P : ℝ) / Q / 2) ^ (2 * r) = (P : ℝ) ^ (2 * r) / (4 ^ r * (Q : ℝ) ^ (2 * r)) := by
    rw [div_div, div_pow, mul_pow, show (2 : ℝ) ^ (2 * r) = 4 ^ r by rw [pow_mul]; norm_num]
    ring
  have e2 : (45 / 2 : ℝ) ^ (2 * r) = 2025 ^ r / 4 ^ r := by rw [pow_mul]; norm_num [div_pow]
  have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
  have hQr : (Q : ℝ) ^ (2 * r) ≠ 0 := by positivity
  unfold kCoef kDen
  push_cast
  rw [e1, e2]
  field_simp

theorem tail_term_encl (P : ℕ) {Q : ℕ} (hQ : 0 < Q) {r : ℕ} (hr : r ∈ Ico 1 7) :
    |(-1 : ℝ) ^ r * ((45 / 2 : ℝ) ^ (2 * r) - ((P : ℝ) / Q / 2) ^ (2 * r)) * zTail (2 * r + 1) 500 -
        (tailVal P Q r : ℝ) / 2 ^ 200| ≤ (tailErr P Q r : ℝ) / 2 ^ 200 := by
  obtain ⟨wl, wh⟩ := zWindow r hr
  have hS : (0 : ℝ) < 2 ^ 200 := by positivity
  have hd : 0 < kDen Q r := by unfold kDen; positivity
  have hdr : (0 : ℝ) < kDen Q r := by exact_mod_cast hd
  have hle : zLo (2 * r + 1) ≤ zHi (2 * r + 1) := by
    have : (zLo (2 * r + 1) : ℝ) ≤ zHi (2 * r + 1) := by
      have := wl.trans wh; rwa [div_le_div_iff_of_pos_right hS] at this
    exact_mod_cast this
  rw [kappa_eq P hQ r]
  set z := zTail (2 * r + 1) 500
  set K := kCoef P Q r
  set N : ℤ := K * (zLo (2 * r + 1) : ℤ)
  have hfl := abs_div_sub_floor_div_le N hd
  have hsplit : (K : ℝ) / kDen Q r * z - ((N / (kDen Q r : ℤ) : ℤ) : ℝ) / 2 ^ 200 =
      (K : ℝ) / kDen Q r * (z - (zLo (2 * r + 1) : ℝ) / 2 ^ 200) +
        ((N : ℝ) / kDen Q r - ((N / (kDen Q r : ℤ) : ℤ) : ℝ)) / 2 ^ 200 := by
    simp only [N]; push_cast; field_simp; ring
  unfold tailVal
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hz0 : 0 ≤ z - (zLo (2 * r + 1) : ℝ) / 2 ^ 200 := by linarith
  have hz1 : z - (zLo (2 * r + 1) : ℝ) / 2 ^ 200 ≤ ((zHi (2 * r + 1) - zLo (2 * r + 1) : ℕ) : ℝ) / 2 ^ 200 := by
    rw [Nat.cast_sub hle, sub_div]; linarith
  rw [abs_mul, abs_div, abs_of_pos hdr, abs_of_nonneg hz0, abs_div, abs_of_pos hS]
  have hA := div_le_nat_div_add_one (K.natAbs * (zHi (2 * r + 1) - zLo (2 * r + 1))) hd
  have hK : |(K : ℝ)| = (K.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hK]
  have h1 : (K.natAbs : ℝ) / kDen Q r * (z - (zLo (2 * r + 1) : ℝ) / 2 ^ 200) ≤
      ((K.natAbs * (zHi (2 * r + 1) - zLo (2 * r + 1)) : ℕ) : ℝ) / kDen Q r / 2 ^ 200 := by
    calc (K.natAbs : ℝ) / kDen Q r * (z - (zLo (2 * r + 1) : ℝ) / 2 ^ 200)
        ≤ (K.natAbs : ℝ) / kDen Q r * (((zHi (2 * r + 1) - zLo (2 * r + 1) : ℕ) : ℝ) / 2 ^ 200) :=
          mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ = _ := by push_cast; ring
  have h2 : |(N : ℝ) / kDen Q r - ((N / (kDen Q r : ℤ) : ℤ) : ℝ)| / 2 ^ 200 ≤ 1 / 2 ^ 200 :=
    div_le_div_of_nonneg_right hfl hS.le
  unfold tailErr
  have h3 : ((K.natAbs * (zHi (2 * r + 1) - zLo (2 * r + 1)) : ℕ) : ℝ) / kDen Q r / 2 ^ 200 + 1 / 2 ^ 200 ≤
      ((K.natAbs * (zHi (2 * r + 1) - zLo (2 * r + 1)) / kDen Q r + 2 : ℕ) : ℝ) / 2 ^ 200 := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hS.le
    push_cast at hA ⊢
    linarith
  linarith

theorem rem_le : 2 * (45 / 2 : ℝ) ^ (2 * 6) * zTail (2 * 6 + 1) 500 ≤ (remErr : ℝ) / 2 ^ 200 := by
  obtain ⟨-, wh⟩ := zWindow 6 (by decide)
  have hS : (0 : ℝ) < 2 ^ 200 := by positivity
  have hA := div_le_nat_div_add_one (2 * 2025 ^ 6 * zHi 13) (by norm_num : 0 < 4 ^ 6)
  unfold remErr
  calc 2 * (45 / 2 : ℝ) ^ (2 * 6) * zTail (2 * 6 + 1) 500 ≤ 2 * (45 / 2 : ℝ) ^ (2 * 6) * ((zHi 13 : ℝ) / 2 ^ 200) :=
        mul_le_mul_of_nonneg_left wh (by positivity)
    _ = ((2 * 2025 ^ 6 * zHi 13 : ℕ) : ℝ) / ((4 ^ 6 : ℕ) : ℝ) / 2 ^ 200 := by push_cast; ring
    _ ≤ ((2 * 2025 ^ 6 * zHi 13 / 4 ^ 6 + 1 : ℕ) : ℝ) / 2 ^ 200 := div_le_div_of_nonneg_right hA hS.le

theorem sum_Ico_1_6 (g : ℕ → ℝ) : ∑ r ∈ Ico 1 6, g r = g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ]

/-- **A node value of `D`.** -/
theorem D_encl (P : ℕ) {Q : ℕ} (hQ : 0 < Q) (hPQ : P ≤ 45 * Q) :
    |archKernel ((P : ℝ) / Q) - archKernel 45 - (Dval P Q : ℝ) / 2 ^ 200| ≤ (Derr P Q : ℝ) / 2 ^ 200 := by
  have hτ : |(P : ℝ) / Q| ≤ 45 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hQ)]
    exact_mod_cast hPQ
  have hdec := archKernel_sub_decomp hτ (N := 500) (by norm_num) 6 (by norm_num)
  rw [sum_Ico_1_6] at hdec
  have hH := head_encl P hQ
  have t1 := tail_term_encl P hQ (r := 1) (by decide)
  have t2 := tail_term_encl P hQ (r := 2) (by decide)
  have t3 := tail_term_encl P hQ (r := 3) (by decide)
  have t4 := tail_term_encl P hQ (r := 4) (by decide)
  have t5 := tail_term_encl P hQ (r := 5) (by decide)
  have hR := rem_le
  unfold Dval Derr
  push_cast
  rw [abs_le] at hdec hH t1 t2 t3 t4 t5 ⊢
  constructor <;> linarith [hdec.1, hdec.2, hH.1, hH.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

end RHClose.DNode

#print axioms RHClose.DNode.dTerm_eq
#print axioms RHClose.DNode.head_encl
#print axioms RHClose.DNode.tail_term_encl
#print axioms RHClose.DNode.rem_le
#print axioms RHClose.DNode.sum_Ico_1_6
#print axioms RHClose.DNode.D_encl
