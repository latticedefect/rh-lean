import RHClose.NodeTransform
import RHClose.CertifiedConstants24
import RHClose.BandHypotheses299

/-!
# Brick 4d: the cosh transforms `hᵢ = ⟪legLp a i, cosh(·/2)⟫` enclosed by integers

`hᵢ = ∑_{m<J} cₘ(a) sᵢₘ + O(√(2a/(4i+1))·tailCosh a J)` with `cₘ(a) = 2a^{2m+1}/(4^m (2m)!)`
(`LegendreCosTransform.abs_inner_legLp_coshLp_sub_le`). Each `cₘ` is increasing on `a ≥ 0`; with `a ∈ [a₋, a₊]`
(`CertifiedConstants24.halfWidth_299_bounds`) and `sᵢₘ = σₘ ± (i+1)/2^q` (`NodeTransform.abs_legMoment_sub_sTab`),
`cₘ(a)sᵢₘ` lies between `cₘ(a_sel)σₘ ∓ cₘ(a₊)(i+1)/2^q`, `a_sel` chosen by the sign of `σₘ` (`term_bounds`). Floors at
scale `2^200` give integers `hLo i ≤ 2^200 hᵢ ≤ hHi i` up to the truncation (`h_bounds`).
-/

namespace RHClose.HValue

open Finset RHClose.NodeTransform RHClose.LegendreBlock RHClose.LegendreCosTransform
open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
open scoped Nat RealInnerProductSpace

/-- `a₋·10²⁴`, `a₊·10²⁴`. -/
def ALO : ℕ := 547636693701297529412127
def AHI : ℕ := 547636693701297529412130

/-- The denominator `10^{24(2m+1)}·4^m·(2m)!·2^q`. -/
def cDen (q m : ℕ) : ℕ := 10 ^ (24 * (2 * m + 1)) * 4 ^ m * (2 * m)! * 2 ^ q

/-- `⌊2^200 cₘ(X/10²⁴) σₘ⌋`. -/
def cTerm (X q i m : ℕ) : ℤ := 2 * (X : ℤ) ^ (2 * m + 1) * sTab q i m * 2 ^ 200 / (cDen q m : ℤ)

/-- `⌈2^200 cₘ(a₊)(i+1)/2^q⌉` (as floor + 1). -/
def eTerm (q i m : ℕ) : ℕ := 2 * AHI ^ (2 * m + 1) * (i + 1) * 2 ^ 200 / cDen q m + 1

def loTerm (q i m : ℕ) : ℤ :=
  (if 0 ≤ sTab q i m then cTerm ALO q i m else cTerm AHI q i m) - eTerm q i m

def hiTerm (q i m : ℕ) : ℤ :=
  (if 0 ≤ sTab q i m then cTerm AHI q i m else cTerm ALO q i m) + 1 + eTerm q i m

def hLo (q i J : ℕ) : ℤ := sumTo (loTerm q i) J
def hHi (q i J : ℕ) : ℤ := sumTo (hiTerm q i) J

noncomputable section

/-- `cₘ(a) = 2a^{2m+1}/(4^m (2m)!)`. -/
def cCoef (m : ℕ) (a : ℝ) : ℝ := 2 * a ^ (2 * m + 1) / (4 ^ m * ((2 * m)! : ℝ))

theorem cCoef_mono (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : cCoef m a ≤ cCoef m b := by
  unfold cCoef
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by norm_num)

theorem cTerm_le (X q i m : ℕ) :
    (cTerm X q i m : ℝ) / 2 ^ 200 ≤ cCoef m ((X : ℝ) / 10 ^ 24) * ((sTab q i m : ℝ) / 2 ^ q) ∧
      cCoef m ((X : ℝ) / 10 ^ 24) * ((sTab q i m : ℝ) / 2 ^ q) ≤ ((cTerm X q i m : ℝ) + 1) / 2 ^ 200 := by
  have hD : 0 < cDen q m := by unfold cDen; positivity
  have hS : (0 : ℝ) < 2 ^ 200 := by positivity
  set N : ℤ := 2 * (X : ℤ) ^ (2 * m + 1) * sTab q i m * 2 ^ 200
  have hval : cCoef m ((X : ℝ) / 10 ^ 24) * ((sTab q i m : ℝ) / 2 ^ q) = (N : ℝ) / (cDen q m : ℝ) / 2 ^ 200 := by
    simp only [N, cCoef, cDen]; push_cast
    rw [div_pow, ← pow_mul]
    field_simp
    ring
  rw [hval]
  unfold cTerm
  constructor
  · exact div_le_div_of_nonneg_right (floor_div_le N hD) hS.le
  · exact div_le_div_of_nonneg_right (lt_floor_div_add_one N hD).le hS.le

theorem eTerm_ge (q i m : ℕ) :
    cCoef m ((AHI : ℝ) / 10 ^ 24) * (((i : ℝ) + 1) / 2 ^ q) ≤ (eTerm q i m : ℝ) / 2 ^ 200 := by
  have hD : 0 < cDen q m := by unfold cDen; positivity
  have hS : (0 : ℝ) < 2 ^ 200 := by positivity
  have hA := div_le_nat_div_add_one (2 * AHI ^ (2 * m + 1) * (i + 1) * 2 ^ 200) hD
  have hval : cCoef m ((AHI : ℝ) / 10 ^ 24) * (((i : ℝ) + 1) / 2 ^ q) =
      ((2 * AHI ^ (2 * m + 1) * (i + 1) * 2 ^ 200 : ℕ) : ℝ) / (cDen q m : ℝ) / 2 ^ 200 := by
    simp only [cCoef, cDen]; push_cast
    rw [div_pow, ← pow_mul]
    field_simp
    ring
  rw [hval]
  unfold eTerm
  exact div_le_div_of_nonneg_right hA hS.le

/-- **One term, for `a ∈ [a₋, a₊]`.** -/
theorem term_bounds (q i m : ℕ) {a : ℝ} (ha1 : (ALO : ℝ) / 10 ^ 24 ≤ a) (ha2 : a ≤ (AHI : ℝ) / 10 ^ 24) :
    (loTerm q i m : ℝ) / 2 ^ 200 ≤ cCoef m a * legMoment i m ∧
      cCoef m a * legMoment i m ≤ (hiTerm q i m : ℝ) / 2 ^ 200 := by
  have ha0 : (0 : ℝ) ≤ (ALO : ℝ) / 10 ^ 24 := by positivity
  have hc0 : 0 ≤ cCoef m a := by unfold cCoef; have : 0 ≤ a := ha0.trans ha1; positivity
  have hclo := cCoef_mono m ha0 ha1
  have hchi := cCoef_mono m (ha0.trans ha1) ha2
  have hs := abs_legMoment_sub_sTab q i m
  set σ : ℝ := (sTab q i m : ℝ) / 2 ^ q
  set ε : ℝ := ((i : ℝ) + 1) / 2 ^ q
  have hε : 0 ≤ ε := by positivity
  have hsd := abs_le.mp hs
  -- `|cₘ(a)sᵢₘ − cₘ(a)σ| ≤ cₘ(a₊)ε`
  have herr : |cCoef m a * legMoment i m - cCoef m a * σ| ≤ cCoef m ((AHI : ℝ) / 10 ^ 24) * ε := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hchi hs (abs_nonneg _) (hc0.trans hchi)
  have hE := eTerm_ge q i m
  obtain ⟨lA, uA⟩ := cTerm_le ALO q i m
  obtain ⟨lB, uB⟩ := cTerm_le AHI q i m
  unfold loTerm hiTerm
  rw [abs_le] at herr
  by_cases hσ : 0 ≤ sTab q i m
  · have hσr : 0 ≤ σ := by simp only [σ]; positivity
    have m1 : cCoef m ((ALO : ℝ) / 10 ^ 24) * σ ≤ cCoef m a * σ := mul_le_mul_of_nonneg_right hclo hσr
    have m2 : cCoef m a * σ ≤ cCoef m ((AHI : ℝ) / 10 ^ 24) * σ := mul_le_mul_of_nonneg_right hchi hσr
    rw [if_pos hσ, if_pos hσ]
    push_cast
    constructor <;> linarith [herr.1, herr.2]
  · have hσr : σ ≤ 0 := by
      simp only [σ]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact_mod_cast (not_le.mp hσ).le
    have m1 : cCoef m ((AHI : ℝ) / 10 ^ 24) * σ ≤ cCoef m a * σ := mul_le_mul_of_nonpos_right hchi hσr
    have m2 : cCoef m a * σ ≤ cCoef m ((ALO : ℝ) / 10 ^ 24) * σ := mul_le_mul_of_nonpos_right hclo hσr
    rw [if_neg hσ, if_neg hσ]
    push_cast
    constructor <;> linarith [herr.1, herr.2]

/-- The truncated cosh series as a sum of `cₘ(a) sᵢₘ`. -/
theorem series_eq (a : ℝ) (i J : ℕ) :
    2 * a * ∑ m ∈ range J, (a / 2) ^ (2 * m) / ((2 * m)! : ℝ) * legMoment i m =
      ∑ m ∈ range J, cCoef m a * legMoment i m := by
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold cCoef
  rw [div_pow, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num, pow_succ]
  have : ((2 * m)! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **`hᵢ` enclosed**, for `a ∈ [a₋, a₊]` and `(a/2)² ≤ (2J+1)(2J+2)/2`. -/
theorem h_bounds (q i J : ℕ) {a : ℝ} (ha1 : (ALO : ℝ) / 10 ^ 24 ≤ a) (ha2 : a ≤ (AHI : ℝ) / 10 ^ 24)
    (hJ : (a / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) :
    (hLo q i J : ℝ) / 2 ^ 200 - Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) * tailCosh a J ≤ ⟪legLp a i, coshLp a⟫ ∧
      ⟪legLp a i, coshLp a⟫ ≤ (hHi q i J : ℝ) / 2 ^ 200 + Real.sqrt (2 * a / (4 * (i : ℝ) + 1)) * tailCosh a J := by
  have ha : 0 < a := lt_of_lt_of_le (by unfold ALO; positivity) ha1
  have htr := abs_inner_legLp_coshLp_sub_le ha hJ i
  rw [series_eq] at htr
  rw [abs_le] at htr
  have hlo : (hLo q i J : ℝ) / 2 ^ 200 ≤ ∑ m ∈ range J, cCoef m a * legMoment i m := by
    unfold hLo; rw [sumTo_eq]; push_cast; rw [Finset.sum_div]
    exact sum_le_sum fun m _ => (term_bounds q i m ha1 ha2).1
  have hhi : ∑ m ∈ range J, cCoef m a * legMoment i m ≤ (hHi q i J : ℝ) / 2 ^ 200 := by
    unfold hHi; rw [sumTo_eq]; push_cast; rw [Finset.sum_div]
    exact sum_le_sum fun m _ => (term_bounds q i m ha1 ha2).2
  constructor <;> linarith [htr.1, htr.2]

end
end RHClose.HValue

#print axioms RHClose.HValue.term_bounds
#print axioms RHClose.HValue.h_bounds
