import OAI.NumberTheory.DirichletL.Endpoint
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# OpenAI's endpoint certificate with golden row-count inputs (2026-10-20)

OpenAI's row count (Prop. detector-counts) has three inputs:
* the amplification slope `α = 5/6` (sixth powers),
* the inverse capacity `c_M = 1/2` (prime marks charged twice, the double copy),
* the plain capacity `c = 2/9`.

Their `Endpoint.balancedRowCount` is the closed form at those values. This file:
1. writes the closed form with `α, c_M, c` as parameters, recovering theirs exactly (`rowCount_openai`);
2. proves that the count only improves when `α` falls or `c_M` rises (`rowCount_mono_al`, `rowCount_mono_cM`);
3. puts in the golden inputs `α = φ/2 = cos(π/5)` and `c_M = φ⁻¹ = φ − 1`, using Mathlib's φ identities;
4. proves the endpoint certificate at boundary `σ₀ = 8741/10000 < 7/8`, geometry `b = 1/8`
   (`C₀ = −49/3000`, δ-coefficient `5027/7500`, slot `ℓ = 1277/7500`, row exponent `h = 8179/10000`),
   with OpenAI's strict margin `< −1/10000` (`golden_certificate`);
5. shows OpenAI's own inputs fail at the same boundary (`openai_fails_at_8741`).

The golden inputs are hypotheses about two moment estimates (Lemma `marked` and Lemma
`inverse-amplification`); nothing here proves those estimates.
-/

namespace OAI.SevenEighths.GoldenEndpoint

open Real
open scoped goldenRatio

noncomputable section

/-! ## The row count with its three inputs as parameters (`y = 1/2 − x`, as in `Endpoint`) -/

/-- Inverse witness factor `1 − 2 c_M x`. -/
def inverseFactor (cM y : ℝ) : ℝ := 1 - cM + 2 * cM * y
/-- Plain witness factor `2 − 4 c x`. -/
def plainFactor (c y : ℝ) : ℝ := 2 - 2 * c + 4 * c * y
def den (cM c y : ℝ) : ℝ := inverseFactor cM y + plainFactor c y
def weight (cM c y : ℝ) : ℝ := inverseFactor cM y * plainFactor c y
def balance (al cM c δ y : ℝ) : ℝ := (al - δ) * den cM c y + δ * weight cM c y
/-- The balanced row count `1 − δ + (α − δ) δ P / (2 J)`, valid for `δ ≤ α`. -/
def rowCount (al cM c δ y : ℝ) : ℝ :=
  1 - δ + (al - δ) * δ * weight cM c y / (2 * balance al cM c δ y)

/-- At OpenAI's inputs this is exactly their `balancedRowCount`. -/
theorem rowCount_openai (δ y : ℝ) :
    rowCount (5 / 6) (1 / 2) (2 / 9) δ y = Endpoint.balancedRowCount δ y := by
  have hJ : balance (5 / 6) (1 / 2) (2 / 9) δ y = Endpoint.balanceDenominator δ y := by
    unfold balance den weight inverseFactor plainFactor Endpoint.balanceDenominator
      Endpoint.denominator Endpoint.primeWeight
    ring
  have hw : weight (1 / 2) (2 / 9) y = Endpoint.primeWeight y := by
    unfold weight inverseFactor plainFactor Endpoint.primeWeight
    ring
  unfold rowCount Endpoint.balancedRowCount Endpoint.balancedCutoff
  rw [hJ, hw]
  ring

/-! ## Monotonicity: the count improves as `α` falls or `c_M` rises -/

/-- `A a / (B a + C)` is monotone in `a ≥ 0` when `A, C ≥ 0`. -/
theorem frac_mono {A B C a a' : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : a ≤ a')
    (h1 : 0 < B * a + C) (h2 : 0 < B * a' + C) :
    A * a / (B * a + C) ≤ A * a' / (B * a' + C) := by
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg hA hC, sub_nonneg.mpr ha]

theorem rowCount_mono_al {al al' cM c δ y : ℝ} (hδ : 0 < δ) (hal : δ ≤ al) (hle : al ≤ al')
    (hd : 0 < den cM c y) (hw : 0 < weight cM c y) :
    rowCount al cM c δ y ≤ rowCount al' cM c δ y := by
  have key := frac_mono (A := δ * weight cM c y / 2) (B := den cM c y)
    (C := δ * weight cM c y) (a := al - δ) (a' := al' - δ) (by positivity) (by positivity)
    (by linarith) (by nlinarith [mul_pos hδ hw]) (by nlinarith [mul_pos hδ hw])
  unfold rowCount balance
  have e1 : (al - δ) * δ * weight cM c y / (2 * ((al - δ) * den cM c y + δ * weight cM c y)) =
      δ * weight cM c y / 2 * (al - δ) / (den cM c y * (al - δ) + δ * weight cM c y) := by
    rw [mul_comm (den cM c y) (al - δ)]; field_simp
  have e2 : (al' - δ) * δ * weight cM c y / (2 * ((al' - δ) * den cM c y + δ * weight cM c y)) =
      δ * weight cM c y / 2 * (al' - δ) / (den cM c y * (al' - δ) + δ * weight cM c y) := by
    rw [mul_comm (den cM c y) (al' - δ)]; field_simp
  rw [e1, e2]
  linarith

theorem rowCount_mono_cM {al cM cM' c δ y : ℝ} (hδ : 0 ≤ δ) (hal : δ ≤ al)
    (hy1 : y ≤ 1 / 2) (hle : cM' ≤ cM) (hs : 0 < plainFactor c y)
    (hb : 0 < balance al cM c δ y) (hb' : 0 < balance al cM' c δ y) :
    rowCount al cM c δ y ≤ rowCount al cM' c δ y := by
  have hmono : inverseFactor cM y ≤ inverseFactor cM' y := by
    unfold inverseFactor; nlinarith
  have hu : 0 ≤ al - δ := by linarith
  unfold rowCount
  have key := frac_mono (A := (al - δ) * δ * plainFactor c y)
    (B := 2 * ((al - δ) + δ * plainFactor c y)) (C := 2 * ((al - δ) * plainFactor c y))
    (a := inverseFactor cM y) (a' := inverseFactor cM' y) (by positivity) (by positivity) hmono
    (by unfold balance den weight at hb; nlinarith) (by unfold balance den weight at hb'; nlinarith)
  have e : ∀ m, (al - δ) * δ * weight m c y / (2 * balance al m c δ y) =
      (al - δ) * δ * plainFactor c y * inverseFactor m y /
        (2 * ((al - δ) + δ * plainFactor c y) * inverseFactor m y +
          2 * ((al - δ) * plainFactor c y)) := by
    intro m; unfold balance den weight; ring_nf
  rw [e cM, e cM']
  linarith

/-! ## The golden inputs, through Mathlib's φ identities -/

/-- `α = φ/2` is `cos(π/5)` (the pentagonal closure `π = 5·arccos(φ/2)`). -/
theorem golden_al_eq_cos : φ / 2 = cos (π / 5) := by
  rw [cos_pi_div_five]; unfold goldenRatio; ring

/-- `c_M = φ⁻¹ = φ − 1`: the inverse identity plus `φ + ψ = 1`. -/
theorem golden_cM_eq : φ⁻¹ = φ - 1 := by
  rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]

theorem sqrt5_upper : √5 ≤ 223608 / 100000 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem sqrt5_lower : 2236 / 1000 ≤ √5 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- Rational surrogates: `φ/2 ≤ 40451/50000` and `309/500 ≤ φ⁻¹`. -/
theorem golden_al_le : φ / 2 ≤ 40451 / 50000 := by
  unfold goldenRatio; linarith [sqrt5_upper]

theorem golden_cM_ge : (309 / 500 : ℝ) ≤ φ⁻¹ := by
  rw [golden_cM_eq]; unfold goldenRatio; linarith [sqrt5_lower]

/-! ## The endpoint certificate at `σ₀ = 8741/10000` -/

/-- High-side exponent at boundary `8741/10000`, OpenAI's `b = 1/8`, plain capacity `c = 2/9`. -/
def exponent (al cM δ y : ℝ) : ℝ :=
  -(49 / 3000) + (5027 / 7500) * δ + (1277 / 7500) * δ * (1 / 2 - y) -
    (8179 / 10000) * (1 - rowCount al cM (2 / 9) δ y)

/-- Rational surrogates bracketing the golden inputs (`golden_al_le`, `golden_cM_ge`). -/
def surAl : ℝ := 40451 / 50000
def surCM : ℝ := 309 / 500

/-- Completed-square data for the surrogate certificate (exact, from `golden_cert.sage`). -/
def cA (y : ℝ) : ℝ := (3578599/11250000 : ℝ) + (1586237/1125000 : ℝ) * y + (761273/703125 : ℝ) * y ^ 2 + (263062/703125 : ℝ) * y ^ 3
def cB (y : ℝ) : ℝ := (-22581444379/93750000000 : ℝ) + (-313777976941/421875000000 : ℝ) * y + (-11170371199/105468750000 : ℝ) * y ^ 2
def cD (y : ℝ) : ℝ := (1598721632484511142693/237304687500000000000000 : ℝ) + (-5076689132634989639/19775390625000000000000 : ℝ) * y + (-12285953143837734597637/177978515625000000000000 : ℝ) * y ^ 2 + (3566855252443088027741/22247314453125000000000 : ℝ) * y ^ 3 + (804331134845669327399/11123657226562500000000 : ℝ) * y ^ 4

/-- `2J·(−E − 1/10000)`, a polynomial: quadratic in `δ`, cubic in `y`. -/
def certPoly (δ y : ℝ) : ℝ :=
  2 * balance surAl surCM (2 / 9) δ y *
      (-(-(49 / 3000) + (5027 / 7500) * δ + (1277 / 7500) * δ * (1 / 2 - y)) - 1 / 10000) +
    (8179 / 10000) * (2 * balance surAl surCM (2 / 9) δ y * δ -
      (surAl - δ) * δ * weight surCM (2 / 9) y)

/-- Completing the square in `δ`: `4A·P = (2Aδ + B)² + Δ`. -/
theorem cert_square (δ y : ℝ) :
    4 * cA y * certPoly δ y = (2 * cA y * δ + cB y) ^ 2 + cD y := by
  unfold cA cB cD certPoly balance den weight inverseFactor plainFactor surAl surCM
  ring

theorem cA_pos {y : ℝ} (hy0 : 0 ≤ y) : 0 < cA y := by
  unfold cA
  have h2 := pow_nonneg hy0 2
  have h3 := pow_nonneg hy0 3
  nlinarith

/-- The residual `Δ = 4AC − B²` is positive on `[0, 1/2]`. -/
theorem cD_pos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) : 0 < cD y := by
  unfold cD
  nlinarith [mul_nonneg hy0 (sq_nonneg (y - 43 / 200)), pow_nonneg hy0 4,
    mul_nonneg hy0 (sub_nonneg.mpr hy1), pow_nonneg hy0 2, pow_nonneg hy0 3]

theorem certPoly_pos (δ : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) : 0 < certPoly δ y := by
  have h4 : 0 < 4 * cA y * certPoly δ y := by
    rw [cert_square]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (cD_pos hy0 hy1)
  have hA : 0 < 4 * cA y := by linarith [cA_pos hy0]
  exact pos_of_mul_pos_right h4 hA.le

theorem balance_pos {al cM δ y : ℝ} (hal : 0 < al) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ al)
    (hy0 : 0 ≤ y) (hcM0 : 0 ≤ cM) (hcM1 : cM < 1) :
    0 < balance al cM (2 / 9) δ y := by
  unfold balance den weight inverseFactor plainFactor
  have hi : 0 < 1 - cM + 2 * cM * y := by nlinarith
  have hp : 0 < 2 - 2 * (2 / 9 : ℝ) + 4 * (2 / 9) * y := by nlinarith
  have hw := mul_pos hi hp
  rcases hδ0.lt_or_eq with h | h
  · nlinarith [mul_pos h hw, mul_nonneg (sub_nonneg.mpr hδ1) (add_pos hi hp).le]
  · subst h; nlinarith [mul_pos hal (add_pos hi hp)]

/-- **Surrogate certificate.** With `α = 40451/50000`, `c_M = 309/500`, the exponent is
`< −1/10000` on `0 ≤ δ ≤ α`, `0 ≤ y ≤ 1/2`. -/
theorem surrogate_certificate {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ surAl)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    exponent surAl surCM δ y < -(1 / 10000) := by
  have hb : 0 < balance surAl surCM (2 / 9) δ y :=
    balance_pos (by unfold surAl; norm_num) hδ0 hδ1 hy0 (by unfold surCM; norm_num)
      (by unfold surCM; norm_num)
  have key : 2 * balance surAl surCM (2 / 9) δ y * (-(exponent surAl surCM δ y) - 1 / 10000) =
      certPoly δ y := by
    unfold exponent rowCount certPoly
    field_simp
    ring
  have hP := certPoly_pos δ hy0 hy1
  rw [← key] at hP
  have := pos_of_mul_pos_right hP (by linarith)
  linarith

/-! ## The golden row count and its certificate -/

/-- Golden inputs `α = φ/2`, `c_M = φ⁻¹`; above `α` the count is the trivial `1 − δ`. -/
def goldenRowCount (δ y : ℝ) : ℝ :=
  if δ ≤ φ / 2 then rowCount (φ / 2) φ⁻¹ (2 / 9) δ y else 1 - δ

def goldenExponent (δ y : ℝ) : ℝ :=
  -(49 / 3000) + (5027 / 7500) * δ + (1277 / 7500) * δ * (1 / 2 - y) -
    (8179 / 10000) * (1 - goldenRowCount δ y)

theorem golden_inv_lt_one : φ⁻¹ < 1 := by
  rw [golden_cM_eq]; unfold goldenRatio; linarith [sqrt5_upper]

theorem golden_le_surrogate {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ surAl)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    goldenRowCount δ y ≤ rowCount surAl surCM (2 / 9) δ y := by
  have hsur : 0 < surAl := by unfold surAl; norm_num
  have hinv0 : 0 ≤ φ⁻¹ := inv_nonneg.mpr goldenRatio_pos.le
  have hs : 0 < plainFactor (2 / 9) y := by unfold plainFactor; nlinarith
  have hbs : 0 < balance surAl surCM (2 / 9) δ y :=
    balance_pos hsur hδ0 hδ1 hy0 (by unfold surCM; norm_num) (by unfold surCM; norm_num)
  unfold goldenRowCount
  split_ifs with hg
  · rcases hδ0.lt_or_eq with hδ | hδ
    · have hpos : 0 < φ / 2 := by linarith
      have h1 : rowCount (φ / 2) φ⁻¹ (2 / 9) δ y ≤ rowCount surAl φ⁻¹ (2 / 9) δ y := by
        apply rowCount_mono_al hδ hg golden_al_le
        · unfold den inverseFactor plainFactor; nlinarith [golden_inv_lt_one]
        · unfold weight; exact mul_pos (by unfold inverseFactor; nlinarith [golden_inv_lt_one]) hs
      have h2 : rowCount surAl φ⁻¹ (2 / 9) δ y ≤ rowCount surAl surCM (2 / 9) δ y :=
        rowCount_mono_cM hδ0 hδ1 hy1 golden_cM_ge hs
          (balance_pos hsur hδ0 hδ1 hy0 hinv0 golden_inv_lt_one) hbs
      exact h1.trans h2
    · subst hδ; unfold rowCount; simp
  · unfold rowCount
    have hw : 0 ≤ weight surCM (2 / 9) y := by
      unfold weight inverseFactor plainFactor surCM; nlinarith
    have : 0 ≤ (surAl - δ) * δ * weight surCM (2 / 9) y / (2 * balance surAl surCM (2 / 9) δ y) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hδ0) hw) (by linarith)
    linarith

/-- **Golden certificate.** With the golden row-count inputs, OpenAI's endpoint certificate
holds at boundary `8741/10000 < 7/8`, on the whole range `0 ≤ δ ≤ 5/6`, `0 ≤ y ≤ 1/2`. -/
theorem golden_certificate {δ y : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 5 / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    goldenExponent δ y < -(1 / 10000) := by
  by_cases hd : δ ≤ surAl
  · have h := surrogate_certificate hδ0 hd hy0 hy1
    have hr := golden_le_surrogate hδ0 hd hy0 hy1
    unfold exponent at h
    unfold goldenExponent
    linarith
  · rw [not_le] at hd
    have hg : ¬ δ ≤ φ / 2 := by linarith [golden_al_le, show surAl = 40451 / 50000 from rfl]
    unfold goldenExponent goldenRowCount
    simp only [hg, ite_false]
    unfold surAl at hd
    nlinarith [mul_nonneg hδ0 hy0]

/-- OpenAI's own inputs fail at the same boundary: the exponent is positive at `(97/250, 0)`. -/
theorem openai_fails_at_8741 : 0 < exponent (5 / 6) (1 / 2) (97 / 250) 0 := by
  unfold exponent rowCount balance den weight inverseFactor plainFactor
  norm_num

theorem golden_boundary_below_seven_eighths : (8741 / 10000 : ℝ) < 7 / 8 := by norm_num

end

end OAI.SevenEighths.GoldenEndpoint

#print axioms OAI.SevenEighths.GoldenEndpoint.rowCount_openai
#print axioms OAI.SevenEighths.GoldenEndpoint.golden_al_eq_cos
#print axioms OAI.SevenEighths.GoldenEndpoint.golden_cM_eq
#print axioms OAI.SevenEighths.GoldenEndpoint.surrogate_certificate
#print axioms OAI.SevenEighths.GoldenEndpoint.golden_certificate
#print axioms OAI.SevenEighths.GoldenEndpoint.openai_fails_at_8741
