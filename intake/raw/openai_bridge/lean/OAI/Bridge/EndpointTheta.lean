import OAI.NumberTheory.DirichletL.Endpoint

/-!
# OpenAI's endpoint certificate at boundary `7/8 − 1/48000` (2026-10-20)

OpenAI's `Endpoint.balancedExponent` is the high exponent `E(h)` of paper eq. `common-high-exponent`
at their geometry (`θ = 7/8`, `l_y = 23/48`, `ℓ = 1/6`, `h = 13/16`) with their row count
`balancedRowCount`. The row count does not depend on the lengths.

`highExponent` is the first line of that equation with the boundary `θ` and the lengths as
parameters (`highExponent_openai` recovers theirs). The new geometry keeps `l_x = 17/48`, `h = 13/16`,
`ℓ = 1/6` (so the Mellin offset `c = −11/16` is unchanged) and moves only
`l_y = 23/48 − 1/4000 = 5747/12000` (so `M = 5/6 − 1/4000`, `b = 1/8 − 1/4000`). The low side then
gives `θ = 5/6 − ℓ/6 + M/12 = 7/8 − 1/48000` (`low_side_new`).

* `newExponent_eq`: at the new geometry, `E = balancedExponent + 1/48000 + (1 + δ)/8000`.
* `new_endpoint_margin`: `E < −1/40000` on `0 ≤ δ ≤ 5/6`, `0 ≤ y ≤ 1/2`, by completing the square in `δ`
  (`new_square`); the residual `4AC − B²` is a quartic in `y` with positive coefficients.
-/

namespace OAI.Bridge.EndpointTheta

open SevenEighths.Endpoint

noncomputable section

/-- The new boundary `7/8 − 1/48000`. -/
def thetaNew : ℝ := 41999 / 48000

/-- The new short probe length `l_y = 23/48 − 1/4000`. -/
def lyNew : ℝ := 5747 / 12000

/-- Paper eq. `common-high-exponent` (first line) at `d = h`, with boundary `θ`, short length `l_y`,
slot length `ℓ`, row exponent `h`, bin `δ = 2a − 1`, mean amplitude `q` and row count `R`. -/
def highExponent (θ ly ell h δ q R : ℝ) : ℝ :=
  (1 + δ) / 2 - θ - (1 + δ) / 2 * ly - (1 - (1 + δ) / 2) * ell - (δ / 2 - q) * ell +
    h * (R + δ / 2 - 1 / 6)

/-- At OpenAI's geometry the general exponent is their `balancedExponent`. -/
theorem highExponent_openai (δ y : ℝ) :
    highExponent (7 / 8) (23 / 48) (1 / 6) (13 / 16) δ ((1 / 2 - y) * δ) (balancedRowCount δ y) =
      balancedExponent δ y := by
  unfold highExponent balancedExponent
  ring

/-- The endpoint exponent at the new geometry. -/
def newExponent (δ y : ℝ) : ℝ :=
  highExponent thetaNew lyNew (1 / 6) (13 / 16) δ ((1 / 2 - y) * δ) (balancedRowCount δ y)

theorem newExponent_eq (δ y : ℝ) :
    newExponent δ y = balancedExponent δ y + 1 / 48000 + (1 + δ) / 8000 := by
  unfold newExponent highExponent balancedExponent thetaNew lyNew
  ring

/-- The low side at the new geometry: `1 − h/6 + b/12 = 5/6 − ℓ/6 + M/12 = 7/8 − 1/48000`, and the
target `l_x/2 + b/12 = 3/16 − 1/48000 = C(θ)` with `C(s) = s − 11/16`. -/
theorem low_side_new :
    1 - (13 / 16 : ℝ) / 6 + (lyNew - 17 / 48) / 12 = thetaNew ∧
      (17 / 48 : ℝ) / 2 + (lyNew - 17 / 48) / 12 = thetaNew - 11 / 16 ∧
      (13 / 16 : ℝ) = 1 + 1 / 6 - 17 / 48 ∧ thetaNew < 7 / 8 := by
  unfold lyNew thetaNew
  norm_num

/-! ## The certificate -/

def nA (y : ℝ) : ℝ := 8 / 27 * y ^ 3 + 11747 / 13500 * y ^ 2 + 130997 / 108000 * y + 11341 / 24000

def nB (y : ℝ) : ℝ := -16373 / 405000 * y ^ 2 - 943199 / 1620000 * y - 394991 / 1080000

def nD (y : ℝ) : ℝ :=
  12377374871 / 164025000000 * y ^ 4 + 21588125837 / 82012500000 * y ^ 3 +
    31727490113 / 164025000000 * y ^ 2 + 2215653251 / 54675000000 * y + 12040661 / 291600000000

/-- `2J·(−E − 1/40000)` as a polynomial: quadratic in `δ`, cubic in `y`. -/
def newPoly (δ y : ℝ) : ℝ :=
  2 * balanceDenominator δ y *
      (-(-(1 / 48) + (2 / 3) * δ + δ * (1 / 2 - y) / 6 + 1 / 48000 + (1 + δ) / 8000) - 1 / 40000) +
    (13 / 16) * (2 * balanceDenominator δ y * δ - (5 / 6 - δ) * δ * primeWeight y)

/-- Completing the square in `δ`: `4A·P = (2Aδ + B)² + (4AC − B²)`. -/
theorem new_square (δ y : ℝ) :
    4 * nA y * newPoly δ y = (2 * nA y * δ + nB y) ^ 2 + nD y := by
  unfold nA nB nD newPoly balanceDenominator denominator primeWeight
  ring

theorem nA_pos {y : ℝ} (hy : 0 ≤ y) : 0 < nA y := by
  unfold nA; positivity

theorem nD_pos {y : ℝ} (hy : 0 ≤ y) : 0 < nD y := by
  unfold nD; positivity

theorem newPoly_pos (δ : ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 < newPoly δ y := by
  have h4 : 0 < 4 * nA y * newPoly δ y := by
    rw [new_square]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (nD_pos hy)
  exact pos_of_mul_pos_right h4 (by linarith [nA_pos hy])

/-- **Endpoint certificate at boundary `7/8 − 1/48000`.** -/
theorem new_endpoint_margin {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1 / 2) : newExponent δ y < -(1 / 40000) := by
  obtain ⟨hJlo, _⟩ := balanceDenominator_bounds hδ0 hδ1 hy0 hy1
  have hJ : 0 < balanceDenominator δ y := by linarith
  have key : 2 * balanceDenominator δ y * (-(newExponent δ y) - 1 / 40000) = newPoly δ y := by
    rw [newExponent_eq]
    unfold balancedExponent balancedRowCount balancedCutoff newPoly
    field_simp
    ring
  have hP := newPoly_pos δ hy0
  rw [← key] at hP
  have := pos_of_mul_pos_right hP (by linarith)
  linarith

/-! ## The low side at the new geometry (paper `prop:probe-low`, eq. 5.5)

For a rescaled subset of length `0 ≤ d ≤ 1/6`, the tuple's exponent is `l_x/2 + b/12`, plus half the
row-norm excess of `GeneralRowNorm.general_reflected_exponent` (row length `M' = M − 2d`, slot length
`ℓ' = 1/6 − d`), minus `d` (tuple count `Z^d`, coefficient `Z^{−3d/2}`, `X'^{1/2} = X^{1/2}Z^{−d/2}`). -/

/-- The new row length `M = l_x + l_y = 5/6 − 1/4000`; `M + ℓ ≤ 1`, as `general_reflected_exponent` needs. -/
theorem new_row_length : (17 / 48 : ℝ) + lyNew = 5 / 6 - 1 / 4000 ∧ (17 / 48 : ℝ) + lyNew + 1 / 6 ≤ 1 := by
  unfold lyNew; norm_num

/-- **Low tuple exponent at the new geometry.** Every rescaled subset stays within `C(θ) = θ − 11/16`. -/
theorem low_tuple_exponent_new {d : ℝ} (hd0 : 0 ≤ d) (_hd1 : d ≤ 1 / 6) :
    (17 / 48 : ℝ) / 2 + (lyNew - 17 / 48) / 12 +
        max 0 ((1 + 3 * (1 / 6 - d) - 2 * ((17 / 48 + lyNew) - 2 * d)) / 4) / 2 - d ≤
      thetaNew - 11 / 16 := by
  unfold lyNew thetaNew
  rcases le_total ((1 + 3 * (1 / 6 - d) - 2 * ((17 / 48 + 5747 / 12000) - 2 * d)) / 4) 0 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith

/-- The length conditions of `prop:probe-low` at the new geometry: `Q ≥ 1`, `Y' ≥ 1`, `X' ≥ 1`, the
Gram condition `l_y − d − 11b/6 ≥ 1/12` (so `P_a²/Y' ≪ P_a^{1/6}`), and `P_a = Z^b ≥ 1`. -/
theorem new_low_lengths {d : ℝ} (_hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 6) :
    (1 / 2 - 1 / 4000 : ℝ) ≤ (17 / 48 + lyNew) - 2 * d ∧ 3 / 16 ≤ 17 / 48 - d ∧
      5 / 16 - 1 / 4000 ≤ lyNew - d ∧ 1 / 12 ≤ lyNew - d - 11 * (lyNew - 17 / 48) / 6 ∧
      0 < lyNew - 17 / 48 := by
  unfold lyNew
  refine ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩

end

end OAI.Bridge.EndpointTheta

#print axioms OAI.Bridge.EndpointTheta.new_endpoint_margin
#print axioms OAI.Bridge.EndpointTheta.low_side_new
