import OAI.NumberTheory.DirichletL.Endpoint
import OAI.NumberTheory.DirichletL.Detector.CentralExponent

/-!
# The photon geometry: OpenAI's high side at `41500/48000` (2026-10-23)

OpenAI's high side bounds the free rows by `Z^{sourceExponent a d R q}` (`ProbeCentralExponent`), and needs
`sourceExponent ≤ θ + c` on four bin types (`balanced_source_margin`, `high_source_margin`,
`floor_source_margin`, `intermediate_source_margin`). `sourceExponentAt` is that exponent with the geometry exposed:
`l_x` (`X = Z^{l_x}`, theirs `17/48`), `l_y` (`Y = Z^{l_y}`, theirs `5747/12000`), slot length `ℓ` (theirs `1/6`);
the contour `17/50` is kept. The Mellin offset is `c = −5/6 + l_x/3 + ℓ/6` (theirs `−11/16`). The row count
(`Endpoint.balancedRowCount`) does not depend on the geometry.

**At OpenAI's geometry the high side cannot reach `41500/48000`** (`openai_geometry_fails`: the balanced bin at
`δ = 2/5`, `y = 0` is `+495.8/48000`). So `LowPhotonFinal.high_band`, stated at OpenAI's geometry, is out of reach
of OpenAI's high method; the photon gain on the low side alone does not move the high side.

**The photon geometry** `ℓ = 31/200`, `l_x = 137/400`, `l_y = 201/400` (row exponent `h = 1 + ℓ − l_x = 13/16` as
before, row length `l_x + l_y + ℓ = 1`, `c = −52/75`). It meets every constraint of OpenAI's design
(`Ceiling.Design`: prime supply `7h ≤ 37ℓ`, small rows, Gram length; `HalfRepair`'s central budget `h < θ`;
`SplitWall`'s photon low side with no penalty and no marked loss), `photon_design`:
* low side with the photon (OpenAI's `b/12` removed, `b = l_y − l_x`): `l_x/2 = θ + c` at `θ = 83/96 = 41500/48000`
  (`photon_low_side`); the reflected tuple exponent stays within `θ + c` for every rescaled subset
  (`photon_low_tuple`), and the photon Gram factor's `P²/Y'` term stays `≤ 1` (`photon_low_lengths`);
* high side, all four bins, margin `1/1000` (`photon_balanced`, `photon_high_bin`, `photon_floor_bin`,
  `photon_intermediate_bin`). The balanced bin is a completed square in `δ` with positive coefficients in `y`.

Without the photon this geometry is worse than OpenAI's (`b/12 = 1/75` puts the low side at `42140/48000`): the
re-tune is available only because the photon removes `b/12`. Nothing here builds the probe at this geometry; that is
OpenAI's chain with these constants in place of `17/48`, `5747/12000`, `1/6` (slots) and `−11/16`.
-/

namespace OAI.Bridge.PhotonGeometry

open SevenEighths.Endpoint

noncomputable section

/-- OpenAI's free-row exponent with the geometry `l_x, l_y, ℓ` exposed. -/
def sourceExponentAt (lx ly ell a d R q : ℝ) : ℝ :=
  lx * (1 / 2 - 17 / 50) + a + 17 / 50 - 1 - a * ly - d * (17 / 50) + d * R + d * (a - 1 / 2) +
    ell * (17 / 50 - 1 / 2 + q)

/-- At OpenAI's geometry it is their `sourceExponent`. -/
theorem sourceExponentAt_openai (a d R q : ℝ) :
    sourceExponentAt (17 / 48) (5747 / 12000) (1 / 6) a d R q =
      SevenEighths.ProbeCentralExponent.sourceExponent a d R q := by
  unfold sourceExponentAt SevenEighths.ProbeCentralExponent.sourceExponent
  ring

/-- The Mellin offset `c = −(1 − z₀) + (1/2 − z₀) l_x + z₀ ℓ` at `z₀ = 1/6`. -/
def offsetAt (lx ell : ℝ) : ℝ := -5 / 6 + lx / 3 + ell / 6

theorem offsetAt_openai : offsetAt (17 / 48) (1 / 6) = -11 / 16 := by
  unfold offsetAt; norm_num

/-- **OpenAI's geometry fails at `41500/48000`**: the balanced bin exponent at `δ = 2/5`, `y = 0` exceeds
`θ + c` by `804379/77880000 ≈ 495.8/48000`. -/
theorem openai_geometry_fails :
    sourceExponentAt (17 / 48) (5747 / 12000) (1 / 6) ((1 + 2 / 5) / 2) (13 / 16)
        (balancedRowCount (2 / 5) 0) ((1 / 2 - 0) * (2 / 5)) - (83 / 96 + offsetAt (17 / 48) (1 / 6)) =
      804379 / 77880000 := by
  unfold sourceExponentAt offsetAt balancedRowCount balancedCutoff balanceDenominator denominator primeWeight
  norm_num

/-! ## The photon geometry -/

def lxP : ℝ := 137 / 400
def lyP : ℝ := 201 / 400
def ellP : ℝ := 31 / 200
def thetaP : ℝ := 83 / 96

/-- The geometry identities: row exponent `13/16`, row length `1`, offset `−52/75`, and the photon low side
`l_x/2 = θ + c` (OpenAI's low exponent is `l_x/2 + b/12`; the photon removes `b/12`). -/
theorem photon_low_side :
    1 + ellP - lxP = 13 / 16 ∧ lxP + lyP + ellP = 1 ∧ offsetAt lxP ellP = -52 / 75 ∧
      lxP / 2 = thetaP + offsetAt lxP ellP ∧ thetaP = 41500 / 48000 ∧
      lxP / 2 + (lyP - lxP) / 12 = 42140 / 48000 + offsetAt lxP ellP := by
  unfold lxP lyP ellP thetaP offsetAt; norm_num

/-- **OpenAI's design constraints at the photon geometry** (`Ceiling.Design` with the photon low side of
`SplitWall.split_low_wall`, `z₀ = 1/6`, contour `17/50`): photon low side `1 − z₀h = θ` with no long-dual penalty
(`M + ℓ ≤ 1`) and no marked loss (`1 + 3ℓ ≤ 2M`); Gram length `1/12 ≤ l_y − 11b/6`; prime supply `7h ≤ 37ℓ`;
small rows `h(17/50 − z₀) ≤ l_y/2`; central budget `h < θ` (`HalfRepair`). -/
theorem photon_design :
    1 - 1 / 6 * (1 + ellP - lxP) + 0 + 0 ≤ thetaP ∧ (lxP + lyP + ellP - 1) / 2 ≤ 0 ∧
      (1 + 3 * ellP - 2 * (lxP + lyP)) / 8 ≤ 0 ∧ 1 / 12 ≤ lyP - 11 * (lyP - lxP) / 6 ∧
      0 ≤ lyP - lxP ∧ 7 * (1 + ellP - lxP) ≤ 37 * ellP ∧
      (1 + ellP - lxP) * (17 / 50 - 1 / 6) ≤ lyP / 2 ∧ 1 + ellP - lxP < thetaP := by
  unfold lxP lyP ellP thetaP; norm_num

/-- The balanced-bin exponent at the photon geometry, minus `θ + c`. -/
def photonExponent (δ y : ℝ) : ℝ :=
  sourceExponentAt lxP lyP ellP ((1 + δ) / 2) (13 / 16) (balancedRowCount δ y) ((1 / 2 - y) * δ) -
    (thetaP + offsetAt lxP ellP)

def pA (y : ℝ) : ℝ := 62 / 225 * y ^ 3 + 809 / 900 * y ^ 2 + 187 / 150 * y + 171 / 400

def pB (y : ℝ) : ℝ := -781 / 9000 * y ^ 2 - 30667 / 54000 * y - 7871 / 27000

def pC (y : ℝ) : ℝ := 1037 / 21600 * y + 2257 / 43200

def pD (y : ℝ) : ℝ :=
  11028917 / 243000000 * y ^ 4 + 3554347 / 27000000 * y ^ 3 + 157883387 / 2916000000 * y ^ 2 +
    16788911 / 1458000000 * y + 12703661 / 2916000000

/-- `2J·(−E − 1/1000) = A δ² + B δ + C`. -/
theorem photon_poly {δ y : ℝ} (hJ : balanceDenominator δ y ≠ 0) :
    2 * balanceDenominator δ y * (-(photonExponent δ y) - 1 / 1000) = pA y * δ ^ 2 + pB y * δ + pC y := by
  unfold photonExponent sourceExponentAt offsetAt lxP lyP ellP thetaP balancedRowCount balancedCutoff
  field_simp
  unfold pA pB pC balanceDenominator denominator primeWeight
  ring

/-- Completing the square: `4A(Aδ² + Bδ + C) = (2Aδ + B)² + (4AC − B²)`. -/
theorem photon_square (δ y : ℝ) :
    4 * pA y * (pA y * δ ^ 2 + pB y * δ + pC y) = (2 * pA y * δ + pB y) ^ 2 + pD y := by
  unfold pA pB pC pD
  ring

/-- **Balanced bin at `41500/48000`**, margin `1/1000`. -/
theorem photon_balanced {δ y : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    photonExponent δ y ≤ -(1 / 1000) := by
  obtain ⟨hJlo, _⟩ := balanceDenominator_bounds hδ0 hδ1 hy0 hy1
  have hJ : 0 < balanceDenominator δ y := by linarith
  have hA : 0 < pA y := by unfold pA; positivity
  have hD : 0 < pD y := by unfold pD; positivity
  have hP : 0 < pA y * δ ^ 2 + pB y * δ + pC y := by
    have h4 : 0 < 4 * pA y * (pA y * δ ^ 2 + pB y * δ + pC y) := by
      rw [photon_square]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) hD
    exact pos_of_mul_pos_right h4 (by linarith)
  rw [← photon_poly hJ.ne'] at hP
  have := pos_of_mul_pos_right hP (by linarith)
  linarith

/-- **High bins** (`5/6 ≤ δ ≤ 1`, count `1 − δ`, amplitude `q ≤ δ/2`), margin `1/1000`. -/
theorem photon_high_bin {δ q : ℝ} (hδ : 5 / 6 ≤ δ) (hq : q ≤ δ / 2) :
    sourceExponentAt lxP lyP ellP ((1 + δ) / 2) (13 / 16) (1 - δ) q - (thetaP + offsetAt lxP ellP) ≤
      -(1 / 1000) := by
  unfold sourceExponentAt offsetAt lxP lyP ellP thetaP
  linarith

/-- **Floor bin** (`a = 51/100`, count `1`, `q ≤ 1/100`), margin `1/1000`. -/
theorem photon_floor_bin {q : ℝ} (hq : q ≤ 1 / 100) :
    sourceExponentAt lxP lyP ellP (51 / 100) (13 / 16) 1 q - (thetaP + offsetAt lxP ellP) ≤ -(1 / 1000) := by
  unfold sourceExponentAt offsetAt lxP lyP ellP thetaP
  linarith

/-- **Intermediate bins** (`0 ≤ δ ≤ 5/6`, count `76/75 − 2δ/3`, `q ≤ δ/2`, `d ≤ 1/2`), margin `1/1000`. -/
theorem photon_intermediate_bin {δ q d : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 6) (hq : q ≤ δ / 2)
    (hd : d ≤ 1 / 2) :
    sourceExponentAt lxP lyP ellP ((1 + δ) / 2) d (76 / 75 - (2 / 3) * δ) q - (thetaP + offsetAt lxP ellP) ≤
      -(1 / 1000) := by
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ 101 / 150 - δ / 6 by linarith)
  unfold sourceExponentAt offsetAt lxP lyP ellP thetaP
  nlinarith

/-! ## The low side at the photon geometry

As in `EndpointTheta.low_tuple_exponent_new`, with `b/12` removed: a rescaled subset of length `0 ≤ d ≤ ℓ` has
exponent `l_x/2 + (half the row-norm excess at row length M − 2d, slot length ℓ − d) − d`. -/

/-- **Low tuple exponent at the photon geometry**: within `θ + c` for every `0 ≤ d ≤ ℓ`. -/
theorem photon_low_tuple {d : ℝ} (hd0 : 0 ≤ d) (_hd1 : d ≤ ellP) :
    lxP / 2 + max 0 ((1 + 3 * (ellP - d) - 2 * ((lxP + lyP) - 2 * d)) / 4) / 2 - d ≤
      thetaP + offsetAt lxP ellP := by
  unfold lxP lyP ellP thetaP offsetAt
  rcases le_total ((1 + 3 * (31 / 200 - d) - 2 * ((137 / 400 + 201 / 400) - 2 * d)) / 4) 0 with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h]; linarith

/-- The photon Gram factor's length conditions: `Q ≥ 1`, `X' ≥ 1`, `Y' ≥ 1`, `P²/Y' ≤ 1` (`l_y − d ≥ 2b`) and
`P = Z^b ≥ 1`, with `b = l_y − l_x = 4/25`. -/
theorem photon_low_lengths {d : ℝ} (_hd0 : 0 ≤ d) (hd1 : d ≤ ellP) :
    1 / 2 ≤ (lxP + lyP) - 2 * d ∧ 0 < lxP - d ∧ 0 < lyP - d ∧ 2 * (lyP - lxP) ≤ lyP - d ∧
      0 < lyP - lxP := by
  unfold lxP lyP ellP at *
  refine ⟨by linarith, by linarith, by linarith, by linarith, by norm_num⟩

end

end OAI.Bridge.PhotonGeometry

#print axioms OAI.Bridge.PhotonGeometry.photon_balanced
#print axioms OAI.Bridge.PhotonGeometry.photon_intermediate_bin
#print axioms OAI.Bridge.PhotonGeometry.openai_geometry_fails
