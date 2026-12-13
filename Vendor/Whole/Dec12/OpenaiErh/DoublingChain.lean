import Vendor.Whole.Dec12.OpenaiErh.CodeTensor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The doubling Z₂ → E8: the ergosphere, the Frobenius inversion and the code

The record's fold rung `D` is a Kerr black hole with mass `M = D/4` and spin `a = √(D − 1)/2`. The horizon, ergosurface and
flip formulas below are the record's text (`RH.KerrComplexTime.rp`, `rm`, `ergo_mirror`; `RH.FoldOrbits.rungRefl`), restated
with Mathlib only.

- `rung_horizons`: for `D ≥ 2` the horizons are `r₋ = ½` and `r₊ = (D − 1)/2`. At `D = 2` the hole is extremal and both
  horizons are `½`.
- `rung_frobenius`: doubled, the horizons are the Frobenius pair `{1, p}` with `p = D − 1`. Their product is `p` and their sum
  is `1 + p = D`.
- `rung_inversion`: the inversion `r ↦ a²/r` exchanges the two horizons. This is the Frobenius inversion `α ↦ p/α`.
- `ergo_pole`, `ergo_equator`: the outer ergosurface is the outer horizon at the pole and `2M = D/2` at the equator. That is
  the mass of rung `2D`.
- `flip_double`: the doubling `w ↦ 2w` carries the flip of rung `D` to the flip of rung `2D`.
- `frob_double`: under `D ↦ 2D` the Frobenius ratio goes `p ↦ 2p + 1`.
- `card_cube`, `walsh_walsh_frob`: at `D = 2^m` the code of `m` bits has `D` points. Its transform applied twice is
  multiplication by the Frobenius trace `2 r₋ + 2 r₊ = 1 + p` of rung `D`.
- `single_hole`, `e8_rung`: `m = 1` (`D = 2`) is the extremal hole with pair `{1, 1}`. `m = 3` (`D = 8`) is the E8 rung,
  with pair `{1, 7}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Tensor

/-- The outer horizon `r₊ = M + √(M² − a²)`. -/
def kerrRp (M a : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2)

/-- The inner horizon `r₋ = M − √(M² − a²)`. -/
def kerrRm (M a : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - a ^ 2)

/-- The outer ergosurface `r_E(θ) = M + √(M² − a² cos² θ)`. -/
def ergoOut (M a θ : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)

/-- The mass of rung `D`, `D/4`. -/
def rungMass (D : ℝ) : ℝ := D / 4

/-- The spin of rung `D`, `√(D − 1)/2`. -/
def rungSpin (D : ℝ) : ℝ := Real.sqrt (D - 1) / 2

/-- The flip of rung `D`, `w ↦ D/2 − w`. -/
def rungFlip (D : ℝ) (w : ℂ) : ℂ := (D : ℂ) / 2 - w

/-- `√(M² − a²)` at rung `D ≥ 2` is `(D − 2)/4`. -/
theorem rung_disc {D : ℝ} (hD : 2 ≤ D) :
    Real.sqrt (rungMass D ^ 2 - rungSpin D ^ 2) = (D - 2) / 4 := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have h : rungMass D ^ 2 - rungSpin D ^ 2 = ((D - 2) / 4) ^ 2 := by
    simp only [rungMass, rungSpin, div_pow, hs]
    ring
  rw [h]
  exact Real.sqrt_sq (by linarith)

/-- For `D ≥ 2` the horizons of rung `D` are `r₋ = ½` and `r₊ = (D − 1)/2`. -/
theorem rung_horizons {D : ℝ} (hD : 2 ≤ D) :
    kerrRm (rungMass D) (rungSpin D) = 1 / 2 ∧ kerrRp (rungMass D) (rungSpin D) = (D - 1) / 2 := by
  simp only [kerrRm, kerrRp]
  rw [rung_disc hD]
  simp only [rungMass]
  constructor <;> ring

/-- Doubled, the horizons of rung `D ≥ 2` are the Frobenius pair `{1, p}`, `p = D − 1`: product `p`, sum `1 + p = D`. -/
theorem rung_frobenius {D : ℝ} (hD : 2 ≤ D) :
    2 * kerrRm (rungMass D) (rungSpin D) = 1 ∧ 2 * kerrRp (rungMass D) (rungSpin D) = D - 1 ∧
      (2 * kerrRm (rungMass D) (rungSpin D)) * (2 * kerrRp (rungMass D) (rungSpin D)) = D - 1 ∧
      2 * kerrRm (rungMass D) (rungSpin D) + 2 * kerrRp (rungMass D) (rungSpin D) = D := by
  obtain ⟨h1, h2⟩ := rung_horizons hD
  rw [h1, h2]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The inversion `r ↦ a²/r` exchanges the two horizons of rung `D ≥ 2`. -/
theorem rung_inversion {D : ℝ} (hD : 2 ≤ D) :
    rungSpin D ^ 2 / kerrRm (rungMass D) (rungSpin D) = kerrRp (rungMass D) (rungSpin D) ∧
      rungSpin D ^ 2 / kerrRp (rungMass D) (rungSpin D) = kerrRm (rungMass D) (rungSpin D) := by
  have hs : rungSpin D ^ 2 = (D - 1) / 4 := by
    simp only [rungSpin, div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ D - 1)]
    ring
  obtain ⟨h1, h2⟩ := rung_horizons hD
  rw [hs, h1, h2]
  have hne : D - 1 ≠ 0 := by linarith
  constructor
  · ring
  · field_simp
    norm_num

/-- At the pole the outer ergosurface is the outer horizon. -/
theorem ergo_pole (M a : ℝ) : ergoOut M a 0 = kerrRp M a := by
  simp [ergoOut, kerrRp, Real.cos_zero]

/-- At the equator the outer ergosurface of rung `D ≥ 0` is `2M = D/2`, the mass of rung `2D`. -/
theorem ergo_equator {D : ℝ} (hD : 0 ≤ D) :
    ergoOut (rungMass D) (rungSpin D) (Real.pi / 2) = 2 * rungMass D ∧ 2 * rungMass D = rungMass (2 * D) := by
  refine ⟨?_, by simp only [rungMass]; ring⟩
  simp only [ergoOut, Real.cos_pi_div_two]
  rw [show rungMass D ^ 2 - rungSpin D ^ 2 * 0 ^ 2 = rungMass D ^ 2 by ring,
    Real.sqrt_sq (by simp only [rungMass]; linarith)]
  ring

/-- The doubling `w ↦ 2w` carries the flip of rung `D` to the flip of rung `2D`. -/
theorem flip_double (D : ℝ) (w : ℂ) : rungFlip (2 * D) (2 * w) = 2 * rungFlip D w := by
  unfold rungFlip
  push_cast
  ring

/-- Under `D ↦ 2D` the Frobenius ratio `p = 2 r₊ / (2 r₋)` goes to `2p + 1`. -/
theorem frob_double {D : ℝ} (hD : 2 ≤ D) :
    2 * kerrRp (rungMass (2 * D)) (rungSpin (2 * D)) = 2 * (2 * kerrRp (rungMass D) (rungSpin D)) + 1 := by
  rw [(rung_horizons (by linarith : (2 : ℝ) ≤ 2 * D)).2, (rung_horizons hD).2]
  ring

/-- The code of `m` bits has `2^m` points. -/
theorem card_cube (m : ℕ) : Fintype.card (Cube m) = 2 ^ m := by
  simp [Cube]

/-- At rung `D = 2^m`, `m ≥ 1`, the code transform of `m` bits applied twice is multiplication by the Frobenius trace
`2 r₋ + 2 r₊ = 1 + p` of the rung's Kerr hole. -/
theorem walsh_walsh_frob {m : ℕ} (hm : 1 ≤ m) (T : Cube m → ℝ) :
    walsh ℝ (walsh ℝ T) =
      (2 * kerrRm (rungMass (2 ^ m)) (rungSpin (2 ^ m)) + 2 * kerrRp (rungMass (2 ^ m)) (rungSpin (2 ^ m))) • T := by
  have h2 : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
  rw [walsh_walsh, (rung_frobenius h2).2.2.2]

/-- The single hole: rung `2` is extremal (`a = M = ½`), both horizons are `½`, the Frobenius pair is `{1, 1}` and the
inversion fixes it. -/
theorem single_hole :
    rungSpin 2 = rungMass 2 ∧ kerrRm (rungMass 2) (rungSpin 2) = 1 / 2 ∧ kerrRp (rungMass 2) (rungSpin 2) = 1 / 2 := by
  refine ⟨?_, (rung_horizons le_rfl).1, ?_⟩
  · simp only [rungSpin, rungMass]
    norm_num
  · rw [(rung_horizons le_rfl).2]
    norm_num

/-- The E8 rung: `D = 2^3 = 8` has horizons `½` and `7/2`, Frobenius pair `{1, 7}`, and 8 code points. -/
theorem e8_rung :
    kerrRm (rungMass (2 ^ 3)) (rungSpin (2 ^ 3)) = 1 / 2 ∧ kerrRp (rungMass (2 ^ 3)) (rungSpin (2 ^ 3)) = 7 / 2 ∧
      Fintype.card (Cube 3) = 8 := by
  have h : (2 : ℝ) ≤ 2 ^ 3 := by norm_num
  refine ⟨(rung_horizons h).1, ?_, by rw [card_cube]; norm_num⟩
  rw [(rung_horizons h).2]
  norm_num

end RH.OpenAIERH.Tensor
