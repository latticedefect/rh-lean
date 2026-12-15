-- MOVED from intake/raw/plans_2026-11-16/modular_bootstrap/Midpoint.lean@b75b7a677 (whole file, raw).
/-
`RH.Bootstrap.Midpoint` — the midpoint `½` read through the Kerr rungs: a mirror pair `ρ, 1 − ρ` as the two horizons of
the quadratic `x² − x + ρ(1 − ρ)`; the golden pair as the case `ρ(1 − ρ) = −1`; the ladder values `4cos²θ` as rungs with
the mirror `D ↦ 4 − D`; the hole whose horizons are the order-3 and order-6 values; the flip of the hole of the prime 2
on the radii `1, √2, √3, 2`; the gap between the photon value `p + 1` and the bound `2√p`.
-/
import Mathlib
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov16.Bootstrap
import Definitions.Def_RH_Thesis_GraphCasimir

namespace RH.Bootstrap.Midpoint

open RH.KerrComplexTime RH.Thesis.GraphCasimir

/-! ## The pair as two horizons -/

/-- The pair `ρ, 1 − ρ` is the pair of roots of `x² − x + ρ(1 − ρ)`: the horizon quadratic `r² − 2Mr + a²` with
`2M = 1` and `a² = ρ(1 − ρ)`. This puts a zero and its reflection in the same form as the two horizons of a rung. -/
theorem pair_horizon (ρ x : ℂ) : (x - ρ) * (x - (1 - ρ)) = x ^ 2 - x + casimir ρ := by
  unfold casimir; ring

/-- The pair `ρ, 1 − ρ` has sum `1` for every `ρ`. The sum of the pair therefore carries no condition on `ρ`; the
condition is in the product `ρ(1 − ρ)`. -/
theorem pair_sum (ρ : ℂ) : ρ + (1 - ρ) = 1 := by ring

/-- A complex number has real part `½` iff `ρ(1 − ρ)` is real and at least `¼`. In the horizon form this is `a²` real
and at least `M²`: the critical line is the side of the quadratic where the two roots are conjugate or equal. -/
theorem re_half_iff (ρ : ℂ) : ρ.re = 1 / 2 ↔ (casimir ρ).im = 0 ∧ (1 / 4 : ℝ) ≤ (casimir ρ).re := by
  have him : (casimir ρ).im = ρ.im * (1 - 2 * ρ.re) := by
    unfold casimir; simp [Complex.mul_im]; ring
  have hre : (casimir ρ).re = ρ.re - ρ.re ^ 2 + ρ.im ^ 2 := by
    unfold casimir; simp [Complex.mul_re]; ring
  constructor
  · intro h
    rw [him, hre, h]
    exact ⟨by ring, by nlinarith [sq_nonneg ρ.im]⟩
  · rintro ⟨h1, h2⟩
    rw [him] at h1; rw [hre] at h2
    rcases mul_eq_zero.mp h1 with h | h
    · rw [h] at h2
      have h0 : (ρ.re - 1 / 2) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := (pow_eq_zero_iff (two_ne_zero)).mp h0
      linarith
    · linarith

/-- The golden pair has sum `1` and `φ(1 − φ) = −1`, and `φ` does not have real part `½`. The golden pair is on the
side of the quadratic with two real, separate roots, the opposite side from a pair on the critical line. -/
theorem golden_pair :
    Real.goldenRatio + Real.goldenConj = 1 ∧ Real.goldenRatio * (1 - Real.goldenRatio) = -1 ∧
      ((Real.goldenRatio : ℂ)).re ≠ 1 / 2 := by
  refine ⟨Real.goldenRatio_add_goldenConj, by linear_combination (-1 : ℝ) * Real.goldenRatio_sq, ?_⟩
  simp only [Complex.ofReal_re]
  have := Real.one_lt_goldenRatio
  linarith

/-- At `M = a = ½` both horizons are at `½` and their sum is `1`. This is the one hole of the family `2M = 1` whose two
horizons are the same point. -/
theorem extremal_half : rp (1 / 2) (1 / 2) = 1 / 2 ∧ rm (1 / 2) (1 / 2) = 1 / 2 ∧
    rp (1 / 2) (1 / 2) + rm (1 / 2) (1 / 2) = 1 := by
  have hD : D (1 / 2) (1 / 2) = 0 := by unfold D; norm_num
  refine ⟨by unfold rp; rw [hD]; norm_num, by unfold rm; rw [hD]; norm_num, ?_⟩
  rw [rp_add_rm]; norm_num

/-- `ρ = 1 − ρ` iff `ρ = ½`. A pair `ρ, 1 − ρ` is one point only at `½`, so for a zero the two members are never the
same point; the critical line asks for equal real parts only. -/
theorem same_iff (ρ : ℂ) : ρ = 1 - ρ ↔ ρ = 1 / 2 := by
  constructor
  · intro h; linear_combination (1 / 2 : ℂ) * h
  · intro h; rw [h]; norm_num

/-! ## The shape of the rung's hole -/

/-- For the hole of rung `D > 2`, `r₊² / (r₊² + a²) = 1 − 1/D`: the squared ratio of the polar to the equatorial axis
of the outer horizon. It tends to `1` as `D` grows, so the horizon of a high rung is nearly round. -/
theorem axis_ratio {D : ℝ} (hD : 2 < D) :
    rp (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 /
      (rp (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 + (Real.sqrt (D - 1) / 2) ^ 2) = 1 - 1 / D := by
  obtain ⟨h1, _⟩ := foldKerr_horizons hD
  have hsp : RH.FoldOrbits.spinAxis D = (D - 1) / 2 := by unfold RH.FoldOrbits.spinAxis; ring
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have ha : (Real.sqrt (D - 1) / 2) ^ 2 = (D - 1) / 4 := by rw [div_pow, hs]; norm_num
  have hden : ((D - 1) / 2) ^ 2 + (D - 1) / 4 = (D - 1) * D / 4 := by ring
  have hD0 : D ≠ 0 := by intro h; linarith
  have hD1 : D - 1 ≠ 0 := by intro h; linarith
  rw [h1, hsp, ha, hden]
  field_simp
  norm_num

/-- For the hole of rung `D > 2`, `(a/M)² = 1 − ((D − 2)/D)²`. The spin equals the mass only in the limit `D = 2`, the
rung where the horizons coincide; the round end and the coinciding end are opposite ends of the ladder. -/
theorem spin_ratio {D : ℝ} (hD : 2 < D) :
    (Real.sqrt (D - 1) / 2 / (D / 4)) ^ 2 = 1 - ((D - 2) / D) ^ 2 := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hD0 : D ≠ 0 := by intro h; linarith
  rw [div_pow, div_pow, div_pow, hs]
  field_simp
  ring

/-! ## Ladder values as rungs -/

/-- `φ² + 1` and `φ̄² + 1` solve `D² − 5D + 5 = 0`; they add to `2 + 3`; `φ² + φ̄² = 3` and `φ² φ̄² = 1`. The two rungs
whose surface-gravity ratio is golden are tied to the ladder values `2` and `3` of the orders 4 and 6. -/
theorem golden_rungs :
    (Real.goldenRatio ^ 2 + 1) ^ 2 - 5 * (Real.goldenRatio ^ 2 + 1) + 5 = 0 ∧
    (Real.goldenConj ^ 2 + 1) ^ 2 - 5 * (Real.goldenConj ^ 2 + 1) + 5 = 0 ∧
    (Real.goldenRatio ^ 2 + 1) + (Real.goldenConj ^ 2 + 1) = 2 + 3 ∧
    Real.goldenRatio ^ 2 + Real.goldenConj ^ 2 = 3 ∧
    Real.goldenRatio ^ 2 * Real.goldenConj ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (Real.goldenRatio ^ 2 + Real.goldenRatio - 1) * Real.goldenRatio_sq
  · linear_combination (Real.goldenConj ^ 2 + Real.goldenConj - 1) * Real.goldenConj_sq
  · linear_combination Real.goldenRatio_sq + Real.goldenConj_sq + Real.goldenRatio_add_goldenConj
  · linear_combination Real.goldenRatio_sq + Real.goldenConj_sq + Real.goldenRatio_add_goldenConj
  · linear_combination (Real.goldenRatio * Real.goldenConj - 1) * Real.goldenRatio_mul_goldenConj

/-- For every real `r`, `cosh(πr/2)/(4√2) + 1/16 − cosh(πr/3)/(3√3) > 0`. In the difference of the two triangle
kernels the order-4 term with the constant is never equal to the order-6 term at a real spectral parameter, so the
two do not cancel on the critical line. -/
theorem elliptic_no_cancel (r : ℝ) :
    0 < Real.cosh (Real.pi * r / 2) / (4 * Real.sqrt 2) + 1 / 16
      - Real.cosh (Real.pi * r / 3) / (3 * Real.sqrt 3) := by
  have h2 : Real.pi * r / 2 = 3 * (Real.pi * r / 6) := by ring
  have h3 : Real.pi * r / 3 = 2 * (Real.pi * r / 6) := by ring
  rw [h2, h3, Real.cosh_three_mul, Real.cosh_two_mul, Real.sinh_sq]
  have hc : 1 ≤ Real.cosh (Real.pi * r / 6) := Real.one_le_cosh _
  generalize Real.cosh (Real.pi * r / 6) = c at hc ⊢
  have hu : 0 ≤ c - 1 := by linarith
  have h2le : Real.sqrt 2 ≤ 1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3ge : (1.732 : ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
  have hA : (0.1767 : ℝ) ≤ 1 / (4 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [h2le]
  have hB : 1 / (3 * Real.sqrt 3) ≤ (0.19246 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [h3ge]
  have e1 : (4 * c ^ 3 - 3 * c) / (4 * Real.sqrt 2) = (4 * c ^ 3 - 3 * c) * (1 / (4 * Real.sqrt 2)) := by ring
  have e2 : (c ^ 2 + (c ^ 2 - 1)) / (3 * Real.sqrt 3) = (c ^ 2 + (c ^ 2 - 1)) * (1 / (3 * Real.sqrt 3)) := by ring
  rw [e1, e2]
  generalize 1 / (4 * Real.sqrt 2) = a at hA ⊢
  generalize 1 / (3 * Real.sqrt 3) = b at hB ⊢
  have hP : 1 ≤ 4 * c ^ 3 - 3 * c := by nlinarith [mul_nonneg hu (sq_nonneg (2 * c + 1))]
  have hQ : 1 ≤ c ^ 2 + (c ^ 2 - 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0:ℝ) ≤ 4 * c ^ 3 - 3 * c),
    mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ c ^ 2 + (c ^ 2 - 1)),
    mul_nonneg hu hu, mul_nonneg (mul_nonneg hu hu) hu, hu]

/-- `4cos²θ + 4cos²(π/2 − θ) = 4`. The ladder value and its mirror under `θ ↦ π/2 − θ` add to `4`, the same sum as a
rung `D` and its reflected rung `4 − D`. -/
theorem ladder_mirror (θ : ℝ) : 4 * Real.cos θ ^ 2 + 4 * Real.cos (Real.pi / 2 - θ) ^ 2 = 4 := by
  rw [Real.cos_pi_div_two_sub]; nlinarith [Real.sin_sq_add_cos_sq θ]

/-- `4cos²(π/4) = 2` and `4 − 2 = 2`. The order-4 ladder value is the one value fixed by the mirror; as a rung it is
`D = 2`, whose line is the critical line. -/
theorem ladder_four_fixed : 4 * Real.cos (Real.pi / 4) ^ 2 = 2 ∧ (4 : ℝ) - 2 = 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num⟩
  rw [Real.cos_pi_div_four]; nlinarith

/-- `4cos²(π/6) = 3`, `4cos²(π/3) = 1`, and rung `1` is definite iff rung `3` is. The order-6 and order-3 ladder values
are a mirror pair of rungs, with lines `Re = ¾` and `Re = ¼`. -/
theorem ladder_six_three : 4 * Real.cos (Real.pi / 6) ^ 2 = 3 ∧ 4 * Real.cos (Real.pi / 3) ^ 2 = 1 ∧
    (RH.FoldOrbits.RungDefinite 1 ↔ RH.FoldOrbits.RungDefinite 3) := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_six]; nlinarith
  · rw [Real.cos_pi_div_three]; norm_num
  · have := RH.HawkingPage.rungDefinite_reflect 3
    norm_num at this
    exact this

/-- `D² − 5D + 5` is `x² − x − 1` at `x = D − 2` and at `x = 3 − D`; `4 − (2 + φ) = φ⁻²` and `4 − (2 + φ̄) = φ²`; the
midpoint of `2 + φ` and `2 + φ̄` is `2 + ½`. The golden rungs are the golden pair shifted by the order-4 value, their
mirrors are the order-5 ladder values, and their midpoint is half a rung above the fixed rung `2`. -/
theorem golden_shift :
    (∀ D : ℝ, D ^ 2 - 5 * D + 5 = (D - 2) ^ 2 - (D - 2) - 1 ∧ D ^ 2 - 5 * D + 5 = (3 - D) ^ 2 - (3 - D) - 1) ∧
    4 - (2 + Real.goldenRatio) = Real.goldenRatio⁻¹ ^ 2 ∧ 4 - (2 + Real.goldenConj) = Real.goldenRatio ^ 2 ∧
    ((2 + Real.goldenRatio) + (2 + Real.goldenConj)) / 2 = 2 + 1 / 2 := by
  refine ⟨fun D => ⟨by ring, by ring⟩, ?_, ?_, ?_⟩
  · rw [Real.inv_goldenRatio]
    linear_combination (-1 : ℝ) * Real.goldenConj_sq - Real.goldenRatio_add_goldenConj
  · linear_combination (-1 : ℝ) * Real.goldenRatio_sq - Real.goldenRatio_add_goldenConj
  · linear_combination (1 / 2 : ℝ) * Real.goldenRatio_add_goldenConj

/-! ## The exchange of the inner and the outer -/

/-- The hole with `M = 2`, `a = √3` has `r₋ = 1` and `r₊ = 3`; `2M − r₋ = r₊` and `2M − r₊ = r₋`; `r₊/r₋ = 4 − 1`;
and each horizon is twice that of the rung `D = 4`. The order-3 value is the inner horizon and the order-6 value the
outer one of twice the photon rung, and the flip that exchanges them fixes the order-4 value `2`. -/
theorem cubic_hexagonal_hole :
    rm 2 (Real.sqrt 3) = 1 ∧ rp 2 (Real.sqrt 3) = 3 ∧
    2 * 2 - rm 2 (Real.sqrt 3) = rp 2 (Real.sqrt 3) ∧ 2 * 2 - rp 2 (Real.sqrt 3) = rm 2 (Real.sqrt 3) ∧
    rp 2 (Real.sqrt 3) / rm 2 (Real.sqrt 3) = 4 - 1 ∧
    rp 2 (Real.sqrt 3) = 2 * rp (4 / 4) (Real.sqrt (4 - 1) / 2) ∧
    rm 2 (Real.sqrt 3) = 2 * rm (4 / 4) (Real.sqrt (4 - 1) / 2) := by
  have hD : D 2 (Real.sqrt 3) = 1 := by
    unfold D; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hrp : rp 2 (Real.sqrt 3) = 3 := by unfold rp; rw [hD]; norm_num
  have hrm : rm 2 (Real.sqrt 3) = 1 := by unfold rm; rw [hD]; norm_num
  obtain ⟨h1, h2⟩ := foldKerr_horizons (D := 4) (by norm_num)
  have hsp : RH.FoldOrbits.spinAxis 4 = 3 / 2 := by unfold RH.FoldOrbits.spinAxis; norm_num
  refine ⟨hrm, hrp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrm, hrp]; norm_num
  · rw [hrm, hrp]; norm_num
  · rw [hrm, hrp]; norm_num
  · rw [hrp, h1, hsp]; norm_num
  · rw [hrm, h2]; norm_num

/-- `D(4 − D) = 16·(D/4)(1 − D/4)`, and `D(4 − D) = 4` iff `D = 2`. A mirror pair of rungs has product sixteen times
the value `σ(1 − σ)` of its line, and the pair is one rung only at `D = 2`. -/
theorem mirror_pair_product (D : ℝ) :
    D * (4 - D) = 16 * ((D / 4) * (1 - D / 4)) ∧ (D * (4 - D) = 4 ↔ D = 2) := by
  refine ⟨by ring, ?_, ?_⟩
  · intro h
    have h0 : (D - 2) ^ 2 = 0 := by nlinarith
    have := (pow_eq_zero_iff (two_ne_zero)).mp h0
    linarith
  · intro h; rw [h]; norm_num

/-- For every `ρ`, `4·Re ρ + 4·Re(1 − ρ̄) = 4`, and the two are equal iff `Re ρ = ½`. The rung of a point and the rung
of its reflection are a mirror pair for every point; the exchange holds off the line as well as on it. -/
theorem zero_rungs (ρ : ℂ) :
    4 * ρ.re + 4 * (1 - (starRingEnd ℂ) ρ).re = 4 ∧
      (4 * ρ.re = 4 * (1 - (starRingEnd ℂ) ρ).re ↔ ρ.re = 1 / 2) := by
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  refine ⟨by ring, ?_, ?_⟩
  · intro h; linarith
  · intro h; rw [h]; norm_num

/-! ## The bound `2√p` against `p + 1`, and the flip at the prime 2 -/

/-- For `p > 1`: `p + 1 − 2√p = (√p − 1)² > 0`, `2 < 2√p`, and `(2 − e)/(p + 1 − e) < 0` for `2 < e ≤ 2√p`. The bound
`2√p` lies strictly below the photon value, which keeps the Euler term of `p` finite, and above `2`, so the term is
negative for eigenvalues between `2` and the bound. -/
theorem ramanujan_gap {p : ℝ} (hp : 1 < p) :
    p + 1 - 2 * Real.sqrt p = (Real.sqrt p - 1) ^ 2 ∧ 0 < p + 1 - 2 * Real.sqrt p ∧ 2 < 2 * Real.sqrt p ∧
      ∀ e : ℝ, 2 < e → e ≤ 2 * Real.sqrt p → (2 - e) / (p + 1 - e) < 0 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h1 : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp
  have hgap : p + 1 - 2 * Real.sqrt p = (Real.sqrt p - 1) ^ 2 := by linear_combination (-1 : ℝ) * hs
  have hpos : 0 < p + 1 - 2 * Real.sqrt p := by rw [hgap]; exact pow_pos (by linarith) 2
  refine ⟨hgap, hpos, by linarith, ?_⟩
  intro e he1 he2
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- The hole of the prime 2 (rung 3) has `r₊ = 1` and `r₋ = ½`. These are the two spheres the flip `r ↦ 3/2 − r`
exchanges. -/
theorem rung3_horizons :
    rp (((2:ℝ) + 1) / 4) (Real.sqrt 2 / 2) = 2 / 2 ∧ rm (((2:ℝ) + 1) / 4) (Real.sqrt 2 / 2) = 1 / 2 :=
  RH.Bootstrap.Kerr.rung_horizons (by norm_num)

/-- Under `r ↦ 3/2 − r` the radii `1, √2, √3, 2` go to `½`, `(√2 − 1)²/2 > 0`, a negative number, and `−½`. Of the
radii beyond the outer horizon only `√2` stays on the positive side, by half the gap between `3` and `2√2`. -/
theorem rung3_flip_shells :
    (3 / 2 - Real.sqrt 1 = 1 / 2) ∧ 3 / 2 - Real.sqrt 2 = (Real.sqrt 2 - 1) ^ 2 / 2 ∧ 0 < 3 / 2 - Real.sqrt 2 ∧
      3 / 2 - Real.sqrt 3 < 0 ∧ 3 / 2 - Real.sqrt 4 = -(1 / 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : 3 / 2 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  refine ⟨by rw [Real.sqrt_one]; norm_num, by linear_combination (-1 / 2 : ℝ) * hs, by linarith, by linarith, ?_⟩
  rw [h4]; norm_num

/-- `(3/2 − √1) + (3/2 − √4) = 0`, `√1 + √4 = 2 + 1`, and two radii have opposite images under `r ↦ 2M − r` iff they
add to `4M`. The radii `1` and `2` land at `½` and `−½` at the prime 2 because they add to `p + 1`. -/
theorem shells_one_four_cancel :
    (3 / 2 - Real.sqrt 1) + (3 / 2 - Real.sqrt 4) = 0 ∧ Real.sqrt 1 + Real.sqrt 4 = 2 + 1 ∧
      ∀ M r r' : ℝ, (2 * M - r) + (2 * M - r') = 0 ↔ r + r' = 4 * M := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by rw [Real.sqrt_one, h4]; norm_num, by rw [Real.sqrt_one, h4]; norm_num, ?_⟩
  intro M r r'; constructor <;> intro h <;> linarith

/-- For `p > 1` with `M = (p + 1)/4`, `a = √p/2`: `2M − 2a = (p + 1 − 2√p)/2 = (√p − 1)²/2`, and `M − a > 0`. The image
of the radius `2a` under the flip, half the gap between the photon value and the bound `2√p`, and the margin by which
the hole of `p` is below extremal are one quantity; it is the least value of the denominator of the Euler term of `p`. -/
theorem gap_three_ways {p : ℝ} (hp : 1 < p) :
    2 * ((p + 1) / 4) - 2 * (Real.sqrt p / 2) = (p + 1 - 2 * Real.sqrt p) / 2 ∧
      (p + 1 - 2 * Real.sqrt p) / 2 = (Real.sqrt p - 1) ^ 2 / 2 ∧
      0 < (p + 1) / 4 - Real.sqrt p / 2 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h1 : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp
  refine ⟨by ring, by linear_combination (-1 / 2 : ℝ) * hs, ?_⟩
  have : 0 < (Real.sqrt p - 1) ^ 2 := pow_pos (by linarith) 2
  nlinarith

/-! ## The swap of the two horizons, the areas, and the golden rung -/

/-- `(r₋ − a cos θ)/(M − a cos θ) + (r₊ − a cos θ)/(M − a cos θ) = 2`. The Euler term of a rung and its copy with the
horizons exchanged add to a constant: the exchanged copy is positive exactly because the term is below `2`, so it
bounds the term from above and not from below. -/
theorem swap_sum {M a : ℝ} (θ : ℝ) (hne : M - a * Real.cos θ ≠ 0) :
    (rm M a - a * Real.cos θ) / (M - a * Real.cos θ) + (rp M a - a * Real.cos θ) / (M - a * Real.cos θ) = 2 := by
  rw [← add_div, div_eq_iff hne]
  have := rp_add_rm (M := M) (a := a)
  linarith

/-- For the hole of rung `D > 2`: `r₋² + a² = D/4` and `r₊² + a² = D(D − 1)/4`, both positive. The two horizon areas
(up to `4π`) are positive at every rung; this holds whatever the sign of the Euler term. -/
theorem rung_areas {D : ℝ} (hD : 2 < D) :
    rm (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 + (Real.sqrt (D - 1) / 2) ^ 2 = D / 4 ∧
    rp (D / 4) (Real.sqrt (D - 1) / 2) ^ 2 + (Real.sqrt (D - 1) / 2) ^ 2 = D * (D - 1) / 4 ∧
    0 < D / 4 ∧ 0 < D * (D - 1) / 4 := by
  obtain ⟨h1, h2⟩ := foldKerr_horizons hD
  have hsp : RH.FoldOrbits.spinAxis D = (D - 1) / 2 := by unfold RH.FoldOrbits.spinAxis; ring
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have ha : (Real.sqrt (D - 1) / 2) ^ 2 = (D - 1) / 4 := by rw [div_pow, hs]; norm_num
  refine ⟨by rw [h2, ha]; ring, by rw [h1, hsp, ha]; ring, by linarith, by nlinarith⟩

/-- `φ√5 = φ + 2`, it solves `D² − 5D + 5 = 0`, the inner surface gravity of the rung `D = φ√5` is `1/√5`, and
`φ√5 · (√5/φ) = 5`. At the golden rung the golden ratio cancels from the inner surface gravity and from the product of
the two golden rungs, leaving `√5`. -/
theorem golden_rung_root_five :
    Real.goldenRatio * Real.sqrt 5 = Real.goldenRatio + 2 ∧
    (Real.goldenRatio * Real.sqrt 5) ^ 2 - 5 * (Real.goldenRatio * Real.sqrt 5) + 5 = 0 ∧
    km (Real.goldenRatio * Real.sqrt 5 / 4) (Real.sqrt (Real.goldenRatio * Real.sqrt 5 - 1) / 2) = 1 / Real.sqrt 5 ∧
    Real.goldenRatio * Real.sqrt 5 * (Real.sqrt 5 / Real.goldenRatio) = 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ := Real.goldenRatio_pos
  have hD : Real.goldenRatio * Real.sqrt 5 = Real.goldenRatio + 2 := by
    rw [Real.goldenRatio]; linear_combination (1 / 2 : ℝ) * h5
  have h2 : 2 < Real.goldenRatio * Real.sqrt 5 := by rw [hD]; linarith
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hD]; linear_combination (1 : ℝ) * Real.goldenRatio_sq
  · rw [(foldKerr_kappa h2).1]
    have e : Real.goldenRatio * Real.sqrt 5 - 2 = Real.goldenRatio := by linarith
    rw [e, div_eq_div_iff (by positivity) h5pos.ne']; ring
  · field_simp
    linear_combination (1 : ℝ) * h5

/-- `(φ + 1)/(φ − 1) = φ³`, `(φ − φ⁻¹)/2 = ½`, `(φ³ − φ⁻³)/2 = 2`, the touch of the rung `φ² + 1` is `log φ`, and
`log φ³ = 3 log φ`. Under the duality `t ↦ (t + 1)/(t − 1)` of the rungs the golden rung is paired with the rung of
`φ³`: in units of `log φ` the two touches are `1` and `3`, with `sinh` values `½` and `2`. -/
theorem golden_touch_dual :
    (Real.goldenRatio + 1) / (Real.goldenRatio - 1) = Real.goldenRatio ^ 3 ∧
    (Real.goldenRatio - Real.goldenRatio⁻¹) / 2 = 1 / 2 ∧
    (Real.goldenRatio ^ 3 - (Real.goldenRatio ^ 3)⁻¹) / 2 = 2 ∧
    Real.log (Real.sqrt ((Real.goldenRatio ^ 2 + 1) - 1)) = Real.log Real.goldenRatio ∧
    Real.log (Real.goldenRatio ^ 3) = 3 * Real.log Real.goldenRatio := by
  have hne : Real.goldenRatio - 1 ≠ 0 := by
    have := Real.one_lt_goldenRatio; intro h; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_iff hne]
    linear_combination (-(Real.goldenRatio ^ 2 + 1)) * Real.goldenRatio_sq
  · rw [Real.inv_goldenRatio]
    linear_combination (1 / 2 : ℝ) * Real.goldenRatio_add_goldenConj
  · rw [← inv_pow, Real.inv_goldenRatio]
    linear_combination
      (((Real.goldenRatio + Real.goldenConj) ^ 2 + (Real.goldenRatio + Real.goldenConj) + 1
          - 3 * (Real.goldenRatio * Real.goldenConj)) / 2) * Real.goldenRatio_add_goldenConj
        - (3 / 2 : ℝ) * Real.goldenRatio_mul_goldenConj
  · rw [add_sub_cancel_right, Real.sqrt_sq Real.goldenRatio_pos.le]
  · rw [Real.log_pow]; norm_num

/-! ## Prograde and retrograde: the twist by half a period -/

section Twist

open RH.Hammer.WeilCohnElkies

/-- `poissonK (−r) θ = poissonK r (θ + π)`. Reversing the spin (`r ↦ −r`, the sign of `p^{−s}`) is the same kernel half
a period later; this is how a character value `−1` acts on the Euler term of a prime. -/
theorem poissonK_twist (r θ : ℝ) : poissonK (-r) θ = poissonK r (θ + Real.pi) := by
  unfold poissonK; rw [Real.cos_add_pi]; ring

/-- For `0 ≤ r < 1`, `poissonK r θ + poissonK (−r) θ = 2·poissonK (r²) (2θ)`. The kernel and its twist add to the
kernel of the squared radius at the doubled angle: a prime inert in a quadratic field enters that field's form through
its norm `p²` only. -/
theorem prograde_retrograde {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    poissonK r θ + poissonK (-r) θ = 2 * poissonK (r ^ 2) (2 * θ) := by
  unfold poissonK
  rw [Real.cos_two_mul]
  have hc := Real.cos_le_one θ
  have hc' := Real.neg_one_le_cos θ
  have hr : 0 < (1 - r) ^ 2 := pow_pos (sub_pos.2 h1) 2
  have dA : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hc h0]
  have dB : 0 < 1 + 2 * r * Real.cos θ + r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hc' h0]
  have eB : 1 - 2 * (-r) * Real.cos θ + (-r) ^ 2 = 1 + 2 * r * Real.cos θ + r ^ 2 := by ring
  have er : 1 - (-r) ^ 2 = 1 - r ^ 2 := by ring
  have e3 : 1 - 2 * r ^ 2 * (2 * Real.cos θ ^ 2 - 1) + (r ^ 2) ^ 2
      = (1 - 2 * r * Real.cos θ + r ^ 2) * (1 + 2 * r * Real.cos θ + r ^ 2) := by ring
  rw [eB, er, e3, div_add_div _ _ dA.ne' dB.ne', ← mul_div_assoc,
    div_left_inj' (mul_ne_zero dA.ne' dB.ne')]
  ring

/-- For `0 ≤ r < 1`, `(1 − P_r(θ)) + (1 − P_{−r}(θ)) = 2(1 − P_{r²}(2θ))`. The Euler term and its twisted copy add to
twice the term of the squared radius: the twisted copy, unlike the copy with the horizons exchanged, is a term of a
form (that of a quadratic field in which the prime is inert). -/
theorem euler_pair {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    (1 - poissonK r θ) + (1 - poissonK (-r) θ) = 2 * (1 - poissonK (r ^ 2) (2 * θ)) := by
  have := prograde_retrograde h0 h1 θ
  linarith

/-- For `0 ≤ q < 1`, `1 − P_q(φ) ≥ −2q/(1 − q)`. At radius `1/√p` the floor of a term is `−2/(√p − 1)`; at the squared
radius `1/p` it is `−2/(p − 1)`: pairing a term with its twist lowers the negative part but does not remove it. -/
theorem term_lower {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (φ : ℝ) : -(2 * q) / (1 - q) ≤ 1 - poissonK q φ := by
  have hc := Real.cos_le_one φ
  have hr : 0 < (1 - q) ^ 2 := pow_pos (sub_pos.2 h1) 2
  have d : 0 < 1 - 2 * q * Real.cos φ + q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hc h0]
  have hq : 0 < 1 - q := sub_pos.2 h1
  have hP : poissonK q φ ≤ (1 + q) / (1 - q) := by
    unfold poissonK
    rw [div_le_div_iff₀ d hq]
    nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 + q)) (sub_nonneg.2 hc)]
  have e : -(2 * q) / (1 - q) = 1 - (1 + q) / (1 - q) := by field_simp; ring
  rw [e]; linarith

end Twist

end RH.Bootstrap.Midpoint
#print axioms RH.Bootstrap.Midpoint.pair_horizon
#print axioms RH.Bootstrap.Midpoint.pair_sum
#print axioms RH.Bootstrap.Midpoint.re_half_iff
#print axioms RH.Bootstrap.Midpoint.golden_pair
#print axioms RH.Bootstrap.Midpoint.extremal_half
#print axioms RH.Bootstrap.Midpoint.same_iff
#print axioms RH.Bootstrap.Midpoint.axis_ratio
#print axioms RH.Bootstrap.Midpoint.spin_ratio
#print axioms RH.Bootstrap.Midpoint.golden_rungs
#print axioms RH.Bootstrap.Midpoint.elliptic_no_cancel
#print axioms RH.Bootstrap.Midpoint.ladder_mirror
#print axioms RH.Bootstrap.Midpoint.ladder_four_fixed
#print axioms RH.Bootstrap.Midpoint.ladder_six_three
#print axioms RH.Bootstrap.Midpoint.golden_shift
#print axioms RH.Bootstrap.Midpoint.cubic_hexagonal_hole
#print axioms RH.Bootstrap.Midpoint.mirror_pair_product
#print axioms RH.Bootstrap.Midpoint.zero_rungs
#print axioms RH.Bootstrap.Midpoint.ramanujan_gap
#print axioms RH.Bootstrap.Midpoint.rung3_horizons
#print axioms RH.Bootstrap.Midpoint.rung3_flip_shells
#print axioms RH.Bootstrap.Midpoint.shells_one_four_cancel
#print axioms RH.Bootstrap.Midpoint.gap_three_ways
#print axioms RH.Bootstrap.Midpoint.swap_sum
#print axioms RH.Bootstrap.Midpoint.rung_areas
#print axioms RH.Bootstrap.Midpoint.golden_rung_root_five
#print axioms RH.Bootstrap.Midpoint.golden_touch_dual
#print axioms RH.Bootstrap.Midpoint.poissonK_twist
#print axioms RH.Bootstrap.Midpoint.prograde_retrograde
#print axioms RH.Bootstrap.Midpoint.euler_pair
#print axioms RH.Bootstrap.Midpoint.term_lower
