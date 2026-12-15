-- MOVED from intake/raw/plans_2026-11-16/shell_ladder/ShellLadder.lean@b75b7a677 (whole file, raw).
import Mathlib
import Definitions.Def_RH_Triangle_HornWick
import Definitions.Def_RH_Lattice_ThermoPacking
import Theorems.Thm_RH_HornWick_Cusp_ladderS_three
import Theorems.Thm_RH_HornWick_Cusp_ladderS_four
import Theorems.Thm_RH_HornWick_Cusp_ladderS_six
import Vendor.Whole.Nov07.KerrComplexTime

/-!
# Lattice shells and the torsion ladder; the flip on the shells of the rung-3 Kerr black hole

The sum of two vectors of equal length at angle `2π/n` has squared length `4 cos²(π/n)` times theirs, and
`4 cos²(π/n)` is the ladder value `RH.HornWick.Cusp.ladderS n`. For the face-centred cubic lattice `D₃` the nearest
neighbours meet at 120°, 90°, 60° and 0°, so their sums lie on the shells of squared radius 1, 2, 3, 4 times the first:
the ladder values of the orders 3, 4, 6 and the ladder's edge.

The rung-3 Kerr black hole has `M = ¾`, `r₊ = 1`, `r₋ = ½`. With the first shell on the outer horizon the shells sit at
`1, √2, √3, 2`, and the flip `r ↦ 2M − r` sends them to `½, 3/2 − √2 > 0, 3/2 − √3 < 0, −½`.

Also here: the curve `r = M` at the half flip, written in the two Hecke numbers `p + 1` and `2√p` of the level
`p = D − 1`; and the forms `x² + t·xy + y²` on the pair of horizons and on the pair of roots of a Hecke factor.

No statement here concludes the Riemann hypothesis or an equivalent, and no door applies these.
-/

namespace RH.ShellLadder

open RH.HornWick.Cusp RH.KerrComplexTime

/-! ## Shells are rungs -/

/-- Two vectors of the same length at angle `2x`: their sum has squared length `4 cos² x` times theirs. It is the step
from a pair of neighbours to the shell their sum lies on. -/
theorem sum_of_neighbours {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) (x : ℝ)
    (hw : ‖w‖ = ‖v‖) (hvw : inner ℝ v w = ‖v‖ ^ 2 * Real.cos (2 * x)) :
    ‖v + w‖ ^ 2 = 4 * Real.cos x ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, hw, hvw, Real.cos_two_mul]; ring

/-- At the angle `2π/n` the factor is the ladder value of projective order `n`: the shell of a sum of two neighbours
is a rung of the torsion ladder. -/
theorem sum_of_neighbours_ladder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) (n : ℕ)
    (hw : ‖w‖ = ‖v‖) (hvw : inner ℝ v w = ‖v‖ ^ 2 * Real.cos (2 * (Real.pi / n))) :
    ‖v + w‖ ^ 2 = ladderS n * ‖v‖ ^ 2 := by
  rw [sum_of_neighbours v w (Real.pi / n) hw hvw]; rfl

/-- Neighbours at 120°, 90°, 60° have their sum at squared radius 1, 2, 3 times their own: the ladder values of the
orders 3, 4 and 6. -/
theorem shells_are_rungs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E) (hw : ‖w‖ = ‖v‖) :
    (inner ℝ v w = ‖v‖ ^ 2 * Real.cos (2 * (Real.pi / (3:ℕ))) → ‖v + w‖ ^ 2 = 1 * ‖v‖ ^ 2) ∧
    (inner ℝ v w = ‖v‖ ^ 2 * Real.cos (2 * (Real.pi / (4:ℕ))) → ‖v + w‖ ^ 2 = 2 * ‖v‖ ^ 2) ∧
    (inner ℝ v w = ‖v‖ ^ 2 * Real.cos (2 * (Real.pi / (6:ℕ))) → ‖v + w‖ ^ 2 = 3 * ‖v‖ ^ 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [sum_of_neighbours_ladder v w 3 hw h, ladderS_three]
  · rw [sum_of_neighbours_ladder v w 4 hw h, ladderS_four]
  · rw [sum_of_neighbours_ladder v w 6 hw h, ladderS_six]

/-- In the record's `ℤ³` coordinates: the norm of a sum is the two norms plus twice the inner product. -/
theorem nrm_add (v w : ℤ × ℤ × ℤ) :
    Thermo47.nrm (v + w) = Thermo47.nrm v + Thermo47.nrm w + 2 * Thermo47.inner v w := by
  simp only [Thermo47.nrm, Thermo47.inner, Prod.fst_add, Prod.snd_add]; ring

/-- For two minimal vectors of the face-centred cubic lattice (norm 2) the sum has norm 2, 4, 6 or 8 as their inner
product is −1, 0, 1 or 2: the shells 1, 2, 3, 4, reached from neighbours at 120°, 90°, 60° and 0°. -/
theorem fcc_shell_of_neighbours (v w : ℤ × ℤ × ℤ) (hv : Thermo47.nrm v = 2) (hw : Thermo47.nrm w = 2) :
    (Thermo47.inner v w = -1 → Thermo47.nrm (v + w) = 2) ∧ (Thermo47.inner v w = 0 → Thermo47.nrm (v + w) = 4) ∧
    (Thermo47.inner v w = 1 → Thermo47.nrm (v + w) = 6) ∧ (Thermo47.inner v w = 2 → Thermo47.nrm (v + w) = 8) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [nrm_add, hv, hw, h] <;> norm_num

/-- In squares the order-6 shell minus the order-4 shell is the first shell: `(√3 − √2)(√3 + √2) = 1`. -/
theorem hex_sub_quartic : (Real.sqrt 3 - Real.sqrt 2) * (Real.sqrt 3 + Real.sqrt 2) = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-! ## The flip on the shells of the rung-3 Kerr black hole -/

/-- The Kerr black hole of the fold rung `D = 3` (`M = ¾`, `a = √2/2`) has horizons `r₊ = 1` and `r₋ = ½`: the outer
horizon is twice the inner. -/
theorem rung3_horizons :
    rp (3 / 4) (Real.sqrt (3 - 1) / 2) = 1 ∧ rm (3 / 4) (Real.sqrt (3 - 1) / 2) = 1 / 2 := by
  obtain ⟨h1, h2⟩ := foldKerr_horizons (D := 3) (by norm_num)
  refine ⟨?_, h2⟩
  rw [h1]; unfold RH.FoldOrbits.spinAxis; norm_num

/-- The flip `r ↦ 2M − r` at rung 3 on the shell radii `1, √2, √3, 2`: the first shell goes to the inner horizon `½`,
the fourth to `−½` (the inner horizon again, through the centre), the order-4 shell stays on the near side and the
order-6 shell passes through the centre. -/
theorem rung3_flip :
    2 * (3 / 4 : ℝ) - 1 = 1 / 2 ∧ 2 * (3 / 4 : ℝ) - 2 = -(1 / 2) ∧
    0 < 2 * (3 / 4 : ℝ) - Real.sqrt 2 ∧ 2 * (3 / 4 : ℝ) - Real.sqrt 3 < 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p2 := Real.sqrt_nonneg 2
  have p3 := Real.sqrt_nonneg 3
  refine ⟨by norm_num, by norm_num, by nlinarith, by nlinarith⟩

/-- The flipped radii of the order-4 and order-6 shells at rung 3 are not mirror images: their sum is negative. -/
theorem rung3_flip_not_cancel : (2 * (3 / 4 : ℝ) - Real.sqrt 2) + (2 * (3 / 4 : ℝ) - Real.sqrt 3) < 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p2 := Real.sqrt_nonneg 2
  have p3 := Real.sqrt_nonneg 3
  have a2 : (1.41 : ℝ) < Real.sqrt 2 := by nlinarith
  have a3 : (1.73 : ℝ) < Real.sqrt 3 := by nlinarith
  linarith

/-- Half way through the flip every radius is at `M`, whatever it was. -/
theorem half_flip (M r : ℝ) : (1 - 1 / 2 : ℝ) * r + 1 / 2 * (2 * M - r) = M := by ring

/-! ## The curve `r = M` at the half flip, in the two Hecke numbers of the level `p = D − 1` -/

/-- With `M = (p + 1)/4` (the photon value over 4) and `a = 2√p/4` (the edge value over 4): the equatorial half-axis
squared of the curve `r = M` is `(p² + 6p + 1)/16`, and taking the focal term `4p/16` from it leaves the polar
half-axis squared `((p + 1)/4)²`. -/
theorem midpoint_axes (p : ℝ) (hp : 0 ≤ p) :
    ((p + 1) / 4) ^ 2 + (2 * Real.sqrt p / 4) ^ 2 = (p ^ 2 + 6 * p + 1) / 16 ∧
      (p ^ 2 + 6 * p + 1) / 16 - 4 * p / 16 = ((p + 1) / 4) ^ 2 := by
  have h : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  constructor
  · have : (2 * Real.sqrt p / 4) ^ 2 = 4 * p / 16 := by rw [div_pow, mul_pow, h]; ring
    rw [this]; ring
  · ring

/-- Four times `(M/a)²` is `(p + 1)²/p`, the photon's value on the ladder's scale. -/
theorem ratio_is_photon_s (p : ℝ) (hp : 0 < p) :
    4 * (((p + 1) / 4) / (2 * Real.sqrt p / 4)) ^ 2 = (p + 1) ^ 2 / p := by
  have h : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [show ((p + 1) / 4) / (2 * Real.sqrt p / 4) = (p + 1) / (2 * Real.sqrt p) by field_simp]
  rw [div_pow, mul_pow, h]; field_simp; ring

/-- The two half-axes of the curve `r = M` are equal only at `p = 0`: it is a circle on no rung with `D > 1`. -/
theorem circle_iff (p : ℝ) (hp : 0 ≤ p) :
    ((p + 1) / 4) ^ 2 + (2 * Real.sqrt p / 4) ^ 2 = ((p + 1) / 4) ^ 2 ↔ p = 0 := by
  have h : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have e : (2 * Real.sqrt p / 4) ^ 2 = p / 4 := by rw [div_pow, mul_pow, h]; ring
  rw [e]; constructor
  · intro H; linarith
  · intro H; rw [H]; ring

/-- The axis ratio squared of the curve `r = M` is `1 + 4p/(p + 1)²`: above 1 and at most 2. -/
theorem ratio_le_two (p : ℝ) (hp : 0 < p) :
    1 < 1 + 4 * p / (p + 1) ^ 2 ∧ 1 + 4 * p / (p + 1) ^ 2 ≤ 2 := by
  have hpos : 0 < (p + 1) ^ 2 := by positivity
  refine ⟨by have : 0 < 4 * p / (p + 1) ^ 2 := by positivity
             linarith, ?_⟩
  have : 4 * p / (p + 1) ^ 2 ≤ 1 := by
    rw [div_le_one hpos]; nlinarith [sq_nonneg (p - 1)]
  linarith

/-! ## The forms `x² + t·xy + y²` on the horizons and on the roots of a Hecke factor -/

/-- On a pair with sum `2M` and product `a²` the form `x² + t·xy + y²` is `4M² + (t − 2)a²`. -/
theorem form_family (x y M a t : ℝ) (hs : x + y = 2 * M) (hp : x * y = a ^ 2) :
    x ^ 2 + t * (x * y) + y ^ 2 = 4 * M ^ 2 + (t - 2) * a ^ 2 := by
  have h : x ^ 2 + t * (x * y) + y ^ 2 = (x + y) ^ 2 + (t - 2) * (x * y) := by ring
  rw [h, hs, hp]; ring

/-- On the two horizons the square lattice's form is `4M² − 2a²` and the hexagonal lattice's form is `4M² − a²`: one
spin squared apart. Both are unchanged by the flip, which exchanges the horizons. -/
theorem horizon_forms {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) :
    rp M a ^ 2 + rm M a ^ 2 = 4 * M ^ 2 - 2 * a ^ 2 ∧
      rp M a ^ 2 + rp M a * rm M a + rm M a ^ 2 = 4 * M ^ 2 - a ^ 2 := by
  have hs : rp M a + rm M a = 2 * M := rp_add_rm
  have hp : rp M a * rm M a = a ^ 2 := rp_mul_rm h ha
  have f := form_family (rp M a) (rm M a) M a
  exact ⟨by have := f 0 hs hp; linarith, by have := f 1 hs hp; linarith⟩

/-- On the two roots of a Hecke factor (`α + β = λ`, `αβ = p`) the square form is `λ² − 2p`, the trace of winding two,
and the hexagonal form is `λ² − p`, the value at `p²`. -/
theorem hecke_forms (α β lam p : ℂ) (hs : α + β = lam) (hp : α * β = p) :
    α ^ 2 + β ^ 2 = lam ^ 2 - 2 * p ∧ α ^ 2 + α * β + β ^ 2 = lam ^ 2 - p := by
  subst hs hp; constructor <;> ring

/-- The equators of the two ergosurfaces in the plane `(√(r² + a²) sin θ, r cos θ)`, squared and times 16, the flip
`u` of the way, for `M = (p + 1)/4` and `a² = p/4`: the outer is at `r = 2M(1 − u)`, the inner at `r = 2Mu`. -/
theorem equators (p u : ℝ) :
    16 * ((2 * ((p + 1) / 4) * (1 - u)) ^ 2 + p / 4) = 4 * (1 - u) ^ 2 * (p + 1) ^ 2 + 4 * p ∧
    16 * ((2 * ((p + 1) / 4) * u) ^ 2 + p / 4) = 4 * u ^ 2 * (p + 1) ^ 2 + 4 * p := by
  constructor <;> ring

/-- The middle coefficient of the outer equator is `8(1 − u)² + 4`: it takes every value from 4 to 12 as the flip
runs, so the values 4, 6, 12 at `u = 1, ½, 0` are not shell counts. -/
theorem middle_coeff (p u : ℝ) :
    4 * (1 - u) ^ 2 * (p + 1) ^ 2 + 4 * p = 4 * (1 - u) ^ 2 * p ^ 2 + (8 * (1 - u) ^ 2 + 4) * p + 4 * (1 - u) ^ 2 := by
  ring

end RH.ShellLadder
