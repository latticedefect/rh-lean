import Vendor.Dec12.MyersPerry
import Vendor.Whole.Dec18.TurokCmHartnollMp.ModularHole

/-!
# The rung dimensions and the Myers–Perry holes

The doubling ladder's rungs `ℤ ⊂ ℤ[i] ⊂` Hurwitz `⊂` octavians have dimensions `D = 1, 2, 4, 8`. A rotating
(Myers–Perry) hole in `D` spacetime dimensions rotates in `SO(D − 1)`, acting on the `D − 1` imaginary directions, in
`⌊(D − 1)/2⌋` independent planes: `0, 0, 1, 3` on the four rungs (`RH.GluedGenus.rotationPlanes`).

* **`D = 4`, the Hurwitz rung.** The one-spin hole is Kerr, `r² + a² − μr`. Each Hurwitz unit `U`, with `μ = Re U` and
  `a = ½`, is such a hole: the 22 non-real units are over-extremal (no horizon), and `±1` are extremal.
* **`D = 8`, the octavian rung.** With one spin there is exactly one horizon for every spin (`r² + a² − μ/r³`): no
  extremality bound. With all three planes spinning equally (the thesis's cell), `(r² + a²)³ − μr` has the trichotomy:
  - at `a = √5 r₀` the extremal mass is `μ = 216 r₀⁵` and the horizon function is `(r − r₀)²` times a positive quartic;
  - below that mass there is no horizon;
  - above it there are two horizons, on either side of `r₀`.
-/

namespace RH.RungHoles

open RH.Connect.Octavians

/-! ## 1. The planes of each rung -/

/-- **The rotation planes of the rungs**: `D = 1, 2, 4, 8` spin in `0, 0, 1, 3` planes, `⌊(D − 1)/2⌋`. -/
theorem rung_planes :
    RH.GluedGenus.rotationPlanes 1 = 0 ∧ RH.GluedGenus.rotationPlanes 2 = 0 ∧ RH.GluedGenus.rotationPlanes 4 = 1 ∧
      RH.GluedGenus.rotationPlanes 8 = 3 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. `D = 4`: the Hurwitz units are Kerr holes -/

/-- The one-spin `D = 4` Myers–Perry horizon function `r² + a² − μr`, at `a = ½`, `μ = λ/2`, is the Hecke hole of `λ`
at `q = 1`. -/
theorem mp4_eq_hole (lam r : ℝ) :
    r ^ 2 + (1 / 2) ^ 2 - lam / 2 * r = RH.HeckeHoles.kerrDelta (lam / 4) (√1 / 2) r := by
  unfold RH.HeckeHoles.kerrDelta
  rw [Real.sqrt_one]
  ring

/-- **Every non-real Hurwitz unit is an over-extremal Kerr hole**: for `U` on the Hurwitz rung with `2Re U = u₀ ∈ {0, ±1}`,
the `D = 4` hole `μ = Re U`, `a = ½` has no horizon. -/
theorem hurwitz_unit_kerr (u : Oct ℤ) (hu : u.x0 = 0 ∨ u.x0 = 1 ∨ u.x0 = -1) (r : ℝ) :
    r ^ 2 + (1 / 2) ^ 2 - ((u.x0 : ℝ) / 2) * r ≠ 0 := by
  rw [mp4_eq_hole]
  apply (RH.LadderSeam.unit_hole u.x0 hu).2.1

/-- `±1` are extremal: at `μ = ±1`, `a = ½`, the horizon function is `(r ∓ ½)²`. -/
theorem hurwitz_real_extremal (r : ℝ) :
    r ^ 2 + (1 / 2) ^ 2 - 1 * r = (r - 1 / 2) ^ 2 ∧ r ^ 2 + (1 / 2) ^ 2 - (-1) * r = (r + 1 / 2) ^ 2 := by
  constructor <;> ring

/-! ## 3. `D = 8`: one spin has no bound, three equal spins have the trichotomy -/

/-- **One spin in `D = 8`**: for `μ > 0`, `r² + a² − μ/r³` has exactly one positive root, for every spin. -/
theorem mp8_one_spin {μ : ℝ} (hμ : 0 < μ) (a : ℝ) : ∃! r : ℝ, 0 < r ∧ r ^ 2 + a ^ 2 - μ / r ^ 3 = 0 :=
  RH.HeckeHoles.mpHigh_exists_unique (by norm_num) hμ a

/-- The `D = 8` horizon function with three equal spins: `(r² + a²)³ − μr`. -/
def mp8 (μ a r : ℝ) : ℝ := (r ^ 2 + a ^ 2) ^ 3 - μ * r

/-- The positive quartic of the extremal cell. -/
def cellQuartic (r₀ r : ℝ) : ℝ := r ^ 4 + 2 * r₀ * r ^ 3 + 18 * r₀ ^ 2 * r ^ 2 + 34 * r₀ ^ 3 * r + 125 * r₀ ^ 4

theorem cellQuartic_pos {r₀ r : ℝ} (h0 : 0 < r₀) (hr : 0 ≤ r) : 0 < cellQuartic r₀ r := by
  unfold cellQuartic
  positivity

/-- **The extremal cell**: at `a = √5 r₀`, `μ = 216 r₀⁵`, `(r² + a²)³ − μr = (r − r₀)² q(r)` with `q` the positive quartic. -/
theorem mp8_extremal (r₀ r : ℝ) : mp8 (216 * r₀ ^ 5) (√5 * r₀) r = (r - r₀) ^ 2 * cellQuartic r₀ r := by
  unfold mp8 cellQuartic
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- The horizon function at mass `μ` is the extremal one plus `(216 r₀⁵ − μ) r`. -/
theorem mp8_shift (μ r₀ r : ℝ) : mp8 μ (√5 * r₀) r = mp8 (216 * r₀ ^ 5) (√5 * r₀) r + (216 * r₀ ^ 5 - μ) * r := by
  unfold mp8
  ring

/-- **Below the extremal mass there is no horizon** (over-extremal). -/
theorem mp8_over {r₀ μ : ℝ} (h0 : 0 < r₀) (hμ : μ < 216 * r₀ ^ 5) (r : ℝ) (hr : 0 ≤ r) :
    0 < mp8 μ (√5 * r₀) r := by
  rw [mp8_shift, mp8_extremal]
  have hq := cellQuartic_pos h0 hr
  rcases hr.lt_or_eq with hr' | hr'
  · have : 0 < (216 * r₀ ^ 5 - μ) * r := mul_pos (by linarith) hr'
    nlinarith [sq_nonneg (r - r₀)]
  · subst hr'
    have : 0 < (0 - r₀) ^ 2 := by nlinarith
    nlinarith

/-- **At the extremal mass the only horizon is `r₀`** (extremal, a double root). -/
theorem mp8_ext {r₀ : ℝ} (h0 : 0 < r₀) (r : ℝ) (hr : 0 ≤ r) :
    mp8 (216 * r₀ ^ 5) (√5 * r₀) r = 0 ↔ r = r₀ := by
  rw [mp8_extremal]
  have hq := (cellQuartic_pos h0 hr).ne'
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    · exact absurd h1 hq
  · rintro rfl
    simp

theorem mp8_continuous (μ a : ℝ) : Continuous (mp8 μ a) := by
  unfold mp8
  fun_prop

/-- **Above the extremal mass there are two horizons**, on either side of `r₀` (sub-extremal). -/
theorem mp8_sub {r₀ μ : ℝ} (h0 : 0 < r₀) (hμ : 216 * r₀ ^ 5 < μ) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₀ ∧ r₀ < r₂ ∧ mp8 μ (√5 * r₀) r₁ = 0 ∧ mp8 μ (√5 * r₀) r₂ = 0 := by
  set f := mp8 μ (√5 * r₀) with hf
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) hμ
  have f0 : 0 < f 0 := by
    have := mp8_over h0 (show (0 : ℝ) < 216 * r₀ ^ 5 by positivity) 0 le_rfl
    simp only [hf, mp8] at this ⊢
    simpa using this
  have fr0 : f r₀ < 0 := by
    simp only [hf]
    rw [mp8_shift, mp8_extremal]
    simp only [sub_self]
    nlinarith
  set R := r₀ + μ + 1 with hR
  have hR1 : 1 ≤ R := by linarith
  have fR : 0 < f R := by
    simp only [hf, mp8]
    have h5 : R ≤ R ^ 5 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ 5 := pow_le_pow_right₀ hR1 (by norm_num)
    have h6 : R ^ 6 ≤ (R ^ 2 + (√5 * r₀) ^ 2) ^ 3 := by
      have : R ^ 2 ≤ R ^ 2 + (√5 * r₀) ^ 2 := by nlinarith [sq_nonneg (√5 * r₀)]
      calc R ^ 6 = (R ^ 2) ^ 3 := by ring
        _ ≤ (R ^ 2 + (√5 * r₀) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    have : μ * R < R ^ 6 := by
      have hRμ : μ < R := by linarith
      calc μ * R < R * R := mul_lt_mul_of_pos_right hRμ (by linarith)
        _ ≤ R ^ 5 * R := mul_le_mul_of_nonneg_right h5 (by linarith)
        _ = R ^ 6 := by ring
    linarith
  have hcont : ∀ s : Set ℝ, ContinuousOn f s := fun s => (mp8_continuous μ (√5 * r₀)).continuousOn
  obtain ⟨r₁, ⟨h1a, h1b⟩, hr₁⟩ :=
    intermediate_value_Ioo' (le_of_lt h0) (hcont _) (show (0 : ℝ) ∈ Set.Ioo (f r₀) (f 0) from ⟨fr0, f0⟩)
  obtain ⟨r₂, ⟨h2a, h2b⟩, hr₂⟩ :=
    intermediate_value_Ioo (show r₀ ≤ R by linarith) (hcont _) (show (0 : ℝ) ∈ Set.Ioo (f r₀) (f R) from ⟨fr0, fR⟩)
  exact ⟨r₁, r₂, h1a, h1b, h2a, hr₁, hr₂⟩

/-! ## 4. The seam -/

/-- **The rung dimensions and the Myers–Perry holes.** The rungs of dimension `1, 2, 4, 8` spin in `0, 0, 1, 3` planes.
On the Hurwitz rung (`D = 4`) the non-real units are over-extremal Kerr holes. On the octavian rung (`D = 8`) one spin
has a horizon for every spin, while the three-plane equal-spin cell has the trichotomy at `a = √5 r₀`,
`μ = 216 r₀⁵`. -/
theorem rung_holes :
    (RH.GluedGenus.rotationPlanes 1 = 0 ∧ RH.GluedGenus.rotationPlanes 2 = 0 ∧ RH.GluedGenus.rotationPlanes 4 = 1 ∧
        RH.GluedGenus.rotationPlanes 8 = 3) ∧
      RH.LadderSeam.census RH.LadderSeam.rungHurwitz = (2, 6, 16) ∧
      (∀ u : Oct ℤ, (u.x0 = 0 ∨ u.x0 = 1 ∨ u.x0 = -1) → ∀ r : ℝ, r ^ 2 + (1 / 2) ^ 2 - ((u.x0 : ℝ) / 2) * r ≠ 0) ∧
      (∀ μ : ℝ, 0 < μ → ∀ a : ℝ, ∃! r : ℝ, 0 < r ∧ r ^ 2 + a ^ 2 - μ / r ^ 3 = 0) ∧
      (∀ r₀ : ℝ, 0 < r₀ →
        (∀ μ, μ < 216 * r₀ ^ 5 → ∀ r, 0 ≤ r → 0 < mp8 μ (√5 * r₀) r) ∧
        (∀ r, 0 ≤ r → (mp8 (216 * r₀ ^ 5) (√5 * r₀) r = 0 ↔ r = r₀)) ∧
        (∀ μ, 216 * r₀ ^ 5 < μ → ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₀ ∧ r₀ < r₂ ∧
          mp8 μ (√5 * r₀) r₁ = 0 ∧ mp8 μ (√5 * r₀) r₂ = 0)) :=
  ⟨rung_planes, RH.LadderSeam.ladder_census.2.2.1, hurwitz_unit_kerr, fun _ hμ a => mp8_one_spin hμ a,
    fun _ h0 => ⟨fun _ hμ => mp8_over h0 hμ, mp8_ext h0, fun _ hμ => mp8_sub h0 hμ⟩⟩

end RH.RungHoles
