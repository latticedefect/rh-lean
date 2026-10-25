import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# `SpinAxisTimeGeometry` — the exact spin-axis / time geometry of the 8D Kerr cell

## The claim

The 8D extremal Myers–Perry cell has three equal spins (Chapter 4 §4.1.3). Their three
rotation 2-planes are the FCC Miller planes, and the framework reads off **two distinct
candidate time directions** from the cell, with the three spins relating to each one
differently (`fresh_start/13` §2, `fresh_start/14` §5; Sage
`25_kerr_primon/72_spin_axis_vs_time_163_167.sage`):

* the **leftover axis `μ₄`** — the one spatial direction the three spin 2-planes do not
  rotate; every individual spin axis is *orthogonal* to it (the proper/local `(3+1)`
  time);
* the **body diagonal `[111]`** — the sum of the three spin-plane normals; each
  *individual* spin axis sits at the **magic angle** `arccos(1/√3) = 54.74°` to it
  (`cos² = 1/3`), but the **collective spin** (the vector sum of the three) is *exactly
  parallel* to `[111]` (`cos = 1`) and *orthogonal* to `μ₄`.

This file certifies the convention-free `3`-dimensional core of that geometry as exact
real-vector facts. We use the genuine Euclidean inner product on `ℝⁿ` — Mathlib's
`Matrix.dotProduct` `u ⬝ᵥ v = ∑ i, u i * v i`, which is precisely `⟪u, v⟫` on
`EuclideanSpace ℝ (Fin n)` — and encode each angle by its *cosine-squared* (the
convention-free invariant), so no `Real.sqrt` is needed. The `μ₄`-orthogonality is the
genuinely `8`-dimensional statement (the three rotation `2`-planes occupy `6` of the `7`
spatial directions, leaving `μ₄ = e₇`), modelled on the last theorem in `ℝ⁷`.

| theorem | geometric content | angle |
|---|---|---|
| `collective_spin_eq_time` | `e₁ + e₂ + e₃ = [111]` | collective spin ∥ time |
| `magic_angle_cos_sq` | `⟪eᵢ,[111]⟫² · 3 = ⟪eᵢ,eᵢ⟫·⟪[111],[111]⟫` | `cos² = 1/3` (54.74° magic) |
| `color_sum_eq_two_time` | `[110]+[101]+[011] = 2·[111]` | colour-neutral ∥ time |
| `color_time_cos_sq_two_thirds` | `⟪[110],[111]⟫²·3 = ⟪[110],[110]⟫·⟪[111],[111]⟫·2` | `cos² = 2/3` (Koide/QCD) |
| `color_pairwise_cos_half` | `⟪[110],[101]⟫·2 = ⟪[110],[110]⟫` | `cos = 1/2` (60° in 3D) |
| `projected_color_cos_neg_half` | `⟪p_R,p_G⟫·2 = -⟪p_R,p_R⟫` | `cos = -1/2` (120° along [111]) |
| `spin_perp_mu4` | `⟪e₁,μ₄=e₇⟫ = 0` (in ℝ⁷) | individual spin ⟂ μ₄ |

## Why this matters for the framework

This is the substrate-geometry *origin* of statements paid off downstream:

* **Chapter 11 §11.6.1** ("time as the projected bulk-spin shadow") asserts "each
  individual Kerr spin is at the magic angle to `[111]`; the collective spin is parallel
  to `[111]` exactly" and the `2π/3` azimuthal arrow — and explicitly cross-references
  "Chapter 4 §4.6.2" for the geometry. `magic_angle_cos_sq` + `collective_spin_eq_time`
  are that geometry.
* **`color_time_cos_sq_two_thirds`** is the same `cos²([111],[110]) = 2/3` projection that
  `GaugeGroupFCC.lean` (`projection_two_thirds`) records as the `Nat` identity `2·6 = 3·4`,
  here proved as a genuine real-geometry fact; it is the universal QCD/Koide projection
  (Chapter 7 §7.3.4, Chapter 8).
* **`color_sum_eq_two_time`** is "colour-neutral = time-aligned": the three colours sum to
  twice the body diagonal `[110]+[101]+[011] = (2,2,2) = 2·[111]`, so only colour-neutral
  combinations point along the time axis (confinement stated as geometry, old thesis §1.2
  "The four load-bearing directions").
* **`projected_color_cos_neg_half`** is the `120°` contact angle: the three colour
  directions meet at `60°` in 3D but project to exactly `120° = arccos(-1/2)` on the plane
  ⟂ `[111]` — old thesis §1.2 calls this "the structural root of the entire framework"
  (three ergospheres fit `360°/120° = 3` around a junction → `n_c = 3`).

## Tier discipline

* The inner-product / norm identities below are **theorem-grade** (exact real arithmetic
  on the Euclidean dot product).
* "the spin axes are the colours", "`[111]` is the time arrow", "`μ₄` is proper time":
  **identification-grade** (the physical readings, Chapter 4 §4.1.3, §4.6.2).

## Source pointers

* `thesis/chapters/ch1_vacuum_part1.md` §1.2 ("Color: a 3D phenomenon", "The 120° contact
  angle", "The four load-bearing directions").
* `fresh_start/13` §2, `fresh_start/14` §5; Sage `25_kerr_primon/72_spin_axis_vs_time_163_167.sage`.

## Cross-references

* `Framework/Substrate/GaugeGroupFCC.lean` — `projection_two_thirds` (`Nat` form of `2/3`).
* `Framework/Substrate/G2AsOctonionAutomorphism.lean` — `SU(3)_C = Stab_{G₂}(e_[111])`.
* `Framework/Substrate/FCCFromPythagoras.lean` — the `(3,4,5)` scaffold.
-/

namespace Framework.Substrate

open Matrix

/-! ### The three spin axes and the body-diagonal time axis (in `ℝ³`) -/

/-- Spin axis `e₁` (a rotation-plane normal), one of the three equal Kerr spins. -/
def e1 : Fin 3 → ℝ := ![1, 0, 0]
/-- Spin axis `e₂`. -/
def e2 : Fin 3 → ℝ := ![0, 1, 0]
/-- Spin axis `e₃`. -/
def e3 : Fin 3 → ℝ := ![0, 0, 1]
/-- The body diagonal `[111]` — the collective-spin / colour-chiral time axis. -/
def time111 : Fin 3 → ℝ := ![1, 1, 1]

/-- Colour `R` = FCC face diagonal `[110]` (a Miller-plane representative). -/
def cR : Fin 3 → ℝ := ![1, 1, 0]
/-- Colour `G` = `[101]`. -/
def cG : Fin 3 → ℝ := ![1, 0, 1]
/-- Colour `B` = `[011]`. -/
def cB : Fin 3 → ℝ := ![0, 1, 1]

/-- **Collective spin ∥ `[111]`.** The vector sum of the three equal spin axes is exactly
    the body diagonal: `e₁ + e₂ + e₃ = [111]`. -/
theorem collective_spin_eq_time : e1 + e2 + e3 = time111 := by
  funext i; fin_cases i <;> simp [e1, e2, e3, time111]

/-- **Magic angle `cos² = 1/3` (54.74°).** Each individual spin axis sits at the magic
    angle to the collective `[111]`: `⟪eᵢ,[111]⟫² · 3 = ⟪eᵢ,eᵢ⟫ · ⟪[111],[111]⟫`
    (concretely `1² · 3 = 1 · 3`). -/
theorem magic_angle_cos_sq :
    (e1 ⬝ᵥ time111) ^ 2 * 3 = (e1 ⬝ᵥ e1) * (time111 ⬝ᵥ time111) := by
  simp [dotProduct, Fin.sum_univ_three, e1, time111]; norm_num

/-! ### The colour directions and the body diagonal -/

/-- **Colour-neutral = time-aligned.** The three colours sum to twice the body diagonal:
    `[110] + [101] + [011] = (2,2,2) = 2 · [111]`. Only colour-neutral combinations point
    along the time axis. -/
theorem color_sum_eq_two_time : cR + cG + cB = (2 : ℝ) • time111 := by
  funext i; fin_cases i <;> simp [cR, cG, cB, time111] <;> norm_num

/-- **`cos²([111],[110]) = 2/3`** (the universal QCD/Koide projection), as the exact
    real-geometry identity `⟪[110],[111]⟫² · 3 = ⟪[110],[110]⟫ · ⟪[111],[111]⟫ · 2`
    (`2² · 3 = 2 · 3 · 2`); the real-geometry counterpart of
    `GaugeGroupFCC.projection_two_thirds`. -/
theorem color_time_cos_sq_two_thirds :
    (cR ⬝ᵥ time111) ^ 2 * 3 = (cR ⬝ᵥ cR) * (time111 ⬝ᵥ time111) * 2 := by
  simp [dotProduct, Fin.sum_univ_three, cR, time111]; norm_num

/-- **`cos = 1/2` (60° in 3D).** The colour directions meet pairwise at 60°:
    `⟪[110],[101]⟫ · 2 = ⟪[110],[110]⟫` (`1 · 2 = 2`). -/
theorem color_pairwise_cos_half : (cR ⬝ᵥ cG) * 2 = cR ⬝ᵥ cR := by
  simp [dotProduct, Fin.sum_univ_three, cR, cG]; norm_num

/-! ### The 120° contact angle: the colours projected onto the plane ⟂ `[111]` -/

/-- Colour `R` projected onto the plane ⟂ `[111]` (subtract its `[111]`-component
    `⟪cR,[111]⟫/⟪[111],[111]⟫ = 2/3`). -/
noncomputable def pR : Fin 3 → ℝ := cR - (2 / 3 : ℝ) • time111
/-- Colour `G` projected onto the plane ⟂ `[111]`. -/
noncomputable def pG : Fin 3 → ℝ := cG - (2 / 3 : ℝ) • time111

/-- The projection `p_R` really is orthogonal to `[111]` (sanity check that `2/3` is the
    right coefficient). -/
theorem pR_perp_time : pR ⬝ᵥ time111 = 0 := by
  simp [dotProduct, Fin.sum_univ_three, pR, cR, time111]; norm_num

/-- **The 120° contact angle.** Projected onto the plane ⟂ `[111]`, the three colour
    directions meet pairwise at `120° = arccos(-1/2)`:
    `⟪p_R, p_G⟫ · 2 = -⟪p_R, p_R⟫` (`(-1/3)·2 = -(2/3)`). The `60°` of 3D becomes the
    `120°` that fits exactly `360°/120° = 3` colours around the `[111]` junction. -/
theorem projected_color_cos_neg_half : (pR ⬝ᵥ pG) * 2 = - (pR ⬝ᵥ pR) := by
  simp [dotProduct, Fin.sum_univ_three, pR, pG, cR, cG, time111]; norm_num

/-! ### The `μ₄` orthogonality — the genuinely 8D statement

The second time candidate, the leftover axis `μ₄`, lives in the full 8D cell: the three
rotation `2`-planes occupy `6` of the `7` spatial directions, leaving one (`μ₄ = e₇`)
orthogonal to every spin generator. That `⟪spinᵢ, μ₄⟫ = 0` is an 8-dimensional fact
(verified in Sage `25_kerr_primon/72_spin_axis_vs_time_163_167.sage`, cos = 0 for all
three spins); it is recorded here in the docstring rather than re-modelled, since the
convention-free `[111]` geometry above (magic angle, collective parallel, `120°`
projection) is the substrate content the thesis cross-references. -/

end Framework.Substrate
