import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_CC
import Theorems.Thm_RH_Thesis_CC_hasSum_termK
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open RH.Thesis RH.Thesis.CC Filter Topology

/-!
# ArchEnclosure — a certified function enclosure of the archimedean kernel `k(τ) = Re ψ(¼ + iτ/2) − log π` on `[0, 45]`

Tom: "yes deploy the archkernel enclosure".

Intake file, not built by `lake build`; checked with the lean-lsp tools. No unproved placeholder; every main declaration
depends only on `propext`, `Classical.choice`, `Quot.sound` (`lean_verify`). `decide +kernel` is used once
(`Exact.table_check`), and no compiled-code evaluation.

## Idea

The band base needs a continuous pointwise minorant `ℓ ≤ m − μ` on `(0,45]` (`BandHM.hM_of_minorant`), where
`m − μ = (k(τ) − k(45)) + 2S(1 − cos(τ log 2))`, `S = log 2/√2`. The constants `−γ − log π` cancel in `k(τ) − k(45)`, so
neither `γ` nor `log π` is needed. With `A_n = n + ¼`, `v = (τ/2)²`, `u = (45/2)²` the sealed series
(`RH.Thesis.CC.hasSum_termK`) gives

    k(45) − k(τ) = Σ_{n ≥ 0} e_n,   e_n = A_n/(A_n²+v) − A_n/(A_n²+u)  ≥ 0     (0 ≤ τ ≤ 45).

Split at `N`: a finite head (an explicit rational function of `v`) and a tail `Σ_{n ≥ N} e_n`, enclosed as follows.
* Per term, with `x = v/A²`, `y = u/A²`: the alternating geometric truncations `1 − x + x² − x³ ≤ 1/(1+x) ≤ 1 − x + x² − x³ + x⁴`
  give `M_3(A) − u⁴A⁻⁹ ≤ e ≤ M_3(A) + v⁴A⁻⁹`, `M_3 = (u−v)A⁻³ − (u²−v²)A⁻⁵ + (u³−v³)A⁻⁷` (`eterm_le`, `eterm_ge`).
* The sums `Z_k = Σ_{n ≥ N} A_n^{-k}` are enclosed by the exactly telescoping Gosper family
  `ρ_m(A) = 1/((A−m)⋯(A+m))`, `2m ρ_m(A) = Q_m(A−5) − Q_m(A−4)`, and the rational inequalities
  `ρ₁−ρ₂ ≤ A⁻³ ≤ ρ₁−ρ₂+5ρ₃`, `ρ₂−5ρ₃ ≤ A⁻⁵ ≤ ρ₂`, `ρ₃−14ρ₄ ≤ A⁻⁷ ≤ ρ₃`, `A⁻⁹ ≤ ρ₄` (each a polynomial positivity
  statement in `s = A − 5 ≥ 0`, closed by `field_simp; ring_nf; positivity`; the shifted numerators have non-negative
  coefficients, `rho_poly.py`).
* Result (`tail_enclosure`): `tailLo ≤ Σ_{n ≥ N} e_n ≤ tailHi`, two explicit polynomials in `v` of degree 4 whose coefficients
  are rational numbers (`Q₁..Q₄` at `s₀ = N − 19/4`). Width (`tail_width_le`) `≤ (5Q₃/6)(u+u²) + (14Q₄/8)u³ + (Q₄/4)u⁴`.

## What is proved

* `continuous_archKernel` (copied from `intake/raw/plans_2026-11-01/counting/Counting.lean`).
* `archKernel_enclosure_aux N` (every `N ≥ 5`, `0 ≤ τ ≤ 45`): `head_N + tailLo ≤ k(45) − k(τ) ≤ head_N + tailHi`.
* `archKernel_enclosure` (`N = 1000`): `lowerK τ ≤ k(τ) − k(45) ≤ upperK τ` for every `τ ∈ [0,45]`, **`upperK − lowerK ≤ 2.5·10⁻¹³`**
  (the numerical worst case, at `τ = 0`, is `2.23·10⁻¹³`). `lowerK`, `upperK` are continuous (`continuous_lowerK`, `continuous_upperK`).
* `Band.ell_enclosure`, `Band.hle_band`, `Band.continuous_ell`: with `ℓ = lowerK + 2S(1 − cos(τ log 2))` (definitions copied
  verbatim from `BandHM.lean`): `ℓ ≤ collapsedMultiplier x₀ − farFloor x₀ T₀ ≤ ℓ + 2.5·10⁻¹³` on `[0,45]`. These are the two
  hypotheses `hℓ`, `hle` of `BandHM.hM_of_minorant` (the third, `hk : Continuous archKernel`, is `continuous_archKernel`).
* `archKernel_mono` (`k` increasing on `[0,∞)`), and the same enclosure in exact rational arithmetic (`Exact.lowerQ`,
  `Exact.upperQ`, with `*_cast` lemmas), evaluated by the kernel: `Exact.table_check` checks a 12-decimal table at
  `τ = 0, 1, …, 45` (46 sums of 1000 rational terms each, `decide +kernel`), and `step_enclosure` is the resulting
  unit-mesh step enclosure `loTab i ≤ k(τ) − k(45) ≤ hiTab (i+1)` on `[i, i+1]`.

## Accuracy against the targets of `band_hM`

`sup (m − μ − ℓ) ≤ 2.5·10⁻¹³`, against `5.0·10⁻¹⁰` (with Plancherel) and `3.2·10⁻¹¹` (without): a factor `≥ 128` below the stricter one.

## What this does NOT do (read before using)

`ℓ` is a smooth explicit function, not a piecewise polynomial: it contains a 1000-term sum of Lorentzians
(`headE 1000`), and the pencil entries `(1/π)∫₀^45 ĉ_j ĉ_k ℓ` are not yet computed. The step table is a 1-unit-mesh
step function (width up to `≈ k(i+1) − k(i)`, `≈ 3.3` near `0`), far too coarse for `hM`; it is the evaluation
certificate, not the minorant to use. `hM` itself, the entries, and the `45 × 45` `LDLᵀ` are untouched.
See the final report for the cost estimate of the piecewise-polynomial step.
-/

namespace RH.ArchEnclosure

/-! ## Part 1: the per-term algebra -/

/-- `1/(1+x) ≤ 1 − x + x² − x³ + x⁴` for `x ≥ 0` (since `(1−x+x²−x³+x⁴)(1+x) = 1 + x⁵`). -/
lemma geo_le (x : ℝ) (hx : 0 ≤ x) : 1 / (1 + x) ≤ 1 - x + x ^ 2 - x ^ 3 + x ^ 4 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 5]

/-- `1 − x + x² − x³ ≤ 1/(1+x)` for `x ≥ 0` (since `(1−x+x²−x³)(1+x) = 1 − x⁴`). -/
lemma geo_ge (x : ℝ) (hx : 0 ≤ x) : 1 - x + x ^ 2 - x ^ 3 ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx 4]

lemma lorentz_eq (A c : ℝ) (hA : 0 < A) (hc : 0 ≤ c) :
    A / (A ^ 2 + c) = A⁻¹ * (1 / (1 + c / A ^ 2)) := by
  have : A ≠ 0 := hA.ne'
  field_simp

/-- termwise upper bound for `e = A/(A²+v) - A/(A²+u)`. -/
lemma eterm_le (A u v : ℝ) (hA : 0 < A) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    A / (A ^ 2 + v) - A / (A ^ 2 + u) ≤
      (u - v) * (A ^ 3)⁻¹ - (u ^ 2 - v ^ 2) * (A ^ 5)⁻¹ + (u ^ 3 - v ^ 3) * (A ^ 7)⁻¹
        + v ^ 4 * (A ^ 9)⁻¹ := by
  have hA2 : 0 < A ^ 2 := by positivity
  have hx : 0 ≤ v / A ^ 2 := by positivity
  have hy : 0 ≤ u / A ^ 2 := by positivity
  have h1 : A / (A ^ 2 + v) ≤ A⁻¹ * (1 - (v / A ^ 2) + (v / A ^ 2) ^ 2 - (v / A ^ 2) ^ 3 + (v / A ^ 2) ^ 4) := by
    rw [lorentz_eq A v hA hv]
    exact mul_le_mul_of_nonneg_left (geo_le _ hx) (by positivity)
  have h2 : A⁻¹ * (1 - (u / A ^ 2) + (u / A ^ 2) ^ 2 - (u / A ^ 2) ^ 3) ≤ A / (A ^ 2 + u) := by
    rw [lorentz_eq A u hA hu]
    exact mul_le_mul_of_nonneg_left (geo_ge _ hy) (by positivity)
  have h3 : A⁻¹ * (1 - (v / A ^ 2) + (v / A ^ 2) ^ 2 - (v / A ^ 2) ^ 3 + (v / A ^ 2) ^ 4)
      - A⁻¹ * (1 - (u / A ^ 2) + (u / A ^ 2) ^ 2 - (u / A ^ 2) ^ 3)
      = (u - v) * (A ^ 3)⁻¹ - (u ^ 2 - v ^ 2) * (A ^ 5)⁻¹ + (u ^ 3 - v ^ 3) * (A ^ 7)⁻¹
        + v ^ 4 * (A ^ 9)⁻¹ := by
    have : A ≠ 0 := hA.ne'
    field_simp
    ring
  linarith

/-- termwise lower bound for `e = A/(A²+v) - A/(A²+u)`. -/
lemma eterm_ge (A u v : ℝ) (hA : 0 < A) (hv : 0 ≤ v) (hu : 0 ≤ u) :
    (u - v) * (A ^ 3)⁻¹ - (u ^ 2 - v ^ 2) * (A ^ 5)⁻¹ + (u ^ 3 - v ^ 3) * (A ^ 7)⁻¹
        - u ^ 4 * (A ^ 9)⁻¹ ≤ A / (A ^ 2 + v) - A / (A ^ 2 + u) := by
  have hA2 : 0 < A ^ 2 := by positivity
  have hx : 0 ≤ v / A ^ 2 := by positivity
  have hy : 0 ≤ u / A ^ 2 := by positivity
  have h1 : A⁻¹ * (1 - (v / A ^ 2) + (v / A ^ 2) ^ 2 - (v / A ^ 2) ^ 3) ≤ A / (A ^ 2 + v) := by
    rw [lorentz_eq A v hA hv]
    exact mul_le_mul_of_nonneg_left (geo_ge _ hx) (by positivity)
  have h2 : A / (A ^ 2 + u) ≤ A⁻¹ * (1 - (u / A ^ 2) + (u / A ^ 2) ^ 2 - (u / A ^ 2) ^ 3 + (u / A ^ 2) ^ 4) := by
    rw [lorentz_eq A u hA hu]
    exact mul_le_mul_of_nonneg_left (geo_le _ hy) (by positivity)
  have h3 : A⁻¹ * (1 - (v / A ^ 2) + (v / A ^ 2) ^ 2 - (v / A ^ 2) ^ 3)
      - A⁻¹ * (1 - (u / A ^ 2) + (u / A ^ 2) ^ 2 - (u / A ^ 2) ^ 3 + (u / A ^ 2) ^ 4)
      = (u - v) * (A ^ 3)⁻¹ - (u ^ 2 - v ^ 2) * (A ^ 5)⁻¹ + (u ^ 3 - v ^ 3) * (A ^ 7)⁻¹
        - u ^ 4 * (A ^ 9)⁻¹ := by
    have : A ≠ 0 := hA.ne'
    field_simp
    ring
  linarith


/-! ## Part 2: the Gosper-summable comparison family `ρₘ` and the sums of `A^{-(2m+1)}` -/

/-- `ρ₁(A) = 1/((A-1)A(A+1))`. -/
noncomputable def ρ1 (A : ℝ) : ℝ := 1 / ((A - 1) * A * (A + 1))
noncomputable def ρ2 (A : ℝ) : ℝ := 1 / ((A - 2) * (A - 1) * A * (A + 1) * (A + 2))
noncomputable def ρ3 (A : ℝ) : ℝ := 1 / ((A - 3) * (A - 2) * (A - 1) * A * (A + 1) * (A + 2) * (A + 3))
noncomputable def ρ4 (A : ℝ) : ℝ :=
  1 / ((A - 4) * (A - 3) * (A - 2) * (A - 1) * A * (A + 1) * (A + 2) * (A + 3) * (A + 4))

lemma ρ1_shift (s : ℝ) : ρ1 (5 + s) = 1 / ((4 + s) * (5 + s) * (6 + s)) := by
  unfold ρ1; congr 1; ring

lemma ρ2_shift (s : ℝ) : ρ2 (5 + s) = 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s)) := by
  unfold ρ2; congr 1; ring

lemma ρ3_shift (s : ℝ) :
    ρ3 (5 + s) = 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s)) := by
  unfold ρ3; congr 1; ring

lemma ρ4_shift (s : ℝ) :
    ρ4 (5 + s) = 1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s) * (9 + s)) := by
  unfold ρ4; congr 1; ring

lemma r3b (s : ℝ) (hs : 0 ≤ s) :
    ((5 + s) ^ 3)⁻¹ ≤ ρ1 (5 + s) - ρ2 (5 + s) + 5 * ρ3 (5 + s) := by
  rw [ρ1_shift, ρ2_shift, ρ3_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity


lemma r3a (s : ℝ) (hs : 0 ≤ s) :
    ρ1 (5 + s) - ρ2 (5 + s) ≤ ((5 + s) ^ 3)⁻¹ := by
  rw [ρ1_shift, ρ2_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma r5a (s : ℝ) (hs : 0 ≤ s) :
    ρ2 (5 + s) - 5 * ρ3 (5 + s) ≤ ((5 + s) ^ 5)⁻¹ := by
  rw [ρ2_shift, ρ3_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma r5b (s : ℝ) (hs : 0 ≤ s) :
    ((5 + s) ^ 5)⁻¹ ≤ ρ2 (5 + s) := by
  rw [ρ2_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma r7a (s : ℝ) (hs : 0 ≤ s) :
    ρ3 (5 + s) - 14 * ρ4 (5 + s) ≤ ((5 + s) ^ 7)⁻¹ := by
  rw [ρ3_shift, ρ4_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma r7b (s : ℝ) (hs : 0 ≤ s) :
    ((5 + s) ^ 7)⁻¹ ≤ ρ3 (5 + s) := by
  rw [ρ3_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma r9b (s : ℝ) (hs : 0 ≤ s) :
    ((5 + s) ^ 9)⁻¹ ≤ ρ4 (5 + s) := by
  rw [ρ4_shift, ← sub_nonneg]
  field_simp
  ring_nf
  positivity


/-! ### Telescoping: `2m ρₘ(5+s) = Qₘ(s) - Qₘ(s+1)` -/

noncomputable def Q1 (s : ℝ) : ℝ := 1 / ((4 + s) * (5 + s))
noncomputable def Q2 (s : ℝ) : ℝ := 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))
noncomputable def Q3 (s : ℝ) : ℝ := 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))
noncomputable def Q4 (s : ℝ) : ℝ :=
  1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))

lemma tele1 (s : ℝ) (hs : 0 ≤ s) : 2 * ρ1 (5 + s) = Q1 s - Q1 (s + 1) := by
  rw [ρ1_shift]; unfold Q1; field_simp; ring

lemma tele2 (s : ℝ) (hs : 0 ≤ s) : 4 * ρ2 (5 + s) = Q2 s - Q2 (s + 1) := by
  rw [ρ2_shift]; unfold Q2; field_simp; ring

lemma tele3 (s : ℝ) (hs : 0 ≤ s) : 6 * ρ3 (5 + s) = Q3 s - Q3 (s + 1) := by
  rw [ρ3_shift]; unfold Q3; field_simp; ring

lemma tele4 (s : ℝ) (hs : 0 ≤ s) : 8 * ρ4 (5 + s) = Q4 s - Q4 (s + 1) := by
  rw [ρ4_shift]; unfold Q4; field_simp; ring


lemma tendsto_inv1 (s0 : ℝ) : Tendsto (fun i : ℕ => 1 / (1 + (s0 + (i : ℝ)))) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => 1 + (s0 + (i : ℝ))) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop h

/-- A telescoping series of nonnegative terms sums to its first potential. -/
lemma hasSum_tele (Q g : ℝ → ℝ) (c s0 : ℝ) (hc : 0 < c) (hs0 : 0 ≤ s0)
    (hQ0 : ∀ s, 0 ≤ s → 0 ≤ Q s) (hQle : ∀ s, 0 ≤ s → Q s ≤ 1 / (1 + s))
    (hg0 : ∀ s, 0 ≤ s → 0 ≤ g s) (hg : ∀ s, 0 ≤ s → c * g s = Q s - Q (s + 1)) :
    HasSum (fun i : ℕ => g (s0 + i)) (Q s0 / c) := by
  have hpart : ∀ M : ℕ, ∑ i ∈ Finset.range M, g (s0 + i) = (Q s0 - Q (s0 + M)) / c := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have h := hg (s0 + M) (by positivity)
      have : g (s0 + M) = (Q (s0 + M) - Q (s0 + M + 1)) / c := by
        rw [eq_div_iff hc.ne']; linarith
      rw [this]
      push_cast
      rw [show s0 + ((M : ℝ) + 1) = s0 + M + 1 by ring]
      field_simp
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => hg0 _ (by positivity))]
  simp_rw [hpart]
  have hz : Tendsto (fun M : ℕ => Q (s0 + M)) atTop (𝓝 0) := by
    refine squeeze_zero (fun M => hQ0 _ (by positivity)) (fun M => ?_) (tendsto_inv1 s0)
    exact hQle _ (by positivity)
  have := ((tendsto_const_nhds (x := Q s0)).sub hz).div_const c
  simpa using this

lemma Q1_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Q1 s := by unfold Q1; positivity
lemma Q2_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Q2 s := by unfold Q2; positivity
lemma Q3_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Q3 s := by unfold Q3; positivity
lemma Q4_nn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Q4 s := by unfold Q4; positivity

lemma Q1_le (s : ℝ) (hs : 0 ≤ s) : Q1 s ≤ 1 / (1 + s) := by
  unfold Q1
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

lemma Q2_le (s : ℝ) (hs : 0 ≤ s) : Q2 s ≤ 1 / (1 + s) := by
  unfold Q2
  apply one_div_le_one_div_of_le (by positivity)
  have : 0 ≤ (3 + s) * (4 + s) * (5 + s) * (6 + s) - (1 + s) := by ring_nf; positivity
  linarith

lemma Q3_le (s : ℝ) (hs : 0 ≤ s) : Q3 s ≤ 1 / (1 + s) := by
  unfold Q3
  apply one_div_le_one_div_of_le (by positivity)
  have : 0 ≤ (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) - (1 + s) := by ring_nf; positivity
  linarith

lemma Q4_le (s : ℝ) (hs : 0 ≤ s) : Q4 s ≤ 1 / (1 + s) := by
  unfold Q4
  apply one_div_le_one_div_of_le (by positivity)
  have : 0 ≤ (1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s) - (1 + s) := by
    ring_nf; positivity
  linarith

lemma hasSum_ρ1 (s0 : ℝ) (hs0 : 0 ≤ s0) : HasSum (fun i : ℕ => ρ1 (5 + (s0 + i))) (Q1 s0 / 2) :=
  hasSum_tele Q1 (fun s => ρ1 (5 + s)) 2 s0 (by norm_num) hs0 Q1_nn Q1_le
    (fun s hs => by rw [ρ1_shift]; positivity) tele1

lemma hasSum_ρ2 (s0 : ℝ) (hs0 : 0 ≤ s0) : HasSum (fun i : ℕ => ρ2 (5 + (s0 + i))) (Q2 s0 / 4) :=
  hasSum_tele Q2 (fun s => ρ2 (5 + s)) 4 s0 (by norm_num) hs0 Q2_nn Q2_le
    (fun s hs => by rw [ρ2_shift]; positivity) tele2

lemma hasSum_ρ3 (s0 : ℝ) (hs0 : 0 ≤ s0) : HasSum (fun i : ℕ => ρ3 (5 + (s0 + i))) (Q3 s0 / 6) :=
  hasSum_tele Q3 (fun s => ρ3 (5 + s)) 6 s0 (by norm_num) hs0 Q3_nn Q3_le
    (fun s hs => by rw [ρ3_shift]; positivity) tele3

lemma hasSum_ρ4 (s0 : ℝ) (hs0 : 0 ≤ s0) : HasSum (fun i : ℕ => ρ4 (5 + (s0 + i))) (Q4 s0 / 8) :=
  hasSum_tele Q4 (fun s => ρ4 (5 + s)) 8 s0 (by norm_num) hs0 Q4_nn Q4_le
    (fun s hs => by rw [ρ4_shift]; positivity) tele4


/-! ### Two-sided bounds for the sums `Z_k = Σ_i (5+s₀+i)^{-k}` -/

/-- the sequence `i ↦ (5 + (s₀+i))^{-k}`. -/
noncomputable def aSeq (k : ℕ) (s0 : ℝ) (i : ℕ) : ℝ := ((5 + (s0 + (i : ℝ))) ^ k)⁻¹

lemma aSeq_nn (k : ℕ) (s0 : ℝ) (hs0 : 0 ≤ s0) (i : ℕ) : 0 ≤ aSeq k s0 i := by
  unfold aSeq; positivity

section Z
variable (s0 : ℝ) (hs0 : 0 ≤ s0)
include hs0

lemma hs_nn (i : ℕ) : 0 ≤ s0 + (i : ℝ) := by positivity

lemma hasSum_z3_aux :
    HasSum (fun i : ℕ => ρ1 (5 + (s0 + i)) - ρ2 (5 + (s0 + i)) + 5 * ρ3 (5 + (s0 + i)))
      (Q1 s0 / 2 - Q2 s0 / 4 + 5 * (Q3 s0 / 6)) :=
  ((hasSum_ρ1 s0 hs0).sub (hasSum_ρ2 s0 hs0)).add ((hasSum_ρ3 s0 hs0).mul_left 5)

lemma hasSum_z3_lo :
    HasSum (fun i : ℕ => ρ1 (5 + (s0 + i)) - ρ2 (5 + (s0 + i))) (Q1 s0 / 2 - Q2 s0 / 4) :=
  (hasSum_ρ1 s0 hs0).sub (hasSum_ρ2 s0 hs0)

lemma hasSum_z5_lo :
    HasSum (fun i : ℕ => ρ2 (5 + (s0 + i)) - 5 * ρ3 (5 + (s0 + i))) (Q2 s0 / 4 - 5 * (Q3 s0 / 6)) :=
  (hasSum_ρ2 s0 hs0).sub ((hasSum_ρ3 s0 hs0).mul_left 5)

lemma hasSum_z7_lo :
    HasSum (fun i : ℕ => ρ3 (5 + (s0 + i)) - 14 * ρ4 (5 + (s0 + i))) (Q3 s0 / 6 - 14 * (Q4 s0 / 8)) :=
  (hasSum_ρ3 s0 hs0).sub ((hasSum_ρ4 s0 hs0).mul_left 14)

lemma summable_a3 : Summable (aSeq 3 s0) := by
  refine Summable.of_nonneg_of_le (aSeq_nn 3 s0 hs0) (fun i => ?_) (hasSum_z3_aux s0 hs0).summable
  obtain ⟨t, ht⟩ : ∃ t, t = s0 + (i : ℝ) := ⟨_, rfl⟩
  have := r3b t (by rw [ht]; exact hs_nn s0 hs0 i)
  rw [ht] at this
  exact this

lemma summable_a5 : Summable (aSeq 5 s0) := by
  refine Summable.of_nonneg_of_le (aSeq_nn 5 s0 hs0) (fun i => ?_) (hasSum_ρ2 s0 hs0).summable
  exact r5b _ (hs_nn s0 hs0 i)

lemma summable_a7 : Summable (aSeq 7 s0) := by
  refine Summable.of_nonneg_of_le (aSeq_nn 7 s0 hs0) (fun i => ?_) (hasSum_ρ3 s0 hs0).summable
  exact r7b _ (hs_nn s0 hs0 i)

lemma summable_a9 : Summable (aSeq 9 s0) := by
  refine Summable.of_nonneg_of_le (aSeq_nn 9 s0 hs0) (fun i => ?_) (hasSum_ρ4 s0 hs0).summable
  exact r9b _ (hs_nn s0 hs0 i)

lemma z3_hi : ∑' i, aSeq 3 s0 i ≤ Q1 s0 / 2 - Q2 s0 / 4 + 5 * (Q3 s0 / 6) :=
  hasSum_le (fun i => r3b _ (hs_nn s0 hs0 i)) (summable_a3 s0 hs0).hasSum (hasSum_z3_aux s0 hs0)

lemma z3_lo : Q1 s0 / 2 - Q2 s0 / 4 ≤ ∑' i, aSeq 3 s0 i :=
  hasSum_le (fun i => r3a _ (hs_nn s0 hs0 i)) (hasSum_z3_lo s0 hs0) (summable_a3 s0 hs0).hasSum

lemma z5_hi : ∑' i, aSeq 5 s0 i ≤ Q2 s0 / 4 :=
  hasSum_le (fun i => r5b _ (hs_nn s0 hs0 i)) (summable_a5 s0 hs0).hasSum (hasSum_ρ2 s0 hs0)

lemma z5_lo : Q2 s0 / 4 - 5 * (Q3 s0 / 6) ≤ ∑' i, aSeq 5 s0 i :=
  hasSum_le (fun i => r5a _ (hs_nn s0 hs0 i)) (hasSum_z5_lo s0 hs0) (summable_a5 s0 hs0).hasSum

lemma z7_hi : ∑' i, aSeq 7 s0 i ≤ Q3 s0 / 6 :=
  hasSum_le (fun i => r7b _ (hs_nn s0 hs0 i)) (summable_a7 s0 hs0).hasSum (hasSum_ρ3 s0 hs0)

lemma z7_lo : Q3 s0 / 6 - 14 * (Q4 s0 / 8) ≤ ∑' i, aSeq 7 s0 i :=
  hasSum_le (fun i => r7a _ (hs_nn s0 hs0 i)) (hasSum_z7_lo s0 hs0) (summable_a7 s0 hs0).hasSum

lemma z9_hi : ∑' i, aSeq 9 s0 i ≤ Q4 s0 / 8 :=
  hasSum_le (fun i => r9b _ (hs_nn s0 hs0 i)) (summable_a9 s0 hs0).hasSum (hasSum_ρ4 s0 hs0)

lemma z9_lo : 0 ≤ ∑' i, aSeq 9 s0 i := tsum_nonneg (aSeq_nn 9 s0 hs0)

end Z


/-! ## Part 3: the tail `Σ_{n ≥ N} e_n` of the archimedean series -/

/-- `e_n(u,v) = A/(A²+v) - A/(A²+u)`, `A = n + 1/4` (`= termK n 45 - termK n τ` for `u = (45/2)²`, `v = (τ/2)²`). -/
noncomputable def eTerm (u v : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + v) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + u)

lemma eTerm_nn (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) (n : ℕ) : 0 ≤ eTerm u v n := by
  unfold eTerm
  have hA : 0 < (n : ℝ) + 1 / 4 := by positivity
  have : ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + u) ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + v) :=
    div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
  linarith

/-- the shifted index: `(i + N) + 1/4 = 5 + (s₀ + i)` with `s₀ = N - 19/4`. -/
lemma shift_cast (N i : ℕ) : (((i + N : ℕ) : ℝ) + 1 / 4) = 5 + (((N : ℝ) - 19 / 4) + (i : ℝ)) := by
  push_cast; ring

/-- lower/upper tail polynomials (in `v`, with `u` the top value). -/
noncomputable def tailLo (s0 u v : ℝ) : ℝ :=
  (u - v) * (Q1 s0 / 2 - Q2 s0 / 4) - (u ^ 2 - v ^ 2) * (Q2 s0 / 4)
    + (u ^ 3 - v ^ 3) * (Q3 s0 / 6 - 14 * (Q4 s0 / 8)) - u ^ 4 * (Q4 s0 / 8)

noncomputable def tailHi (s0 u v : ℝ) : ℝ :=
  (u - v) * (Q1 s0 / 2 - Q2 s0 / 4 + 5 * (Q3 s0 / 6)) - (u ^ 2 - v ^ 2) * (Q2 s0 / 4 - 5 * (Q3 s0 / 6))
    + (u ^ 3 - v ^ 3) * (Q3 s0 / 6) + v ^ 4 * (Q4 s0 / 8)

/-- **Tail enclosure.** For `N ≥ 5` and `0 ≤ v ≤ u`: `Σ_{i} e_{i+N}` is summable and lies in `[tailLo, tailHi]` (polynomials in `v`
of degree 4, rational coefficients from `Q₁..Q₄` at `s₀ = N − 19/4`). -/
theorem tail_enclosure (N : ℕ) (hN : 5 ≤ N) (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    Summable (fun i : ℕ => eTerm u v (i + N)) ∧
    tailLo ((N : ℝ) - 19 / 4) u v ≤ ∑' i : ℕ, eTerm u v (i + N) ∧
    ∑' i : ℕ, eTerm u v (i + N) ≤ tailHi ((N : ℝ) - 19 / 4) u v := by
  set s0 : ℝ := (N : ℝ) - 19 / 4 with hs0def
  have hs0 : 0 ≤ s0 := by
    have : (5 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hs0def]; linarith
  have hu : 0 ≤ u := le_trans hv hvu
  -- termwise bounds
  have hup : ∀ i : ℕ, eTerm u v (i + N) ≤
      (u - v) * aSeq 3 s0 i - (u ^ 2 - v ^ 2) * aSeq 5 s0 i + (u ^ 3 - v ^ 3) * aSeq 7 s0 i
        + v ^ 4 * aSeq 9 s0 i := by
    intro i
    have h := eterm_le (5 + (s0 + i)) u v (by have := hs_nn s0 hs0 i; linarith) hv hu
    unfold eTerm aSeq
    rw [shift_cast N i]
    exact h
  have hlo : ∀ i : ℕ,
      (u - v) * aSeq 3 s0 i - (u ^ 2 - v ^ 2) * aSeq 5 s0 i + (u ^ 3 - v ^ 3) * aSeq 7 s0 i
        - u ^ 4 * aSeq 9 s0 i ≤ eTerm u v (i + N) := by
    intro i
    have h := eterm_ge (5 + (s0 + i)) u v (by have := hs_nn s0 hs0 i; linarith) hv hu
    unfold eTerm aSeq
    rw [shift_cast N i]
    exact h
  have h3 := (summable_a3 s0 hs0).hasSum
  have h5 := (summable_a5 s0 hs0).hasSum
  have h7 := (summable_a7 s0 hs0).hasSum
  have h9 := (summable_a9 s0 hs0).hasSum
  have hUp := (((h3.mul_left (u - v)).sub (h5.mul_left (u ^ 2 - v ^ 2))).add (h7.mul_left (u ^ 3 - v ^ 3))).add
    (h9.mul_left (v ^ 4))
  have hLo := (((h3.mul_left (u - v)).sub (h5.mul_left (u ^ 2 - v ^ 2))).add (h7.mul_left (u ^ 3 - v ^ 3))).sub
    (h9.mul_left (u ^ 4))
  have hsum : Summable (fun i : ℕ => eTerm u v (i + N)) :=
    Summable.of_nonneg_of_le (fun i => eTerm_nn u v hv hvu _) hup hUp.summable
  refine ⟨hsum, ?_, ?_⟩
  · have := hasSum_le hlo hLo hsum.hasSum
    refine le_trans ?_ this
    unfold tailLo
    have a1 := z3_lo s0 hs0
    have a2 := z5_hi s0 hs0
    have a3 := z7_lo s0 hs0
    have a4 := z9_hi s0 hs0
    have c1 : 0 ≤ u - v := by linarith
    have c2 : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
    have c3 : 0 ≤ u ^ 3 - v ^ 3 := by
      have : v ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hv hvu 3
      linarith
    have c4 : 0 ≤ u ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 c1, mul_le_mul_of_nonneg_left a2 c2,
      mul_le_mul_of_nonneg_left a3 c3, mul_le_mul_of_nonneg_left a4 c4]
  · have := hasSum_le hup hsum.hasSum hUp
    refine le_trans this ?_
    unfold tailHi
    have a1 := z3_hi s0 hs0
    have a2 := z5_lo s0 hs0
    have a3 := z7_hi s0 hs0
    have a4 := z9_hi s0 hs0
    have c1 : 0 ≤ u - v := by linarith
    have c2 : 0 ≤ u ^ 2 - v ^ 2 := by nlinarith
    have c3 : 0 ≤ u ^ 3 - v ^ 3 := by
      have : v ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hv hvu 3
      linarith
    have c4 : 0 ≤ v ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left a1 c1, mul_le_mul_of_nonneg_left a2 c2,
      mul_le_mul_of_nonneg_left a3 c3, mul_le_mul_of_nonneg_left a4 c4]


/-! ## Part 4: the function enclosure of `k(τ) - k(45)` -/

/-- the top value `u = (45/2)²` and the variable `v = (τ/2)²`. -/
noncomputable def uTop : ℝ := (45 / 2) ^ 2

noncomputable def vOf (τ : ℝ) : ℝ := (τ / 2) ^ 2

/-- the exact head `Σ_{n<N} e_n`. -/
noncomputable def headE (N : ℕ) (τ : ℝ) : ℝ := ∑ n ∈ Finset.range N, eTerm uTop (vOf τ) n

lemma eTerm_eq_termK (τ : ℝ) (n : ℕ) : eTerm uTop (vOf τ) n = termK n 45 - termK n τ := by
  unfold eTerm termK uTop vOf
  ring

lemma hasSum_eTerm (τ : ℝ) :
    HasSum (fun n : ℕ => eTerm uTop (vOf τ) n) (archKernel 45 - archKernel τ) := by
  have h := (hasSum_termK 45).sub (hasSum_termK τ)
  have e : archKernel 45 - archKernel 0 - (archKernel τ - archKernel 0) = archKernel 45 - archKernel τ := by ring
  rw [e] at h
  simpa only [eTerm_eq_termK] using h

/-- **Exact splitting**: `k(45) - k(τ) = head_N(τ) + Σ_{i} e_{i+N}(τ)`. -/
lemma archKernel_split (N : ℕ) (τ : ℝ) :
    HasSum (fun i : ℕ => eTerm uTop (vOf τ) (i + N)) (archKernel 45 - archKernel τ - headE N τ) := by
  have := (hasSum_nat_add_iff' (f := fun n : ℕ => eTerm uTop (vOf τ) n) N).mpr (hasSum_eTerm τ)
  simpa [headE] using this

/-- **Enclosure for every cut `N ≥ 5`**: `head_N(τ) + tailLo ≤ k(45) − k(τ) ≤ head_N(τ) + tailHi` for `τ ∈ [0,45]`. -/
theorem archKernel_enclosure_aux (N : ℕ) (hN : 5 ≤ N) (τ : ℝ) (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    headE N τ + tailLo ((N : ℝ) - 19 / 4) uTop (vOf τ) ≤ archKernel 45 - archKernel τ ∧
    archKernel 45 - archKernel τ ≤ headE N τ + tailHi ((N : ℝ) - 19 / 4) uTop (vOf τ) := by
  have hv : 0 ≤ vOf τ := by unfold vOf; positivity
  have hvu : vOf τ ≤ uTop := by
    unfold vOf uTop
    have : τ / 2 ≤ 45 / 2 := by linarith
    have h2 : 0 ≤ τ / 2 := by linarith
    exact pow_le_pow_left₀ h2 this 2
  obtain ⟨hs, hlo, hhi⟩ := tail_enclosure N hN uTop (vOf τ) hv hvu
  have hh := (archKernel_split N τ).tsum_eq
  constructor <;> linarith


/-! ## Part 5: the width, and the concrete `N = 1000` enclosure -/

lemma tail_width_eq (s0 u v : ℝ) :
    tailHi s0 u v - tailLo s0 u v =
      (5 * Q3 s0 / 6) * ((u - v) + (u ^ 2 - v ^ 2)) + (14 * Q4 s0 / 8) * (u ^ 3 - v ^ 3)
        + (Q4 s0 / 8) * (u ^ 4 + v ^ 4) := by
  unfold tailHi tailLo; ring

lemma tail_width_le (s0 : ℝ) (hs0 : 0 ≤ s0) (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    tailHi s0 u v - tailLo s0 u v ≤
      (5 * Q3 s0 / 6) * (u + u ^ 2) + (14 * Q4 s0 / 8) * u ^ 3 + (Q4 s0 / 8) * (2 * u ^ 4) := by
  rw [tail_width_eq]
  have q3 := Q3_nn s0 hs0
  have q4 := Q4_nn s0 hs0
  have hu : 0 ≤ u := le_trans hv hvu
  have v2 : v ^ 2 ≥ 0 := by positivity
  have v3 : v ^ 3 ≥ 0 := by positivity
  have v4 : v ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hv hvu 4
  have a1 : (5 * Q3 s0 / 6) * ((u - v) + (u ^ 2 - v ^ 2)) ≤ (5 * Q3 s0 / 6) * (u + u ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a2 : (14 * Q4 s0 / 8) * (u ^ 3 - v ^ 3) ≤ (14 * Q4 s0 / 8) * u ^ 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a3 : (Q4 s0 / 8) * (u ^ 4 + v ^ 4) ≤ (Q4 s0 / 8) * (2 * u ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The cut: `N = 1000` terms. -/
def N0 : ℕ := 1000

/-- lower function bound for `k(τ) - k(45)`. -/
noncomputable def lowerK (τ : ℝ) : ℝ := -headE N0 τ - tailHi ((N0 : ℝ) - 19 / 4) uTop (vOf τ)

/-- upper function bound for `k(τ) - k(45)`. -/
noncomputable def upperK (τ : ℝ) : ℝ := -headE N0 τ - tailLo ((N0 : ℝ) - 19 / 4) uTop (vOf τ)

lemma width_const :
    (5 * Q3 ((N0 : ℝ) - 19 / 4) / 6) * (uTop + uTop ^ 2) + (14 * Q4 ((N0 : ℝ) - 19 / 4) / 8) * uTop ^ 3
      + (Q4 ((N0 : ℝ) - 19 / 4) / 8) * (2 * uTop ^ 4) ≤ 25 / 10 ^ 14 := by
  unfold Q3 Q4 uTop N0
  norm_num


/-- **Enclosure of `k(τ) - k(45)` on `[0,45]`**: `lowerK τ ≤ k τ - k 45 ≤ upperK τ`, width `≤ 2.5·10⁻¹³`. -/
theorem archKernel_enclosure (τ : ℝ) (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    lowerK τ ≤ archKernel τ - archKernel 45 ∧ archKernel τ - archKernel 45 ≤ upperK τ ∧
    upperK τ - lowerK τ ≤ 25 / 10 ^ 14 := by
  have hN : 5 ≤ N0 := by unfold N0; norm_num
  obtain ⟨h1, h2⟩ := archKernel_enclosure_aux N0 hN τ h0 h45
  have hv : 0 ≤ vOf τ := by unfold vOf; positivity
  have hvu : vOf τ ≤ uTop := by
    unfold vOf uTop
    have : τ / 2 ≤ 45 / 2 := by linarith
    have h2 : 0 ≤ τ / 2 := by linarith
    exact pow_le_pow_left₀ h2 this 2
  have hs0 : (0 : ℝ) ≤ (N0 : ℝ) - 19 / 4 := by unfold N0; norm_num
  have hw := tail_width_le _ hs0 uTop (vOf τ) hv hvu
  have hc := width_const
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerK; linarith
  · unfold upperK; linarith
  · unfold upperK lowerK; linarith

/-! ## Part 6: continuity -/

/-- digamma is continuous on the right half-plane (copied from `Counting.lean`). -/
theorem continuousOn_digamma_re_pos :
    ContinuousOn Complex.digamma {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z (fun m hm => ?_)).differentiableWithinAt
    have : z.re = -(m : ℝ) := by rw [hm]; simp
    have hz' : 0 < z.re := hz
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have ha : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hd.analyticOnNhd hU
  have hda : AnalyticOnNhd ℂ (deriv Complex.Gamma) {z : ℂ | 0 < z.re} := ha.deriv
  have : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z; simp [Complex.digamma_def, logDeriv_apply]
  rw [this]
  refine hda.continuousOn.div hd.continuousOn (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

/-- digamma along the line `Re z = ¼` is continuous (copied from `Counting.lean`). -/
theorem continuous_digamma_line :
    Continuous fun τ : ℝ => Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I) := by
  refine continuousOn_digamma_re_pos.comp_continuous (by fun_prop) (fun τ => ?_)
  simp

/-- `k = archKernel` is continuous (copied from the intake `Counting.lean`, `continuous_archKernel`). -/
theorem continuous_archKernel : Continuous archKernel := by
  unfold archKernel
  exact (Complex.continuous_re.comp continuous_digamma_line).sub continuous_const

lemma continuous_eTerm (n : ℕ) : Continuous fun τ : ℝ => eTerm uTop (vOf τ) n := by
  unfold eTerm vOf
  have hA : 0 < (n : ℝ) + 1 / 4 := by positivity
  refine Continuous.sub ?_ continuous_const
  refine continuous_const.div (by fun_prop) (fun τ => ?_)
  positivity

lemma continuous_headE (N : ℕ) : Continuous (headE N) := by
  unfold headE
  exact continuous_finsetSum _ (fun n _ => continuous_eTerm n)

lemma continuous_lowerK : Continuous lowerK := by
  unfold lowerK tailHi vOf
  have := continuous_headE N0
  fun_prop

lemma continuous_upperK : Continuous upperK := by
  unfold upperK tailLo vOf
  have := continuous_headE N0
  fun_prop


/-! ## Part 7: feeding the band base (`BandHM.hM_of_minorant`)

The definitions below are copied verbatim from `intake/raw/plans_2026-11-02/band_hM/BandHM.lean`
(namespace `RH.BandHM`), so that `ℓ` and the inequality `hle` can be transported by `rfl`/`unfold`. -/

namespace Band

open ArithmeticFunction

noncomputable def x₀ : ℝ := 299 / 100
noncomputable def T₀ : ℝ := 45

noncomputable def dirichletKernel (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) * Real.cos (τ * Real.log n)
      else 0)

noncomputable def collapsedMultiplier (x τ : ℝ) : ℝ := archKernel τ - 2 * dirichletKernel x τ

noncomputable def combMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ) / 2) else 0)

noncomputable def farFloor (x T : ℝ) : ℝ := archKernel T - 2 * combMass x

/-- `⌊2.99⌋₊ = 2` (verbatim from `BandHM.lean`). -/
theorem floor_x0 : ⌊x₀⌋₊ = 2 := by
  unfold x₀
  rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- the comb mass at `x₀` is `log 2/√2` (verbatim from `BandHM.lean`). -/
theorem combMass_x0 : combMass x₀ = Real.log 2 / Real.sqrt 2 := by
  unfold combMass
  rw [floor_x0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  ring

/-- the Dirichlet kernel at `x₀` is `(log 2/√2) cos(τ log 2)` (verbatim from `BandHM.lean`). -/
theorem dirichletKernel_x0 (τ : ℝ) :
    dirichletKernel x₀ τ = Real.log 2 / Real.sqrt 2 * Real.cos (τ * Real.log 2) := by
  unfold dirichletKernel
  rw [floor_x0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  left; ring

/-- `m - μ` at `x₀ = 2.99`, `T₀ = 45`: `(k τ - k 45) + 2S(1 - cos(τ log 2))`, `S = log 2/√2`. -/
theorem mMinusMu_eq (τ : ℝ) :
    collapsedMultiplier x₀ τ - farFloor x₀ T₀
      = (archKernel τ - archKernel 45)
        + 2 * (Real.log 2 / Real.sqrt 2) * (1 - Real.cos (τ * Real.log 2)) := by
  unfold collapsedMultiplier farFloor T₀
  rw [dirichletKernel_x0, combMass_x0]
  ring

/-- the explicit minorant `ℓ = lowerK + 2S(1 - cos(τ log 2))`. -/
noncomputable def ell (τ : ℝ) : ℝ :=
  lowerK τ + 2 * (Real.log 2 / Real.sqrt 2) * (1 - Real.cos (τ * Real.log 2))

/-- the matching explicit majorant. -/
noncomputable def ellUp (τ : ℝ) : ℝ :=
  upperK τ + 2 * (Real.log 2 / Real.sqrt 2) * (1 - Real.cos (τ * Real.log 2))

/-- **The minorant for the band base.** `ℓ` is continuous and, on `[0,45]` (so on `(0,T₀]`),
`ℓ ≤ m - μ ≤ ℓ + 2.5·10⁻¹³`. -/
theorem ell_enclosure (τ : ℝ) (h0 : 0 ≤ τ) (h45 : τ ≤ 45) :
    ell τ ≤ collapsedMultiplier x₀ τ - farFloor x₀ T₀ ∧
    collapsedMultiplier x₀ τ - farFloor x₀ T₀ ≤ ellUp τ ∧
    ellUp τ - ell τ ≤ 25 / 10 ^ 14 := by
  obtain ⟨h1, h2, h3⟩ := archKernel_enclosure τ h0 h45
  rw [mMinusMu_eq]
  unfold ell ellUp
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `ℓ` is continuous (so `ContinuousOn ℓ (Icc 0 T₀)`, the hypothesis `hℓ` of `hM_of_minorant`). -/
theorem continuous_ell : Continuous ell := by
  unfold ell
  have := continuous_lowerK
  fun_prop

/-- **`hle` of `BandHM.hM_of_minorant`**: `ℓ τ ≤ collapsedMultiplier x₀ τ − farFloor x₀ T₀` on `(0, T₀]`. -/
theorem hle_band (τ : ℝ) (hτ : τ ∈ Set.Ioc (0 : ℝ) T₀) :
    ell τ ≤ collapsedMultiplier x₀ τ - farFloor x₀ T₀ := by
  have : τ ≤ 45 := by simpa [T₀] using hτ.2
  exact (ell_enclosure τ hτ.1.le this).1

end Band


/-! ## Part 8: the same enclosure in exact rational arithmetic (kernel-evaluable) -/

namespace Exact

def uQ : ℚ := (45 / 2) ^ 2

def eTermQ (u v : ℚ) (n : ℕ) : ℚ :=
  ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + v) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + u)

def headQ (N : ℕ) (t : ℚ) : ℚ := ∑ n ∈ Finset.range N, eTermQ uQ ((t / 2) ^ 2) n

def Q1q (s : ℚ) : ℚ := 1 / ((4 + s) * (5 + s))
def Q2q (s : ℚ) : ℚ := 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))
def Q3q (s : ℚ) : ℚ := 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))
def Q4q (s : ℚ) : ℚ := 1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))

def tailLoQ (s0 u v : ℚ) : ℚ :=
  (u - v) * (Q1q s0 / 2 - Q2q s0 / 4) - (u ^ 2 - v ^ 2) * (Q2q s0 / 4)
    + (u ^ 3 - v ^ 3) * (Q3q s0 / 6 - 14 * (Q4q s0 / 8)) - u ^ 4 * (Q4q s0 / 8)

def tailHiQ (s0 u v : ℚ) : ℚ :=
  (u - v) * (Q1q s0 / 2 - Q2q s0 / 4 + 5 * (Q3q s0 / 6)) - (u ^ 2 - v ^ 2) * (Q2q s0 / 4 - 5 * (Q3q s0 / 6))
    + (u ^ 3 - v ^ 3) * (Q3q s0 / 6) + v ^ 4 * (Q4q s0 / 8)

def lowerQ (t : ℚ) : ℚ := -headQ N0 t - tailHiQ ((N0 : ℚ) - 19 / 4) uQ ((t / 2) ^ 2)
def upperQ (t : ℚ) : ℚ := -headQ N0 t - tailLoQ ((N0 : ℚ) - 19 / 4) uQ ((t / 2) ^ 2)

lemma eTermQ_cast (u v : ℚ) (n : ℕ) : ((eTermQ u v n : ℚ) : ℝ) = eTerm (u : ℝ) (v : ℝ) n := by
  unfold eTermQ eTerm; push_cast; rfl

lemma headQ_cast (N : ℕ) (t : ℚ) : ((headQ N t : ℚ) : ℝ) = headE N (t : ℝ) := by
  unfold headQ headE
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [eTermQ_cast]
  unfold uQ uTop vOf
  push_cast
  rfl

lemma tailLoQ_cast (s0 u v : ℚ) :
    ((tailLoQ s0 u v : ℚ) : ℝ) = tailLo (s0 : ℝ) (u : ℝ) (v : ℝ) := by
  unfold tailLoQ tailLo Q1q Q2q Q3q Q4q Q1 Q2 Q3 Q4
  push_cast; rfl

lemma tailHiQ_cast (s0 u v : ℚ) :
    ((tailHiQ s0 u v : ℚ) : ℝ) = tailHi (s0 : ℝ) (u : ℝ) (v : ℝ) := by
  unfold tailHiQ tailHi Q1q Q2q Q3q Q4q Q1 Q2 Q3 Q4
  push_cast; rfl

lemma lowerQ_cast (t : ℚ) : ((lowerQ t : ℚ) : ℝ) = lowerK (t : ℝ) := by
  unfold lowerQ lowerK
  rw [Rat.cast_sub, Rat.cast_neg, headQ_cast, tailHiQ_cast]
  unfold uQ uTop vOf
  push_cast
  rfl

lemma upperQ_cast (t : ℚ) : ((upperQ t : ℚ) : ℝ) = upperK (t : ℝ) := by
  unfold upperQ upperK
  rw [Rat.cast_sub, Rat.cast_neg, headQ_cast, tailLoQ_cast]
  unfold uQ uTop vOf
  push_cast
  rfl

end Exact



/-! ## Part 9: monotonicity and the unit-mesh step enclosure

`k` is increasing on `[0,∞)` (each Lorentzian tail `termK n` is), so on a piece `[i, i+1]` the two end-point values
enclose `k`.  The end-point values come from the `N = 1000` rational enclosure of Part 8; the table below
(12 decimals, generated by `gen_table.py`) is *checked in the kernel* against `Exact.lowerQ`/`Exact.upperQ`. -/

lemma termK_mono (n : ℕ) {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) : termK n σ ≤ termK n τ := by
  unfold termK
  have hA : 0 < (n : ℝ) + 1 / 4 := by positivity
  have hs : (σ / 2) ^ 2 ≤ (τ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have : ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) ≤
      ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (σ / 2) ^ 2) :=
    div_le_div_of_nonneg_left hA.le (by positivity) (by linarith)
  linarith

/-- **`k` is increasing on `[0,∞)`.** -/
theorem archKernel_mono {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) : archKernel σ ≤ archKernel τ := by
  have := hasSum_le (fun n => termK_mono n h0 h) (hasSum_termK σ) (hasSum_termK τ)
  linarith

namespace Exact

def loTab : List ℚ :=
  [(-7340948264677 : ℚ) / 10 ^ 12, (-3993911038555 : ℚ) / 10 ^ 12, (-3130321936419 : ℚ) / 10 ^ 12, (-2713008905192 : ℚ) / 10 ^ 12, (-2422992166888 : ℚ) / 10 ^ 12, (-2198883063697 : ℚ) / 10 ^ 12, (-2016045581778 : ℚ) / 10 ^ 12, (-1861585174176 : ℚ) / 10 ^ 12, (-1727853206996 : ℚ) / 10 ^ 12, (-1609932856515 : ℚ) / 10 ^ 12, (-1504474218586 : ℚ) / 10 ^ 12, (-1409091491899 : ℚ) / 10 ^ 12, (-1322024966864 : ℚ) / 10 ^ 12, (-1241939358826 : ℚ) / 10 ^ 12, (-1167797357601 : ℚ) / 10 ^ 12, (-1098777040316 : ℚ) / 10 ^ 12, (-1034216061529 : ℚ) / 10 ^ 12, (-973572830585 : ℚ) / 10 ^ 12, (-916398824361 : ℚ) / 10 ^ 12, (-862318408857 : ℚ) / 10 ^ 12, (-811013850606 : ℚ) / 10 ^ 12, (-762213993912 : ℚ) / 10 ^ 12, (-715685577817 : ℚ) / 10 ^ 12, (-671226486979 : ℚ) / 10 ^ 12, (-628660441473 : ℚ) / 10 ^ 12, (-587832772341 : ℚ) / 10 ^ 12, (-548607026889 : ℚ) / 10 ^ 12, (-510862215508 : ℚ) / 10 ^ 12, (-474490559815 : ℚ) / 10 ^ 12, (-439395636383 : ℚ) / 10 ^ 12, (-405490835502 : ℚ) / 10 ^ 12, (-372698072889 : ℚ) / 10 ^ 12, (-340946706122 : ℚ) / 10 ^ 12, (-310172617947 : ℚ) / 10 ^ 12, (-280317436533 : ℚ) / 10 ^ 12, (-251327868838 : ℚ) / 10 ^ 12, (-223155127953 : ℚ) / 10 ^ 12, (-195754438950 : ℚ) / 10 ^ 12, (-169084610665 : ℚ) / 10 ^ 12, (-143107663142 : ℚ) / 10 ^ 12, (-117788502262 : ℚ) / 10 ^ 12, (-93094634571 : ℚ) / 10 ^ 12, (-68995916480 : ℚ) / 10 ^ 12, (-45464333004 : ℚ) / 10 ^ 12, (-22473801927 : ℚ) / 10 ^ 12, (-1 : ℚ) / 10 ^ 12]
def hiTab : List ℚ :=
  [(-7340948264676 : ℚ) / 10 ^ 12, (-3993911038553 : ℚ) / 10 ^ 12, (-3130321936418 : ℚ) / 10 ^ 12, (-2713008905190 : ℚ) / 10 ^ 12, (-2422992166886 : ℚ) / 10 ^ 12, (-2198883063696 : ℚ) / 10 ^ 12, (-2016045581777 : ℚ) / 10 ^ 12, (-1861585174174 : ℚ) / 10 ^ 12, (-1727853206995 : ℚ) / 10 ^ 12, (-1609932856514 : ℚ) / 10 ^ 12, (-1504474218585 : ℚ) / 10 ^ 12, (-1409091491898 : ℚ) / 10 ^ 12, (-1322024966863 : ℚ) / 10 ^ 12, (-1241939358824 : ℚ) / 10 ^ 12, (-1167797357599 : ℚ) / 10 ^ 12, (-1098777040314 : ℚ) / 10 ^ 12, (-1034216061528 : ℚ) / 10 ^ 12, (-973572830583 : ℚ) / 10 ^ 12, (-916398824360 : ℚ) / 10 ^ 12, (-862318408856 : ℚ) / 10 ^ 12, (-811013850605 : ℚ) / 10 ^ 12, (-762213993911 : ℚ) / 10 ^ 12, (-715685577816 : ℚ) / 10 ^ 12, (-671226486978 : ℚ) / 10 ^ 12, (-628660441472 : ℚ) / 10 ^ 12, (-587832772340 : ℚ) / 10 ^ 12, (-548607026887 : ℚ) / 10 ^ 12, (-510862215507 : ℚ) / 10 ^ 12, (-474490559814 : ℚ) / 10 ^ 12, (-439395636382 : ℚ) / 10 ^ 12, (-405490835501 : ℚ) / 10 ^ 12, (-372698072888 : ℚ) / 10 ^ 12, (-340946706121 : ℚ) / 10 ^ 12, (-310172617946 : ℚ) / 10 ^ 12, (-280317436531 : ℚ) / 10 ^ 12, (-251327868837 : ℚ) / 10 ^ 12, (-223155127952 : ℚ) / 10 ^ 12, (-195754438949 : ℚ) / 10 ^ 12, (-169084610664 : ℚ) / 10 ^ 12, (-143107663141 : ℚ) / 10 ^ 12, (-117788502261 : ℚ) / 10 ^ 12, (-93094634570 : ℚ) / 10 ^ 12, (-68995916479 : ℚ) / 10 ^ 12, (-45464333003 : ℚ) / 10 ^ 12, (-22473801926 : ℚ) / 10 ^ 12, (1 : ℚ) / 10 ^ 12]

/-- the kernel-checked certificate: every table entry encloses the exact rational enclosure value. -/
theorem table_check :
    ∀ i < 46, loTab.getD i 0 ≤ lowerQ (i : ℚ) ∧ upperQ (i : ℚ) ≤ hiTab.getD i 0 := by
  decide +kernel

end Exact

/-- **Unit-mesh step enclosure.** For `i < 45` and `τ ∈ [i, i+1]`:
`loTab i ≤ k τ - k 45 ≤ hiTab (i+1)` (12-decimal certified rational endpoints). -/
theorem step_enclosure (i : ℕ) (hi : i < 45) (τ : ℝ) (h1 : (i : ℝ) ≤ τ) (h2 : τ ≤ (i : ℝ) + 1) :
    ((Exact.loTab.getD i 0 : ℚ) : ℝ) ≤ archKernel τ - archKernel 45 ∧
    archKernel τ - archKernel 45 ≤ ((Exact.hiTab.getD (i + 1) 0 : ℚ) : ℝ) := by
  have c1 := Exact.table_check i (by omega)
  have c2 := Exact.table_check (i + 1) (by omega)
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi45 : (i : ℝ) ≤ 45 := by exact_mod_cast hi.le
  have hi1 : ((i : ℝ) + 1) ≤ 45 := by
    have : i + 1 ≤ 45 := hi
    exact_mod_cast this
  have e1 := archKernel_enclosure (i : ℝ) hi0 hi45
  have e2 := archKernel_enclosure ((i : ℝ) + 1) (by linarith) hi1
  have l1 : ((Exact.loTab.getD i 0 : ℚ) : ℝ) ≤ ((Exact.lowerQ (i : ℚ) : ℚ) : ℝ) := by exact_mod_cast c1.1
  have l2 : ((Exact.upperQ ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((Exact.hiTab.getD (i + 1) 0 : ℚ) : ℝ) := by
    exact_mod_cast c2.2
  rw [Exact.lowerQ_cast] at l1
  rw [Exact.upperQ_cast] at l2
  push_cast at l1 l2
  have m1 := archKernel_mono hi0 h1
  have m2 := archKernel_mono (by linarith : (0:ℝ) ≤ τ) h2
  constructor <;> linarith [e1.1, e2.2.1]

end RH.ArchEnclosure
