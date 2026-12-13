import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The gap is a boost against a rotation

Tom, 2026-12-13: "it can't outrun so the lag is the mas gap between the angles.. phi"; "why we get the relatisitiv
dilation invariance in here as well"; "Yes, prove it here should be on the same pin".

A step of degree `q + 1` whose other eigenvalues `λ` obey Ramanujan's bound `|λ| ≤ 2√q` (the quaternion class walk of
ym_gap, `ClassCount`, `Level23`; the rank-16 genus of rh-lean with `q = p¹¹`, `RH.Rank16Holonomy.gap16`) reads as
special relativity at the rapidity `η = ½ log q`:

* **the vacuum is a boost**: `q + 1 = 2√q cosh η` (`vacuum_eq`), velocity `tanh η = (q − 1)/(q + 1)` (`tanh_rapidity`);
* **matter is a rotation**: under Ramanujan every `λ` is `2√q cos θ` for a real angle `θ` (`angle_of_ramanujan`);
* **the decay per step is rotation over boost**: `λ/(q + 1) = cos θ / cosh η` (`decay_ratio`), at most the time-dilation
  factor `1/γ = sech η = √(1 − v²)` (`decay_le_time_dilation`, `sech_rapidity_eq`), strictly below one when `q ≠ 1`;
* **ym_gap's contraction is the squared time dilation**: `κ = 4q/(q + 1)² = sech² η` (`kappa_eq_sech_sq`);
* **the gap is the lag between the two angles**: `(q + 1) − λ = 2√q (cosh η − cos θ)` (`gap_eq`), at least
  `(√q − 1)²` (`gap_ge`, ym_gap's `strong_gap` at `q = 3`), positive for `q ≠ 1` (`gap_pos`).
* **range `k`, the harmonics** (Tom: "longer range stuka to stukah coupling maybe by wave or dimensional mismatch
  harmonics"; "Yes, add it"): gluing `k` times at one prime (Hecke at `p^k`, `heckePow`) on matter gives `√q^k χ_k(θ)`, with
  `χ_k` the character of the spin-`k/2` representation of `SU(2)` at the rotation by `θ` (`heckePow_rotation`, Weyl's formula
  `χ_k(θ) sin θ = sin((k + 1)θ)`, `su2Char_mul_sin`); on the vacuum it gives `1 + q + ⋯ + q^k = √q^k B_k(η)`, the same harmonic
  of the boost (`heckePow_vacuum`, `vacuum_eq_boostChar`); at long range matter decays against the vacuum at the rapidity per
  gluing, `≤ (k + 1) e^{−kη}` (`long_range_decay`).
* **the speed limit across dimensions** (Tom: "its still imited by the speed of light and dilartion"; "Yes, add it"):
  rapidities add (`rapidity_mul`, `rapidity_pow`); the photon's outer pair in dimension `m + 2` sits at `1` and `p^m`, and
  going up eight dimensions is a boost of rapidity `4 log p`, the `ε⁴` of gravity compression (`rapidity_up_eight`);
  velocities compose by the relativistic law (`tanh_add_eq`, `velocity_up_eight`), stay below light at every
  dimension (`velocity_lt_light`), and tend to it (`velocity_tendsto_light`), while the time dilation is at most `2/√q`
  (`time_dilation_le`) and tends to zero (`time_dilation_tendsto_zero`). At `p = 2`: `63/65` in rank 8, `16383/16385`
  in rank 16, `2047/2049` for `Δ` (`velocity_rank8`, `velocity_rank16`, `velocity_delta`).

Instances: level 23 at `q = 2` (`η = ½ log 2`, velocity `1/3`), where the top matter eigenvalue is the golden ratio
`φ = 2√2 cos θ`, decay `φ/3` and contraction `(φ/3)²` (`level23_golden`); the rank-16 genus, `q = p¹¹`, where
`1 + p¹¹ − τ(p) = 2p^{11/2}(cosh η − cos θ_p)` given Deligne's bound (`rank16_gap_angles`).

These are identities of the walk. They do not bear on the open weak-coupling step of the Yang–Mills gap (ym_gap's
`ClassDefect`, Seth's `ScheduleOneSidedRPDecay`): there the class model must exist for the gauge theory itself.
Mathlib only; the pin is rh-lean's (Lean v4.33.1, Mathlib `0df444a`), the same as lattice-collab's `yang-mills` branch.
-/

set_option autoImplicit false

namespace RH.BoostRotation

open Real

/-- The rapidity of the vacuum at a step of degree `q + 1`: `η = ½ log q`. -/
noncomputable def rapidity (q : ℝ) : ℝ := Real.log q / 2

theorem exp_rapidity {q : ℝ} (hq : 0 < q) : exp (rapidity q) = √q := by
  have h1 : 0 < exp (rapidity q) := exp_pos _
  have h2 : exp (rapidity q) ^ 2 = q := by
    rw [← exp_nat_mul, rapidity]
    push_cast
    rw [show (2 : ℝ) * (Real.log q / 2) = Real.log q by ring, exp_log hq]
  rw [show √q = √(exp (rapidity q) ^ 2) by rw [h2], sqrt_sq h1.le]

theorem exp_neg_rapidity {q : ℝ} (hq : 0 < q) : exp (-rapidity q) = (√q)⁻¹ := by
  rw [exp_neg, exp_rapidity hq]

/-- **The vacuum is a boost**: `cosh η = (q + 1)/(2√q)`. -/
theorem cosh_rapidity {q : ℝ} (hq : 0 < q) : cosh (rapidity q) = (q + 1) / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q * √q = q := mul_self_sqrt hq.le
  rw [cosh_eq, exp_rapidity hq, exp_neg_rapidity hq]
  field_simp
  nlinarith [hss]

theorem sinh_rapidity {q : ℝ} (hq : 0 < q) : sinh (rapidity q) = (q - 1) / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q * √q = q := mul_self_sqrt hq.le
  rw [sinh_eq, exp_rapidity hq, exp_neg_rapidity hq]
  field_simp
  nlinarith [hss]

/-- The vacuum's degree is the boost: `q + 1 = 2√q cosh η`. -/
theorem vacuum_eq {q : ℝ} (hq : 0 < q) : q + 1 = 2 * √q * cosh (rapidity q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [cosh_rapidity hq]
  field_simp

/-- **The velocity of the boost**: `tanh η = (q − 1)/(q + 1)`. -/
theorem tanh_rapidity {q : ℝ} (hq : 0 < q) : tanh (rapidity q) = (q - 1) / (q + 1) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  rw [tanh_eq_sinh_div_cosh, sinh_rapidity hq, cosh_rapidity hq]
  field_simp

/-- **ym_gap's contraction is the squared time dilation**: `4q/(q + 1)² = sech² η`. -/
theorem kappa_eq_sech_sq {q : ℝ} (hq : 0 < q) : 4 * q / (q + 1) ^ 2 = 1 / cosh (rapidity q) ^ 2 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  rw [cosh_rapidity hq, div_pow, one_div_div, mul_pow, hss]
  ring

/-- **The time-dilation factor**: `sech η = √(1 − v²)` with `v = tanh η = (q − 1)/(q + 1)`. -/
theorem sech_rapidity_eq {q : ℝ} (hq : 0 < q) :
    1 / cosh (rapidity q) = √(1 - ((q - 1) / (q + 1)) ^ 2) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hq1 : 0 < q + 1 := by linarith
  have hpos : 0 ≤ 1 / cosh (rapidity q) := (one_div_pos.2 (cosh_pos _)).le
  have hsq : (1 / cosh (rapidity q)) ^ 2 = 1 - ((q - 1) / (q + 1)) ^ 2 := by
    rw [div_pow, one_pow, ← kappa_eq_sech_sq hq]
    field_simp
    ring
  rw [← hsq, sqrt_sq hpos]

theorem rapidity_ne_zero {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : rapidity q ≠ 0 := by
  unfold rapidity
  have : Real.log q ≠ 0 := log_ne_zero_of_pos_of_ne_one hq h1
  intro h; apply this; linarith

theorem one_lt_cosh_rapidity {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 1 < cosh (rapidity q) :=
  one_lt_cosh.2 (rapidity_ne_zero hq h1)

/-- **Ramanujan makes matter a rotation**: `|λ| ≤ 2√q` gives a real angle with `λ = 2√q cos θ`. -/
theorem angle_of_ramanujan {q lam : ℝ} (hq : 0 < q) (hR : |lam| ≤ 2 * √q) :
    ∃ θ : ℝ, lam = 2 * √q * cos θ := by
  have hs : 0 < 2 * √q := by have := sqrt_pos.2 hq; linarith
  refine ⟨arccos (lam / (2 * √q)), ?_⟩
  have h1 : -1 ≤ lam / (2 * √q) := by
    rw [le_div_iff₀ hs]; have := neg_abs_le lam; linarith
  have h2 : lam / (2 * √q) ≤ 1 := by
    rw [div_le_iff₀ hs]; have := le_abs_self lam; linarith
  rw [cos_arccos h1 h2]
  field_simp

/-- **The decay per step is rotation over boost**: `2√q cos θ/(q + 1) = cos θ / cosh η`. -/
theorem decay_ratio {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    2 * √q * cos θ / (q + 1) = cos θ / cosh (rapidity q) := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hq1 : 0 < q + 1 := by linarith
  rw [cosh_rapidity hq]
  field_simp

/-- **No mode outruns the time dilation**: under Ramanujan, `|λ|/(q + 1) ≤ sech η`. -/
theorem decay_le_time_dilation {q lam : ℝ} (hq : 0 < q) (hR : |lam| ≤ 2 * √q) :
    |lam| / (q + 1) ≤ 1 / cosh (rapidity q) := by
  have hq1 : 0 < q + 1 := by linarith
  have hc : 1 / cosh (rapidity q) = 2 * √q / (q + 1) := by
    rw [cosh_rapidity hq, one_div_div]
  rw [hc]
  exact div_le_div_of_nonneg_right hR hq1.le

/-- The time-dilation factor is below one away from `q = 1`. -/
theorem time_dilation_lt_one {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 1 / cosh (rapidity q) < 1 := by
  have := one_lt_cosh_rapidity hq h1
  rw [div_lt_one (by linarith)]
  exact this

/-- **The gap is the lag between the two angles**: `(q + 1) − 2√q cos θ = 2√q (cosh η − cos θ)`. -/
theorem gap_eq {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    (q + 1) - 2 * √q * cos θ = 2 * √q * (cosh (rapidity q) - cos θ) := by
  rw [mul_sub, ← vacuum_eq hq]

/-- The smallest gap, at `θ = 0`: `(q + 1) − λ ≥ (√q − 1)²` under `λ ≤ 2√q`. -/
theorem gap_ge {q lam : ℝ} (hq : 0 < q) (hR : lam ≤ 2 * √q) : (√q - 1) ^ 2 ≤ (q + 1) - lam := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  nlinarith [hss]

/-- **The gap is positive** away from `q = 1`. -/
theorem gap_pos {q lam : ℝ} (hq : 0 < q) (h1 : q ≠ 1) (hR : lam ≤ 2 * √q) : 0 < (q + 1) - lam := by
  have hs : √q ≠ 1 := by
    intro h; apply h1
    have := sq_sqrt hq.le; rw [h] at this; linarith
  have hpos : 0 < (√q - 1) ^ 2 := by
    have : √q - 1 ≠ 0 := sub_ne_zero.2 hs
    positivity
  linarith [gap_ge hq hR]

/-! ## Level 23: the golden angle -/

theorem cosh_rapidity_two : cosh (rapidity 2) = 3 / (2 * √2) := by
  rw [cosh_rapidity (by norm_num)]; norm_num

/-- At `q = 2` the vacuum moves at velocity `1/3`. -/
theorem tanh_rapidity_two : tanh (rapidity 2) = 1 / 3 := by
  rw [tanh_rapidity (by norm_num)]; norm_num

theorem goldenRatio_le_two_sqrt_two : goldenRatio ≤ 2 * √2 := by
  have h2 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have := goldenRatio_lt_two
  linarith

/-- **Level 23, `q = 2`**: the golden ratio is a rotation, `φ = 2√2 cos θ`; its decay per step is `φ/3 = cos θ/cosh η`;
its contraction `(φ/3)²` is below the time dilation `sech² η = 8/9`; and its gap is `3 − φ = 2√2 (cosh η − cos θ) > 0`. -/
theorem level23_golden :
    ∃ θ : ℝ, goldenRatio = 2 * √2 * cos θ ∧ goldenRatio / 3 = cos θ / cosh (rapidity 2) ∧
      (goldenRatio / 3) ^ 2 < 1 / cosh (rapidity 2) ^ 2 ∧ 1 / cosh (rapidity 2) ^ 2 = 8 / 9 ∧
      3 - goldenRatio = 2 * √2 * (cosh (rapidity 2) - cos θ) ∧ 0 < 3 - goldenRatio := by
  have hR : |goldenRatio| ≤ 2 * √2 := by
    rw [abs_of_pos goldenRatio_pos]; exact goldenRatio_le_two_sqrt_two
  obtain ⟨θ, hθ⟩ := angle_of_ramanujan (q := 2) (by norm_num) hR
  have hk : 1 / cosh (rapidity 2) ^ 2 = 8 / 9 := by
    rw [← kappa_eq_sech_sq (by norm_num)]; norm_num
  refine ⟨θ, hθ, ?_, ?_, hk, ?_, ?_⟩
  · have := decay_ratio (q := 2) (by norm_num) θ
    rw [← hθ] at this
    rw [← this]; norm_num
  · rw [hk]
    have h0 := goldenRatio_pos
    have h2 := goldenRatio_lt_two
    nlinarith
  · have := gap_eq (q := 2) (by norm_num) θ
    rw [← hθ] at this
    rw [← this]; norm_num
  · linarith [goldenRatio_lt_two]

/-! ## The rank-16 genus: Δ's angle against the photon's boost -/

/-- **Rank 16, `q = p¹¹`**: given Deligne's bound `|τ(p)| ≤ 2 p^{11/2}`, `τ(p)` is a rotation `2√(p¹¹) cos θ_p`, and the
gap of the genus walk `(1 + p + p² + p³)(1 + p¹¹ − τ(p))` is the ladder factor times `2√(p¹¹)(cosh η − cos θ_p)`, `η = ½ log p¹¹`,
positive for every prime. -/
theorem rank16_gap_angles {p : ℕ} (hp : p.Prime) {τ : ℝ} (hD : |τ| ≤ 2 * √((p : ℝ) ^ 11)) :
    ∃ θ : ℝ, τ = 2 * √((p : ℝ) ^ 11) * cos θ ∧
      (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℝ) ^ 11 - τ) =
        (1 + p + p ^ 2 + p ^ 3) * (2 * √((p : ℝ) ^ 11) * (cosh (rapidity ((p : ℝ) ^ 11)) - cos θ)) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℝ) ^ 11 - τ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq : (0 : ℝ) < (p : ℝ) ^ 11 := by positivity
  have hq1 : (p : ℝ) ^ 11 ≠ 1 := by
    have : (1 : ℝ) < (p : ℝ) ^ 11 := one_lt_pow₀ hp1 (by norm_num)
    linarith
  obtain ⟨θ, hθ⟩ := angle_of_ramanujan hq hD
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [hθ, show 1 + (p : ℝ) ^ 11 - 2 * √((p : ℝ) ^ 11) * cos θ
        = ((p : ℝ) ^ 11 + 1) - 2 * √((p : ℝ) ^ 11) * cos θ by ring, gap_eq hq θ]
  · have hladder : (0 : ℝ) < 1 + p + p ^ 2 + p ^ 3 := by positivity
    have hle : τ ≤ 2 * √((p : ℝ) ^ 11) := le_trans (le_abs_self τ) hD
    have := gap_pos hq hq1 hle
    exact mul_pos hladder (by linarith)

/-! ## Range `k`: the harmonics

Gluing `k` times at one prime is the Hecke operator at `p^k`. On an eigenvector its value follows Hecke's recursion
`a_{k+2} = λ a_{k+1} − q a_k`. For matter (`λ = 2√q cos θ`) the value is `√q^k` times the character of the spin-`k/2`
representation of `SU(2)` at the rotation by `θ`, the `k`-th harmonic of the angle; for the vacuum (`λ = q + 1`) it is `√q^k`
times the same harmonic of the boost. At long range every matter mode decays against the vacuum at the rate `η` per gluing.
-/

/-- **Gluing `k` times at one prime**: Hecke's recursion `a₀ = 1`, `a₁ = λ`, `a_{k+2} = λ a_{k+1} − q a_k`
(`T_{p^{k+2}} = T_p T_{p^{k+1}} − p^w T_{p^k}` on an eigenvector, `q = p^w`). -/
noncomputable def heckePow (q lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => lam
  | k + 2 => lam * heckePow q lam (k + 1) - q * heckePow q lam k

/-- **The character of the spin-`k/2` representation of `SU(2)` at the rotation by `θ`**: the trace of
`diag(e^{i(k − 2j)θ})_{j ≤ k}`, `Σ_j cos((k − 2j)θ)`. -/
noncomputable def su2Char (k : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), cos (((k : ℝ) - 2 * j) * θ)

/-- The same harmonic at the boost `η` (the angle made imaginary): `Σ_j cosh((k − 2j)η)`. -/
noncomputable def boostChar (k : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), cosh (((k : ℝ) - 2 * j) * η)

theorem su2Char_zero (θ : ℝ) : su2Char 0 θ = 1 := by simp [su2Char]

theorem su2Char_one (θ : ℝ) : su2Char 1 θ = 2 * cos θ := by
  simp only [su2Char, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  rw [show ((1 : ℝ) - 2 * 1) * θ = -θ by ring, cos_neg]
  ring_nf

theorem boostChar_zero (η : ℝ) : boostChar 0 η = 1 := by simp [boostChar]

theorem boostChar_one (η : ℝ) : boostChar 1 η = 2 * cosh η := by
  simp only [boostChar, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  rw [show ((1 : ℝ) - 2 * 1) * η = -η by ring, cosh_neg]
  ring_nf

/-- The harmonics obey the rotation's recursion: `χ_{k+2} = 2 cos θ χ_{k+1} − χ_k`. -/
theorem su2Char_succ_succ (k : ℕ) (θ : ℝ) :
    su2Char (k + 2) θ = 2 * cos θ * su2Char (k + 1) θ - su2Char k θ := by
  have key : ∀ j : ℕ, 2 * cos θ * cos ((((k + 1 : ℕ) : ℝ) - 2 * j) * θ) =
      cos ((((k + 2 : ℕ) : ℝ) - 2 * j) * θ) + cos (((k : ℝ) - 2 * j) * θ) := by
    intro j
    push_cast
    rw [show ((k : ℝ) + 2 - 2 * j) * θ = ((k : ℝ) + 1 - 2 * j) * θ + θ by ring,
      show ((k : ℝ) - 2 * j) * θ = ((k : ℝ) + 1 - 2 * j) * θ - θ by ring, cos_add, cos_sub]
    ring
  have h1 : 2 * cos θ * su2Char (k + 1) θ =
      ∑ j ∈ Finset.range (k + 2), cos ((((k + 2 : ℕ) : ℝ) - 2 * j) * θ) +
      ∑ j ∈ Finset.range (k + 2), cos (((k : ℝ) - 2 * j) * θ) := by
    unfold su2Char
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => key j)
  have h2 : ∑ j ∈ Finset.range (k + 2), cos (((k : ℝ) - 2 * j) * θ) =
      su2Char k θ + cos (((k : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * θ) := by
    rw [Finset.sum_range_succ]; rfl
  have h3 : su2Char (k + 2) θ = ∑ j ∈ Finset.range (k + 2), cos ((((k + 2 : ℕ) : ℝ) - 2 * j) * θ) +
      cos ((((k + 2 : ℕ) : ℝ) - 2 * ((k + 2 : ℕ) : ℝ)) * θ) := by
    unfold su2Char; rw [Finset.sum_range_succ]
  have h4 : cos ((((k + 2 : ℕ) : ℝ) - 2 * ((k + 2 : ℕ) : ℝ)) * θ) =
      cos (((k : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * θ) := by
    push_cast; congr 1; ring
  rw [h1, h2, h3, h4]; ring

/-- The boost's harmonics obey the boost's recursion: `B_{k+2} = 2 cosh η B_{k+1} − B_k`. -/
theorem boostChar_succ_succ (k : ℕ) (η : ℝ) :
    boostChar (k + 2) η = 2 * cosh η * boostChar (k + 1) η - boostChar k η := by
  have key : ∀ j : ℕ, 2 * cosh η * cosh ((((k + 1 : ℕ) : ℝ) - 2 * j) * η) =
      cosh ((((k + 2 : ℕ) : ℝ) - 2 * j) * η) + cosh (((k : ℝ) - 2 * j) * η) := by
    intro j
    push_cast
    rw [show ((k : ℝ) + 2 - 2 * j) * η = ((k : ℝ) + 1 - 2 * j) * η + η by ring,
      show ((k : ℝ) - 2 * j) * η = ((k : ℝ) + 1 - 2 * j) * η - η by ring, cosh_add, cosh_sub]
    ring
  have h1 : 2 * cosh η * boostChar (k + 1) η =
      ∑ j ∈ Finset.range (k + 2), cosh ((((k + 2 : ℕ) : ℝ) - 2 * j) * η) +
      ∑ j ∈ Finset.range (k + 2), cosh (((k : ℝ) - 2 * j) * η) := by
    unfold boostChar
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => key j)
  have h2 : ∑ j ∈ Finset.range (k + 2), cosh (((k : ℝ) - 2 * j) * η) =
      boostChar k η + cosh (((k : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * η) := by
    rw [Finset.sum_range_succ]; rfl
  have h3 : boostChar (k + 2) η = ∑ j ∈ Finset.range (k + 2), cosh ((((k + 2 : ℕ) : ℝ) - 2 * j) * η) +
      cosh ((((k + 2 : ℕ) : ℝ) - 2 * ((k + 2 : ℕ) : ℝ)) * η) := by
    unfold boostChar; rw [Finset.sum_range_succ]
  have h4 : cosh ((((k + 2 : ℕ) : ℝ) - 2 * ((k + 2 : ℕ) : ℝ)) * η) =
      cosh (((k : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) * η) := by
    push_cast; congr 1; ring
  rw [h1, h2, h3, h4]; ring

/-- **Weyl's character formula for `SU(2)`**: `χ_k(θ) sin θ = sin((k + 1)θ)`. -/
theorem su2Char_mul_sin (θ : ℝ) (k : ℕ) : su2Char k θ * sin θ = sin (((k : ℝ) + 1) * θ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [su2Char_zero]
    | 1, _ =>
      rw [su2Char_one]; push_cast
      rw [show ((1 : ℝ) + 1) * θ = θ + θ by ring, sin_add]; ring
    | k + 2, ih =>
      rw [su2Char_succ_succ, sub_mul, mul_assoc, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      rw [show ((k : ℝ) + 2 + 1) * θ = ((k : ℝ) + 1 + 1) * θ + θ by ring,
        show ((k : ℝ) + 1) * θ = ((k : ℝ) + 1 + 1) * θ - θ by ring, sin_add, sin_sub]
      ring

/-- Each harmonic is at most its dimension: `|χ_k(θ)| ≤ k + 1`. -/
theorem abs_su2Char_le (k : ℕ) (θ : ℝ) : |su2Char k θ| ≤ k + 1 := by
  unfold su2Char
  calc |∑ j ∈ Finset.range (k + 1), cos (((k : ℝ) - 2 * j) * θ)|
      ≤ ∑ j ∈ Finset.range (k + 1), |cos (((k : ℝ) - 2 * j) * θ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) := Finset.sum_le_sum (fun j _ => abs_cos_le_one _)
    _ = k + 1 := by simp

/-- **Matter at range `k`**: gluing `k` times at one prime on a rotation `λ = 2√q cos θ` gives `√q^k χ_k(θ)`, the `k`-th
harmonic of the angle (the spin-`k/2` character of `SU(2)`). -/
theorem heckePow_rotation {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    heckePow q (2 * √q * cos θ) k = √q ^ k * su2Char k θ := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckePow, su2Char_zero]
    | 1, _ => simp only [heckePow, su2Char_one]; ring
    | k + 2, ih =>
      simp only [heckePow]
      rw [ih (k + 1) (by omega), ih k (by omega), su2Char_succ_succ]
      linear_combination (√q ^ k * su2Char k θ) * hss

/-- **The vacuum at range `k`**: gluing `k` times on a boost `λ = 2√q cosh η` gives `√q^k B_k(η)`. -/
theorem heckePow_boost {q : ℝ} (hq : 0 ≤ q) (η : ℝ) (k : ℕ) :
    heckePow q (2 * √q * cosh η) k = √q ^ k * boostChar k η := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckePow, boostChar_zero]
    | 1, _ => simp only [heckePow, boostChar_one]; ring
    | k + 2, ih =>
      simp only [heckePow]
      rw [ih (k + 1) (by omega), ih k (by omega), boostChar_succ_succ]
      linear_combination (√q ^ k * boostChar k η) * hss

/-- The vacuum at range `k` counts: `1 + q + ⋯ + q^k`. -/
theorem heckePow_vacuum (q : ℝ) (k : ℕ) : heckePow q (q + 1) k = ∑ j ∈ Finset.range (k + 1), q ^ j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckePow]
    | 1, _ => simp [heckePow, Finset.sum_range_succ]; ring
    | k + 2, ih =>
      simp only [heckePow]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp only [Finset.sum_range_succ]
      ring

/-- **The vacuum is the boost's harmonic**: `1 + q + ⋯ + q^k = √q^k B_k(η)` at `η = ½ log q`. -/
theorem vacuum_eq_boostChar {q : ℝ} (hq : 0 < q) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), q ^ j = √q ^ k * boostChar k (rapidity q) := by
  rw [← heckePow_vacuum, ← heckePow_boost hq.le, ← vacuum_eq hq]

/-- **Matter decays against the vacuum at the rapidity per gluing**: under Ramanujan, at range `k`,
`|a_k| / (1 + q + ⋯ + q^k) ≤ (k + 1) e^{−kη}`. -/
theorem long_range_decay {q lam : ℝ} (hq : 0 < q) (hR : |lam| ≤ 2 * √q) (k : ℕ) :
    |heckePow q lam k| / heckePow q (q + 1) k ≤ (k + 1) * exp (-(k * rapidity q)) := by
  obtain ⟨θ, hθ⟩ := angle_of_ramanujan hq hR
  have hs : 0 < √q := sqrt_pos.2 hq
  have hsk : 0 < √q ^ k := pow_pos hs k
  have hvac : q ^ k ≤ heckePow q (q + 1) k := by
    rw [heckePow_vacuum, Finset.sum_range_succ]
    have : 0 ≤ ∑ j ∈ Finset.range k, q ^ j := Finset.sum_nonneg (fun j _ => pow_nonneg hq.le j)
    linarith
  have hqk : 0 < q ^ k := pow_pos hq k
  have hexp : exp (k * rapidity q) = √q ^ k := by
    rw [← exp_rapidity hq, ← exp_nat_mul]
  have hqsq : q ^ k = √q ^ k * √q ^ k := by
    rw [← mul_pow, mul_self_sqrt hq.le]
  rw [hθ, heckePow_rotation hq.le, abs_mul, abs_of_pos hsk, exp_neg, hexp]
  rw [div_le_iff₀ (lt_of_lt_of_le hqk hvac)]
  calc √q ^ k * |su2Char k θ| ≤ √q ^ k * (k + 1) := by
        exact mul_le_mul_of_nonneg_left (abs_su2Char_le k θ) hsk.le
    _ = (k + 1) * (√q ^ k)⁻¹ * q ^ k := by
        rw [hqsq]; field_simp
    _ ≤ (k + 1) * (√q ^ k)⁻¹ * heckePow q (q + 1) k := by
        apply mul_le_mul_of_nonneg_left hvac
        positivity

/-! ## The speed limit across dimensions

Rapidities add; velocities compose by the relativistic law and never reach light. Up the shtuka family each eight
dimensions add the rapidity `4 log p` (`RH.ShtukaFamily`'s compression `R_{n+8} = R_n ⊗ ε⁴ ⊕ …`): the photon's outer
pair of horizons in dimension `m + 2` sits at `1` and `p^m`.
-/

/-- **Rapidities add**: `η(qr) = η(q) + η(r)`. -/
theorem rapidity_mul {q r : ℝ} (hq : 0 < q) (hr : 0 < r) : rapidity (q * r) = rapidity q + rapidity r := by
  unfold rapidity; rw [log_mul hq.ne' hr.ne']; ring

theorem rapidity_pow (p : ℝ) (m : ℕ) : rapidity (p ^ m) = m * rapidity p := by
  unfold rapidity; rw [log_pow]; ring

/-- **Going up eight dimensions is a boost of rapidity `4 log p`**: the photon's outer pair moves from `p^m` to
`p^{m+8}`, the `ε⁴` of gravity compression. -/
theorem rapidity_up_eight (p : ℝ) (m : ℕ) : rapidity (p ^ (m + 8)) = rapidity (p ^ m) + 4 * Real.log p := by
  rw [rapidity_pow, rapidity_pow]; unfold rapidity; push_cast; ring

/-- **Relativistic velocity addition**: `tanh(a + b) = (tanh a + tanh b)/(1 + tanh a tanh b)`. -/
theorem tanh_add_eq (a b : ℝ) : tanh (a + b) = (tanh a + tanh b) / (1 + tanh a * tanh b) := by
  have ha := cosh_pos a
  have hb := cosh_pos b
  have hab : cosh a * cosh b + sinh a * sinh b ≠ 0 := by rw [← cosh_add]; exact (cosh_pos _).ne'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  have hden : 1 + sinh a / cosh a * (sinh b / cosh b) = (cosh a * cosh b + sinh a * sinh b) / (cosh a * cosh b) := by
    field_simp
  rw [hden, div_div_eq_mul_div]
  field_simp

/-- The boost of eight dimensions has velocity `(p⁸ − 1)/(p⁸ + 1)`. -/
theorem tanh_four_log {p : ℝ} (hp : 0 < p) : tanh (4 * Real.log p) = (p ^ 8 - 1) / (p ^ 8 + 1) := by
  have h : 4 * Real.log p = rapidity (p ^ 8) := by rw [rapidity_pow]; unfold rapidity; push_cast; ring
  rw [h, tanh_rapidity (pow_pos hp 8)]

/-- **Velocities compose up the dimensions**: dimension `m + 10` moves at the relativistic sum of dimension `m + 2` and the
eight-dimension boost. -/
theorem velocity_up_eight (p : ℝ) (m : ℕ) :
    tanh (rapidity (p ^ (m + 8))) =
      (tanh (rapidity (p ^ m)) + tanh (4 * Real.log p)) /
        (1 + tanh (rapidity (p ^ m)) * tanh (4 * Real.log p)) := by
  rw [rapidity_up_eight, tanh_add_eq]

/-- **Nothing reaches light**: every rapidity has velocity strictly between `−1` and `1`. -/
theorem velocity_lt_light (q : ℝ) : |tanh (rapidity q)| < 1 :=
  abs_lt.2 ⟨neg_one_lt_tanh _, tanh_lt_one _⟩

/-- **The time dilation is at most `2/√q`.** -/
theorem time_dilation_le {q : ℝ} (hq : 0 < q) : 1 / cosh (rapidity q) ≤ 2 / √q := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have hss : √q * √q = q := mul_self_sqrt hq.le
  rw [cosh_rapidity hq, one_div_div, div_le_div_iff₀ (by linarith) hs]
  nlinarith [hss]

/-- **Up the dimensions the velocity tends to light** (`p > 1`). -/
theorem velocity_tendsto_light {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto (fun m : ℕ => tanh (rapidity (p ^ m))) Filter.atTop (nhds 1) := by
  have hpos : ∀ m : ℕ, 0 < p ^ m := fun m => pow_pos (by linarith) m
  have heq : (fun m : ℕ => tanh (rapidity (p ^ m))) = fun m => 1 - 2 / (p ^ m + 1) := by
    funext m
    rw [tanh_rapidity (hpos m)]
    have : p ^ m + 1 ≠ 0 := by linarith [hpos m]
    field_simp
    ring
  rw [heq]
  have h1 : Filter.Tendsto (fun m : ℕ => p ^ m + 1) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hp).atTop_add tendsto_const_nhds
  have h2 : Filter.Tendsto (fun m : ℕ => 2 / (p ^ m + 1)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds h1
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2

/-- **Up the dimensions the time dilation tends to zero** (`p > 1`). -/
theorem time_dilation_tendsto_zero {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto (fun m : ℕ => 1 / cosh (rapidity (p ^ m))) Filter.atTop (nhds 0) := by
  have hpos : ∀ m : ℕ, 0 < p ^ m := fun m => pow_pos (by linarith) m
  have heq : (fun m : ℕ => 1 / cosh (rapidity (p ^ m))) = fun m => 2 * √(p ^ m) / (p ^ m + 1) := by
    funext m; rw [cosh_rapidity (hpos m), one_div_div]
  rw [heq]
  have hup : Filter.Tendsto (fun m : ℕ => p ^ m) Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hp
  have hsq : Filter.Tendsto (fun m : ℕ => 2 / √(p ^ m)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_sqrt_atTop.comp hup)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq (fun m => ?_) (fun m => ?_)
  · have : 0 < √(p ^ m) := sqrt_pos.2 (hpos m)
    have : 0 < p ^ m + 1 := by linarith [hpos m]
    positivity
  · have h := time_dilation_le (hpos m)
    rwa [cosh_rapidity (hpos m), one_div_div] at h

/-- At `p = 2`, the photon's outer pair in rank 8 (`2⁶`) moves at `63/65`. -/
theorem velocity_rank8 : tanh (rapidity ((2 : ℝ) ^ 6)) = 63 / 65 := by
  rw [tanh_rapidity (by norm_num)]; norm_num

/-- In rank 16 (`2¹⁴`) at `16383/16385`. -/
theorem velocity_rank16 : tanh (rapidity ((2 : ℝ) ^ 14)) = 16383 / 16385 := by
  rw [tanh_rapidity (by norm_num)]; norm_num

/-- `Δ`'s boost (`q = 2¹¹`) at `2047/2049`. -/
theorem velocity_delta : tanh (rapidity ((2 : ℝ) ^ 11)) = 2047 / 2049 := by
  rw [tanh_rapidity (by norm_num)]; norm_num

end RH.BoostRotation
