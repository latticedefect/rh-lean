import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The level-`p` correction to the archimedean phase (W1, 2026-09-02)

Thesis W1 run (`thesis_final/16_riemann_hypothesis/proof.md` l.26806-26845 and
`notes/W1_archimedean_witness_2026-09-02.md`), graded there "theorem-grade, Lean-able as an algebraic
lemma about `Γ₀(p)`'s scattering matrix, RH-free".

For a prime (here: any real) `p ≥ 2` and real `r`, with `θ = r·log p`, the Fricke-split Eisenstein
scattering channels of `Γ₀(p)` on `Re s = ½` have
`D(r) = p² − 2p·cos(2θ) + 1  (= |N_±|² = |Den|², unitarity)` and phase derivatives
`δ_p^±(r) = (log p)/(2π·D(r)) · [ ±2√p(p−1)·cos θ − 2p(p − cos 2θ) ]`.

W1's claim: `δ_p^±(r) → −(log p)/π` uniformly in `r`, with residual `O(log p/√p)` (measured
`max |δ + log p/π| / (3 log p/(π√p)) = 0.37 → 0.34` over `p = 101 … 2003`).

The derivation of `δ_p^±` from `Γ₀(p)`'s Eisenstein scattering matrix is in the thesis note and is
taken here as the *definition* (`Dscat`, `delta`). What is proved here is the elementary algebra:
`|δ_p^± + (log p)/π| ≤ 3 log p/(π√p)` for all `r` and `p ≥ 4`.
In words: the level-`p` correction to the archimedean phase is its own conductor divergence
`−(log p)/π`, up to `3 log p/(π√p)`. The sum channel `δ⁺+δ⁻` has the faster `O(log p/p)` residual and
the difference channel `δ⁺−δ⁻` is `O(log p/√p)`.
-/

open Real Filter Topology

namespace BrandtBridge.Bridge.ScatteringChannel

/-- `D(r) = p² − 2p cos(2 r log p) + 1`. -/
noncomputable def Dscat (p r : ℝ) : ℝ := p^2 - 2*p*Real.cos (2*(r*Real.log p)) + 1

/-- `δ_p^±(r)`, with `sgn = ±1`. -/
noncomputable def delta (p r : ℝ) (sgn : ℝ) : ℝ :=
  Real.log p / (2*π*Dscat p r) *
    (sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p) - 2*p*(p - Real.cos (2*(r*Real.log p))))

theorem Dscat_ge (p r : ℝ) (hp : 1 ≤ p) : (p-1)^2 ≤ Dscat p r := by
  unfold Dscat
  have h := Real.cos_le_one (2*(r*Real.log p))
  nlinarith

theorem Dscat_pos (p r : ℝ) (hp : 1 < p) : 0 < Dscat p r := by
  have h := Dscat_ge p r hp.le
  have : 0 < (p-1)^2 := by have : 0 < p - 1 := by linarith
                           positivity
  linarith

theorem delta_add_eq (p r sgn : ℝ) (hp : 1 < p) :
    delta p r sgn + Real.log p / π =
      Real.log p / (2*π*Dscat p r) *
        (sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)
          - 2*p*Real.cos (2*(r*Real.log p)) + 2) := by
  have hD := Dscat_pos p r hp
  have hD' : Dscat p r = p^2 - 2*p*Real.cos (2*(r*Real.log p)) + 1 := rfl
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold delta
  field_simp
  rw [hD']
  ring_nf

/-- Elementary key inequality for `p ≥ 4`. -/
theorem key_ineq (p : ℝ) (hp : 4 ≤ p) :
    Real.sqrt p * (2*Real.sqrt p*(p-1) + 2*p + 2) ≤ 6*(p-1)^2 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hs2 : 2 ≤ Real.sqrt p := by
    rw [show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hp
  set s := Real.sqrt p
  rw [← hs]
  nlinarith [mul_nonneg (sub_nonneg.2 hs2) (sub_nonneg.2 hs2), sq_nonneg s,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hs2) (sub_nonneg.2 hs2)) (sq_nonneg s),
    mul_nonneg (sub_nonneg.2 hs2) (sq_nonneg s)]

theorem delta_residual_le (p r sgn : ℝ) (hp : 4 ≤ p) (hsgn : |sgn| = 1) :
    |delta p r sgn + Real.log p / π| ≤ 3 * Real.log p / (π * Real.sqrt p) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p - 1 := by linarith
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have hpi : 0 < π := Real.pi_pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  have hD := Dscat_pos p r hp1
  have hDge := Dscat_ge p r hp1.le
  rw [delta_add_eq p r sgn hp1]
  set B := sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)
          - 2*p*Real.cos (2*(r*Real.log p)) + 2 with hB
  have hBb : |B| ≤ 2*Real.sqrt p*(p-1) + 2*p + 2 := by
    have h1 : |sgn*2*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)| ≤ 2*Real.sqrt p*(p-1) := by
      rw [abs_mul, show sgn*2*Real.sqrt p*(p-1) = sgn*(2*Real.sqrt p*(p-1)) by ring, abs_mul, hsgn,
        abs_of_nonneg (by positivity : 0 ≤ 2*Real.sqrt p*(p-1))]
      have := Real.abs_cos_le_one (r*Real.log p)
      nlinarith [(by positivity : 0 ≤ 2*Real.sqrt p*(p-1))]
    have h2 : |2*p*Real.cos (2*(r*Real.log p))| ≤ 2*p := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2*p)]
      have := Real.abs_cos_le_one (2*(r*Real.log p))
      nlinarith
    have := abs_le.1 h1
    have := abs_le.1 h2
    rw [abs_le]; constructor <;> nlinarith [abs_le.1 h1, abs_le.1 h2]
  have hK : 0 ≤ Real.log p / (2*π*Dscat p r) := by positivity
  rw [abs_mul, abs_of_nonneg hK]
  have hK2 : Real.log p / (2*π*Dscat p r) ≤ Real.log p / (2*π*(p-1)^2) :=
    div_le_div_of_nonneg_left hL (by positivity) (by nlinarith)
  have hBn : 0 ≤ 2*Real.sqrt p*(p-1) + 2*p + 2 := by positivity
  calc Real.log p / (2*π*Dscat p r) * |B|
      ≤ Real.log p / (2*π*(p-1)^2) * (2*Real.sqrt p*(p-1) + 2*p + 2) :=
        mul_le_mul hK2 hBb (abs_nonneg _) (by positivity)
    _ ≤ 3 * Real.log p / (π * Real.sqrt p) := by
        have key := key_ineq p hp
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left key (mul_nonneg hL hpi.le)
        nlinarith

theorem delta_tendsto (r sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun p : ℝ => delta p r sgn + Real.log p / π) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ => Real.log p / Real.sqrt p) atTop (𝓝 0) := by
    have := isLittleO_log_rpow_atTop (r := (1/2 : ℝ)) (by norm_num)
    have h2 := this.tendsto_div_nhds_zero
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.sqrt_eq_rpow]
  have h3 : Tendsto (fun p : ℝ => 3 * (Real.log p / Real.sqrt p) / π) atTop (𝓝 0) := by
    simpa using (h1.const_mul 3).div_const π
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop 4] with p hp
  rw [Real.norm_eq_abs]
  refine (delta_residual_le p r sgn hp hsgn).trans (le_of_eq ?_)
  field_simp

/-- Sum channel. -/
theorem delta_sum (p r : ℝ) (hp : 1 < p) :
    delta p r 1 + delta p r (-1) =
      -2*Real.log p*p*(p - Real.cos (2*(r*Real.log p)))/(π*Dscat p r) := by
  have hD := Dscat_pos p r hp
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold delta
  field_simp
  ring

theorem delta_sum_residual_le (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 + delta p r (-1) + 2*Real.log p/π| ≤ 2*Real.log p*(p+1)/(π*(p-1)^2) := by
  have hp0 : 0 < p - 1 := by linarith
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp.le
  have hpi : 0 < π := Real.pi_pos
  have hD := Dscat_pos p r hp
  have hDge := Dscat_ge p r hp.le
  have hD' : Dscat p r = p^2 - 2*p*Real.cos (2*(r*Real.log p)) + 1 := rfl
  have e : delta p r 1 + delta p r (-1) + 2*Real.log p/π =
      Real.log p / (π*Dscat p r) * (2 - 2*p*Real.cos (2*(r*Real.log p))) := by
    rw [delta_sum p r hp]
    field_simp
    rw [hD']
    ring_nf
  rw [e]
  have hK : 0 ≤ Real.log p / (π*Dscat p r) := by positivity
  rw [abs_mul, abs_of_nonneg hK]
  have hc := Real.abs_cos_le_one (2*(r*Real.log p))
  have hb : |2 - 2*p*Real.cos (2*(r*Real.log p))| ≤ 2*(p+1) := by
    rw [abs_le]
    have := abs_le.1 hc
    constructor <;> nlinarith [this.1, this.2]
  have hK2 : Real.log p / (π*Dscat p r) ≤ Real.log p / (π*(p-1)^2) :=
    div_le_div_of_nonneg_left hL (by positivity) (by nlinarith)
  calc _ ≤ Real.log p / (π*(p-1)^2) * (2*(p+1)) :=
        mul_le_mul hK2 hb (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

/-- Difference channel. -/
theorem delta_diff (p r : ℝ) (hp : 1 < p) :
    delta p r 1 - delta p r (-1) =
      2*Real.log p*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)/(π*Dscat p r) := by
  have hD := Dscat_pos p r hp
  have hpi : π ≠ 0 := Real.pi_ne_zero
  unfold delta
  field_simp
  ring

theorem delta_diff_le (p r : ℝ) (hp : 1 < p) :
    |delta p r 1 - delta p r (-1)| ≤ 2*Real.log p*Real.sqrt p/(π*(p-1)) := by
  have hp0 : 0 < p - 1 := by linarith
  have hL : 0 ≤ Real.log p := Real.log_nonneg hp.le
  have hpi : 0 < π := Real.pi_pos
  have hD := Dscat_pos p r hp
  have hDge := Dscat_ge p r hp.le
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 (by linarith)
  rw [delta_diff p r hp]
  have hK : 0 ≤ 2*Real.log p*Real.sqrt p*(p-1)/(π*Dscat p r) := by positivity
  have e : 2*Real.log p*Real.sqrt p*(p-1)*Real.cos (r*Real.log p)/(π*Dscat p r)
      = 2*Real.log p*Real.sqrt p*(p-1)/(π*Dscat p r) * Real.cos (r*Real.log p) := by ring
  rw [e, abs_mul, abs_of_nonneg hK]
  have hc := Real.abs_cos_le_one (r*Real.log p)
  have hK2 : 2*Real.log p*Real.sqrt p*(p-1)/(π*Dscat p r)
      ≤ 2*Real.log p*Real.sqrt p*(p-1)/(π*(p-1)^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  calc _ ≤ 2*Real.log p*Real.sqrt p*(p-1)/(π*(p-1)^2) * 1 :=
        mul_le_mul hK2 hc (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

#print axioms Dscat_ge
#print axioms Dscat_pos
#print axioms delta_add_eq
#print axioms key_ineq
#print axioms delta_residual_le
#print axioms delta_tendsto
#print axioms delta_sum
#print axioms delta_sum_residual_le
#print axioms delta_diff
#print axioms delta_diff_le

end BrandtBridge.Bridge.ScatteringChannel
