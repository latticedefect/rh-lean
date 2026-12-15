-- MOVED from intake/raw/plans_2026-11-20/alpo_formalism/ChebyshevAverage.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.AlpoFormalism.GzbarQuadrature
import Theorems.Thm_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo

/-!
# ChebyshevAverage — the Chebyshev-weighted average of `Gz`, its midpoint rule, and its one-sided doors

The `m` nodes `chebNode m j = sin²((2j+1)π/(4m)) = (1 − cos φ_j)/2` sit at the midpoints `φ_j = (2j+1)π/(2m)` of
`[0, π]`; the swap `j ↦ m − 1 − j` (`Fin.rev`) is an involution sending each node `v` to `1 − v`, so the nodes have
mean `1/2`, as `sin²(φ/2)` has on `[0, π]` and as the semicircle weight `(2/π) sin²θ dθ` has mass `1/2` on `[0, π/2]`.
* `chebAverage m x f = (1/m) Σ_j v_j f(x/v_j)` and `Gcheb x = (1/π) ∫₀^π sin²(φ/2) Gz(x/sin²(φ/2)) dφ`; the midpoint
  rule gives `|chebAverage m x f − (1/π)∫…| ≤ 20 K x^{1+δ} m^{2δ}(1 + log m)/m` for `f` of size `K y^{1+δ}` and local
  Lipschitz constant `K max(y, y′)^δ` (`cheb_approx_gen`); for `Gz` (`δ = 0`, `K = 24`) the bound is
  `480 x (1 + log m)/m` (`cheb_weight_approx`).
* The transform of the average reads `f` at `x/v ≥ x`, so it is the transform of `f` times
  `W(s) = (1/π) ∫₀^π (sin²(φ/2))^{1−s} dφ = Γ(3/2 − s) Γ(1/2)/(π Γ(2 − s))` (a Beta integral), minus a correction
  `∫₀¹ x^{−s−1} (…) dx` from the samples with `x ≤ 1 < x/v`; both converge only for `Re s < 3/2`, and the relation
  holds on the strip `5/4 < Re s < 21/16` (`tailMellin_ra`). `W` is holomorphic and zero-free on `Re s < 3/2`.
* Landau's lemma is applied on a strip (`nonneg_mellin_integrable_of_strip`): a one-sided bound
  `σ Gcheb(x) ≤ C x^e` gives `ζ(s) ≠ 0` for `Re s > e` (`zeta_ne_zero_of_Gcheb_bound`), and the same from a bound on
  `chebAverage m x Gz` at some `m ≥ x^{1−θ−ε}` (`zeta_ne_zero_of_chebAverage`, `riemannHypothesis_of_chebAverage`).
These are the statements `chebNode`, `chebyshevWeightedAverage`, `Gcheb`, `ZetaLandauCheb(Eps)`,
`ChebyshevWeightApproximation`, `ZetaNonvanishingChebyshevWeights` of the alpo.ge tree's
`Formalism/ZetaNonvanishingChebyshevWeights.lean` on our objects.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GzCheb

open MeasureTheory Set Filter Topology Finset Real
open RH.GzDoor RH.GzBar

/-- The node `sin²((2(j+1) − 1)π/(4m))`. On the proof path it is the point `x/v_j` the average samples `Gz` at. -/
def chebNode (m : ℕ) (j : Fin m) : ℝ := Real.sin ((2 * ((j : ℕ) + 1 : ℝ) - 1) * π / (4 * m)) ^ 2

/-- The Chebyshev-weighted average `(1/m) Σ_j v_j f(x/v_j)`, `v_j = chebNode m j`. On the proof path it is the finite
quadrature whose one-sided bound the door reads. -/
def chebAverage (m : ℕ) (x : ℝ) (f : ℝ → ℝ) : ℝ :=
  wavg (fun j : Fin m => x / chebNode m j) (fun _ => (1 : ℝ) / m) x f

/-- `Gcheb x = (1/π) ∫₀^π sin²(φ/2) Gz(x / sin²(φ/2)) dφ`. On the proof path it is the integral average the
finite average approximates. -/
def Gcheb (x : ℝ) : ℝ := (1 / π) * ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * Gz (x / Real.sin (φ / 2) ^ 2)

/-- The midpoint `φ_j = (2j+1)π/(2m)` of the `j`-th of `m` equal cells of `[0, π]`. -/
def chebAngle (m : ℕ) (j : Fin m) : ℝ := (2 * (j : ℕ) + 1) * π / (2 * m)

/-- `chebNode m j = (1 − cos φ_j)/2`. -/
theorem chebNode_eq (m : ℕ) (j : Fin m) : chebNode m j = (1 - Real.cos (chebAngle m j)) / 2 := by
  unfold chebNode chebAngle
  rw [Real.sin_sq_eq_half_sub]
  have : 2 * ((2 * ((j : ℕ) + 1 : ℝ) - 1) * π / (4 * m)) = (2 * (j : ℕ) + 1) * π / (2 * m) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have : (m : ℝ) ≠ 0 := by positivity
      field_simp; ring
  rw [this]; ring

theorem chebAngle_rev {m : ℕ} (j : Fin m) : chebAngle m (Fin.rev j) = π - chebAngle m j := by
  unfold chebAngle
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.2
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Fin.val_rev]
  have hj : (j : ℕ) + 1 ≤ m := j.2
  rw [Nat.cast_sub hj]
  push_cast
  field_simp
  ring

/-- The swap `j ↦ m − 1 − j` sends a node `v` to `1 − v`. -/
theorem chebNode_rev {m : ℕ} (j : Fin m) : chebNode m (Fin.rev j) = 1 - chebNode m j := by
  rw [chebNode_eq, chebNode_eq, chebAngle_rev, Real.cos_pi_sub]; ring

/-- The swap `j ↦ m − 1 − j` is an involution. -/
theorem rev_involutive (m : ℕ) : Function.Involutive (Fin.rev : Fin m → Fin m) := Fin.rev_rev

/-- The nodes have mean `1/2`: the swap pairs `v` with `1 − v`. On the proof path it is why the average weighs `Gz`
with total mass `1/2`, as the integral average does. -/
theorem chebNode_mean {m : ℕ} (hm : 0 < m) : (1 / (m : ℝ)) * ∑ j, chebNode m j = 1 / 2 := by
  have h1 : ∑ j, chebNode m j = ∑ j, chebNode m (Fin.rev j) :=
    (Fintype.sum_equiv Fin.revPerm _ _ (fun j => rfl)).symm
  have h2 : ∑ j, chebNode m j + ∑ j, chebNode m (Fin.rev j) = m := by
    rw [← Finset.sum_add_distrib]
    simp only [chebNode_rev, add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [← h1] at h2
  field_simp
  linarith

theorem integral_sin_half_sq : ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 = π / 2 := by
  have := intervalIntegral.integral_comp_div (a := 0) (b := π) (fun t => Real.sin t ^ 2) (two_ne_zero' ℝ)
  rw [this, integral_sin_sq]
  simp
  ring

/-- `(1/π) ∫₀^π sin²(φ/2) dφ = 1/2`. -/
theorem sin_half_sq_mean : (1 / π) * ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 = 1 / 2 := by
  rw [integral_sin_half_sq]; field_simp

/-- The semicircle weight `(2/π) sin²θ` on `[0, π/2]` has mass `1/2`. -/
theorem semicircle_mass : (2 / π) * ∫ t in (0 : ℝ)..π / 2, Real.sin t ^ 2 = 1 / 2 := by
  rw [integral_sin_sq]; simp; field_simp

/-- The half-angle form `Gcheb x = (2/π) ∫₀^{π/2} sin²θ Gz(x/sin²θ) dθ`: the average is `Gz` read against the
semicircle weight on half its range. -/
theorem Gcheb_half_angle (x : ℝ) :
    Gcheb x = (2 / π) * ∫ t in (0 : ℝ)..π / 2, Real.sin t ^ 2 * Gz (x / Real.sin t ^ 2) := by
  unfold Gcheb
  have := intervalIntegral.integral_comp_div (a := 0) (b := π)
    (fun t => Real.sin t ^ 2 * Gz (x / Real.sin t ^ 2)) (two_ne_zero' ℝ)
  rw [this, zero_div, smul_eq_mul]
  ring


/-! ## The midpoint rule for the average -/

/-- The average `(1/π) ∫₀^π sin²(φ/2) f(x / sin²(φ/2)) dφ` of any `f`. -/
def chebInt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / π) * ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2)

theorem Gcheb_eq_chebInt : Gcheb = chebInt Gz := rfl

/-- A sample `v f(x/v)` against another, through a common lower bound `μ` of the two nodes. -/
theorem node_pair_bound (f : ℝ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h1 : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (1 + δ))
    (h2 : ∀ y y', 1 ≤ y → 1 ≤ y' → |f y - f y'| ≤ K * (max y y') ^ δ * |y - y'|)
    {x v w μ : ℝ} (hx : 1 ≤ x) (hv0 : 0 < v) (hv1 : v ≤ 1) (hw0 : 0 < w) (hw1 : w ≤ 1) (hμ : 0 < μ)
    (hμv : μ ≤ v) (hμw : μ ≤ w) :
    |w * f (x / w) - v * f (x / v)| ≤ 2 * K * (x / μ) ^ δ * x * |v - w| / w := by
  have hx0 : 0 < x := by linarith
  have hy : 1 ≤ x / w := by rw [le_div_iff₀ hw0]; linarith
  have hy' : 1 ≤ x / v := by rw [le_div_iff₀ hv0]; linarith
  have hyμ : x / w ≤ x / μ := div_le_div_of_nonneg_left hx0.le hμ hμw
  have hy'μ : x / v ≤ x / μ := div_le_div_of_nonneg_left hx0.le hμ hμv
  have hP : (x / w) ^ δ ≤ (x / μ) ^ δ := Real.rpow_le_rpow (by positivity) hyμ hδ
  have hM : (max (x / w) (x / v)) ^ δ ≤ (x / μ) ^ δ :=
    Real.rpow_le_rpow (by positivity) (max_le hyμ hy'μ) hδ
  have hQ0 : 0 ≤ (x / μ) ^ δ := by positivity
  have e : w * f (x / w) - v * f (x / v) = (w - v) * f (x / w) + v * (f (x / w) - f (x / v)) := by ring
  have hA : |(w - v) * f (x / w)| ≤ K * (x / μ) ^ δ * x * |v - w| / w := by
    rw [abs_mul, abs_sub_comm]
    have h := h1 (x / w) hy
    rw [Real.rpow_add (by positivity), Real.rpow_one] at h
    calc |v - w| * |f (x / w)| ≤ |v - w| * (K * ((x / w) * (x / w) ^ δ)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ |v - w| * (K * ((x / w) * (x / μ) ^ δ)) := by gcongr
      _ = K * (x / μ) ^ δ * x * |v - w| / w := by field_simp
  have hB : |v * (f (x / w) - f (x / v))| ≤ K * (x / μ) ^ δ * x * |v - w| / w := by
    rw [abs_mul, abs_of_pos hv0]
    have h := h2 (x / w) (x / v) hy hy'
    have hd : |x / w - x / v| = x * |v - w| / (v * w) := by
      rw [div_sub_div _ _ hw0.ne' hv0.ne', abs_div, abs_of_pos (mul_pos hw0 hv0),
        show x * v - w * x = x * (v - w) by ring, abs_mul, abs_of_pos hx0, mul_comm w v]
    rw [hd] at h
    calc v * |f (x / w) - f (x / v)| ≤ v * (K * (max (x / w) (x / v)) ^ δ * (x * |v - w| / (v * w))) :=
          mul_le_mul_of_nonneg_left h hv0.le
      _ ≤ v * (K * (x / μ) ^ δ * (x * |v - w| / (v * w))) := by gcongr
      _ = K * (x / μ) ^ δ * x * |v - w| / w := by field_simp
  rw [e]
  calc _ ≤ |(w - v) * f (x / w)| + |v * (f (x / w) - f (x / v))| := abs_add_le _ _
    _ ≤ _ := by
        have e2 : 2 * K * (x / μ) ^ δ * x * |v - w| / w
            = K * (x / μ) ^ δ * x * |v - w| / w + K * (x / μ) ^ δ * x * |v - w| / w := by ring
        rw [e2]; exact add_le_add hA hB

/-- `(φ/π)² ≤ sin²(φ/2)` on `[0, π]`. -/
theorem sq_div_pi_le {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π) : (φ / π) ^ 2 ≤ Real.sin (φ / 2) ^ 2 := by
  have h := Real.mul_le_sin (x := φ / 2) (by linarith) (by linarith)
  have : 2 / π * (φ / 2) = φ / π := by field_simp
  rw [this] at h
  exact pow_le_pow_left₀ (by positivity) h 2

theorem sin_half_pos {φ : ℝ} (h0 : 0 < φ) (h1 : φ ≤ π) : 0 < Real.sin (φ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

theorem sin_half_sq_pos {φ : ℝ} (h0 : 0 < φ) (h1 : φ ≤ π) : 0 < Real.sin (φ / 2) ^ 2 :=
  pow_pos (sin_half_pos h0 h1) 2

theorem sin_half_sq_le_one (φ : ℝ) : Real.sin (φ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _

/-- The size of a sample: `|v f(x/v)| ≤ K x^{1+δ} π^{2δ} φ^{−2δ}` on `(0, π]`. -/
theorem sample_bound (f : ℝ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h1 : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (1 + δ)) {x φ : ℝ} (hx : 1 ≤ x) (h0 : 0 < φ) (hφ : φ ≤ π) :
    |Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2)| ≤ K * x ^ (1 + δ) * π ^ (2 * δ) * φ ^ (-(2 * δ)) := by
  set v := Real.sin (φ / 2) ^ 2 with hvdef
  have hv0 : 0 < v := sin_half_sq_pos h0 hφ
  have hv1 : v ≤ 1 := sin_half_sq_le_one φ
  have hx0 : 0 < x := by linarith
  have hy : 1 ≤ x / v := by rw [le_div_iff₀ hv0]; linarith
  have hb := h1 (x / v) hy
  rw [abs_mul, abs_of_pos hv0]
  have e : v * (K * (x / v) ^ (1 + δ)) = K * x ^ (1 + δ) * v ^ (-δ) := by
    rw [Real.div_rpow hx0.le hv0.le, Real.rpow_neg hv0.le, Real.rpow_add hv0, Real.rpow_one]
    field_simp
  have hlow : (φ / π) ^ 2 ≤ v := sq_div_pi_le h0.le hφ
  have hv' : v ^ (-δ) ≤ ((φ / π) ^ 2) ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
  have e2 : ((φ / π) ^ 2) ^ (-δ) = π ^ (2 * δ) * φ ^ (-(2 * δ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow h0.le Real.pi_pos.le]
    rw [show ((2 : ℕ) : ℝ) * -δ = -(2 * δ) by push_cast; ring, Real.rpow_neg Real.pi_pos.le]
    field_simp
  calc v * |f (x / v)| ≤ v * (K * (x / v) ^ (1 + δ)) := mul_le_mul_of_nonneg_left hb hv0.le
    _ = K * x ^ (1 + δ) * v ^ (-δ) := e
    _ ≤ K * x ^ (1 + δ) * (π ^ (2 * δ) * φ ^ (-(2 * δ))) := by rw [← e2]; gcongr
    _ = _ := by ring

/-- The sample function `φ ↦ sin²(φ/2) f(x / sin²(φ/2))` is continuous on `(0, π]`. -/
theorem continuousOn_sample (f : ℝ → ℝ) (hfc : ContinuousOn f (Ici 1)) {x : ℝ} (hx : 1 ≤ x) :
    ContinuousOn (fun φ => Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2)) (Ioc 0 π) := by
  have hc : Continuous (fun φ : ℝ => Real.sin (φ / 2) ^ 2) := by fun_prop
  refine hc.continuousOn.mul (hfc.comp (continuousOn_const.div hc.continuousOn
    (fun φ hφ => (sin_half_sq_pos hφ.1 hφ.2).ne')) (fun φ hφ => ?_))
  have hv0 := sin_half_sq_pos hφ.1 hφ.2
  show 1 ≤ x / Real.sin (φ / 2) ^ 2
  rw [le_div_iff₀ hv0]; linarith [sin_half_sq_le_one φ]

/-- The sample function is integrable on `(0, π]`. -/
theorem integrableOn_sample (f : ℝ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hfc : ContinuousOn f (Ici 1)) (h1 : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (1 + δ)) {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun φ => Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2)) (Ioc 0 π) := by
  have hG : IntegrableOn (fun φ : ℝ => K * x ^ (1 + δ) * π ^ (2 * δ) * φ ^ (-(2 * δ))) (Ioc 0 π) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π) (r := -(2 * δ)) (by linarith)).const_mul
      (K * x ^ (1 + δ) * π ^ (2 * δ))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).1 this
  refine hG.mono' ((continuousOn_sample f hfc hx).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun φ hφ => ?_)
  rw [Real.norm_eq_abs]
  exact sample_bound f hK hδ h1 hx hφ.1 hφ.2

/-- **An interior cell of the midpoint rule.** For `1 ≤ j < m` and `φ` in the `j`-th cell `(jπ/m, (j+1)π/m]`, the
sample at `φ` is within `(3π²/2) K x^{1+δ} m^{2δ}/(2j+1)` of the sample at the cell's midpoint. -/
theorem interior_cell_bound (f : ℝ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h1 : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (1 + δ))
    (h2 : ∀ y y', 1 ≤ y → 1 ≤ y' → |f y - f y'| ≤ K * (max y y') ^ δ * |y - y'|)
    {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) {x φ : ℝ} (hx : 1 ≤ x)
    (hφ : φ ∈ Ioc ((j : ℝ) * π / m) (((j : ℝ) + 1) * π / m)) :
    |Real.sin ((2 * j + 1) * π / (2 * m) / 2) ^ 2 * f (x / Real.sin ((2 * j + 1) * π / (2 * m) / 2) ^ 2)
      - Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2)|
      ≤ 3 * π ^ 2 / 2 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / (2 * j + 1) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hjm)
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjm' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
  have hx0 : 0 < x := by linarith
  have hpi := Real.pi_pos
  set b := (2 * j + 1) * π / (2 * m) / 2 with hb
  set a := φ / 2 with ha
  obtain ⟨hφ1, hφ2⟩ := hφ
  have hb' : b = (2 * j + 1) * π / (4 * m) := by rw [hb]; field_simp; ring
  have hab1 : b - π / (4 * m) < a := by
    rw [hb', ha]
    have : (j : ℝ) * π / m < φ := hφ1
    have e : (2 * j + 1) * π / (4 * m) - π / (4 * m) = (j : ℝ) * π / m / 2 := by field_simp; ring
    rw [e]; linarith
  have hab2 : a ≤ b + π / (4 * m) := by
    rw [hb', ha]
    have : φ ≤ ((j : ℝ) + 1) * π / m := hφ2
    have e : (2 * j + 1) * π / (4 * m) + π / (4 * m) = ((j : ℝ) + 1) * π / m / 2 := by field_simp; ring
    rw [e]; linarith
  have hq0 : 0 < π / (4 * m) := by positivity
  have hb_ge : π / (4 * m) ≤ b := by
    rw [hb']; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  have hb_le : b ≤ π / 2 := by
    rw [hb', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have ha0 : 0 < a := by linarith
  have ha_le : a ≤ π / 2 := by
    have : ((j : ℝ) + 1) * π / m ≤ π := by rw [div_le_iff₀ hm]; nlinarith
    rw [ha]; linarith
  have hφ0 : 0 < φ := by rw [ha] at ha0; linarith
  have hφπ : φ ≤ π := by rw [ha] at ha_le; linarith
  set v := Real.sin a ^ 2 with hv
  set w := Real.sin b ^ 2 with hw
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hsb := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < b) (by linarith)
  have hv0 : 0 < v := pow_pos hsa 2
  have hw0 : 0 < w := pow_pos hsb 2
  have hv1 : v ≤ 1 := Real.sin_sq_le_one _
  have hw1 : w ≤ 1 := Real.sin_sq_le_one _
  have hla := Real.mul_le_sin ha0.le ha_le
  have hlb := Real.mul_le_sin (by linarith : 0 ≤ b) hb_le
  have hwlow : (2 / π * b) ^ 2 ≤ w := pow_le_pow_left₀ (by positivity) hlb 2
  set μ : ℝ := (1 / (m : ℝ)) ^ 2 with hμ
  have hμ0 : 0 < μ := by positivity
  have h1m : 1 / (m : ℝ) ≤ 2 / π * a := by
    have : 2 / π * a = φ / π := by rw [ha]; field_simp
    rw [this, div_le_div_iff₀ hm hpi]
    have : (j : ℝ) * π / m * m = j * π := by field_simp
    have h3 : (j : ℝ) * π < φ * m := by
      have h5 := mul_lt_mul_of_pos_right hφ1 hm; linarith
    nlinarith
  have h1m' : 1 / (m : ℝ) ≤ 2 / π * b := by
    rw [hb', show 2 / π * ((2 * j + 1) * π / (4 * m)) = (2 * j + 1) / (2 * m) by field_simp; ring,
      div_le_div_iff₀ hm (by positivity)]
    nlinarith
  have hμv : μ ≤ v := (pow_le_pow_left₀ (by positivity) h1m 2).trans (pow_le_pow_left₀ (by positivity) hla 2)
  have hμw : μ ≤ w := (pow_le_pow_left₀ (by positivity) h1m' 2).trans hwlow
  have hP := node_pair_bound f hK hδ h1 h2 hx hv0 hv1 hw0 hw1 hμ0 hμv hμw
  -- the ratio
  have hdiff : |v - w| ≤ 3 * b * (π / (4 * m)) := by
    rw [hv, hw, sq_sub_sq, abs_mul]
    have h3 : |Real.sin a + Real.sin b| ≤ 3 * b := by
      rw [abs_of_pos (by linarith)]
      linarith [Real.sin_le ha0.le, Real.sin_le (by linarith : 0 ≤ b)]
    have h4 : |Real.sin a - Real.sin b| ≤ π / (4 * m) :=
      (Real.abs_sin_sub_sin_le a b).trans (abs_le.2 ⟨by linarith, by linarith⟩)
    calc |Real.sin a + Real.sin b| * |Real.sin a - Real.sin b| ≤ (3 * b) * (π / (4 * m)) :=
          mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hratio : |v - w| / w ≤ 3 * π ^ 2 / 4 / (2 * j + 1) := by
    calc |v - w| / w ≤ 3 * b * (π / (4 * m)) / (2 / π * b) ^ 2 :=
          div_le_div₀ (by positivity) hdiff (by positivity) hwlow
      _ = 3 * π ^ 2 / 4 / (2 * j + 1) := by rw [hb']; field_simp; ring
  have hxμ : (x / μ) ^ δ = x ^ δ * (m : ℝ) ^ (2 * δ) := by
    rw [hμ, show x / (1 / (m : ℝ)) ^ 2 = x * (m : ℝ) ^ 2 by field_simp, Real.mul_rpow hx0.le (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  have hxd : x ^ (1 + δ) = x * x ^ δ := by rw [Real.rpow_add hx0, Real.rpow_one]
  calc |w * f (x / w) - v * f (x / v)| ≤ 2 * K * (x / μ) ^ δ * x * |v - w| / w := hP
    _ = 2 * K * (x / μ) ^ δ * x * (|v - w| / w) := by ring
    _ ≤ 2 * K * (x / μ) ^ δ * x * (3 * π ^ 2 / 4 / (2 * j + 1)) := by gcongr
    _ = _ := by rw [hxμ, hxd]; field_simp; ring

/-- **The first cell of the midpoint rule.** On `(0, π/m]`, where `x/sin²(φ/2)` is unbounded, the midpoint sample and
the cell's integral are each of size at most `2 K x^{1+δ} m^{2δ}/m`. -/
theorem first_cell_bound (f : ℝ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (h1 : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (1 + δ)) {m : ℕ} (hm : 0 < m)
    {x : ℝ} (hx : 1 ≤ x) :
    |(1 / (m : ℝ)) * (Real.sin ((2 * (0 : ℕ) + 1) * π / (2 * m) / 2) ^ 2
        * f (x / Real.sin ((2 * (0 : ℕ) + 1) * π / (2 * m) / 2) ^ 2))
      - (1 / π) * ∫ φ in ((0 : ℕ) : ℝ) * π / m..(((0 : ℕ) : ℝ) + 1) * π / m,
          Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2)|
      ≤ 4 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hx0 : 0 < x := by linarith
  set E := K * x ^ (1 + δ) with hE
  have hE0 : 0 ≤ E := by positivity
  set g := fun φ : ℝ => Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2) with hg
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, zero_div, one_mul]
  show |1 / (m : ℝ) * g (π / (2 * m)) - 1 / π * ∫ φ in (0 : ℝ)..π / m, g φ|
    ≤ 4 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / m
  have hpm : π / m ≤ π := by rw [div_le_iff₀ hm']; nlinarith
  -- the midpoint sample
  have hs : |g (π / (2 * m))| ≤ 2 * E * (m : ℝ) ^ (2 * δ) := by
    have h := sample_bound f hK hδ h1 hx (φ := π / (2 * m)) (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    have e : π ^ (2 * δ) * (π / (2 * m)) ^ (-(2 * δ)) = (2 : ℝ) ^ (2 * δ) * (m : ℝ) ^ (2 * δ) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow hpi.le (by positivity), Real.mul_rpow (by norm_num) hm'.le]
      have : (0 : ℝ) < π ^ (2 * δ) := by positivity
      field_simp
    have h2 : (2 : ℝ) ^ (2 * δ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 * δ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc |g (π / (2 * m))| ≤ E * (π ^ (2 * δ) * (π / (2 * m)) ^ (-(2 * δ))) := by
          simp only [hg]; rw [hE]; linarith [h, show K * x ^ (1 + δ) * π ^ (2 * δ) * (π / (2 * m)) ^ (-(2 * δ))
            = K * x ^ (1 + δ) * (π ^ (2 * δ) * (π / (2 * m)) ^ (-(2 * δ))) by ring]
      _ = E * ((2 : ℝ) ^ (2 * δ) * (m : ℝ) ^ (2 * δ)) := by rw [e]
      _ ≤ E * (2 * (m : ℝ) ^ (2 * δ)) := by gcongr
      _ = 2 * E * (m : ℝ) ^ (2 * δ) := by ring
  -- the cell's integral
  have hr : -1 < -(2 * δ) := by linarith
  have hGi : IntervalIntegrable (fun φ : ℝ => E * π ^ (2 * δ) * φ ^ (-(2 * δ))) volume 0 (π / m) :=
    (intervalIntegral.intervalIntegrable_rpow' hr).const_mul _
  have hI : ‖∫ φ in (0 : ℝ)..π / m, g φ‖ ≤ ∫ φ in (0 : ℝ)..π / m, E * π ^ (2 * δ) * φ ^ (-(2 * δ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall fun φ hφ => ?_) hGi
    rw [Real.norm_eq_abs]
    have := sample_bound f hK hδ h1 hx hφ.1 (hφ.2.trans hpm)
    simp only [hg]; rw [hE]; linarith
  have hIv : ∫ φ in (0 : ℝ)..π / m, E * π ^ (2 * δ) * φ ^ (-(2 * δ))
      = E * π * (m : ℝ) ^ (2 * δ) / m / (1 - 2 * δ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr),
      Real.zero_rpow (by linarith : -(2 * δ) + 1 ≠ 0), sub_zero,
      show -(2 * δ) + 1 = 1 - 2 * δ by ring, Real.div_rpow hpi.le hm'.le, Real.rpow_sub hpi, Real.rpow_one,
      Real.rpow_sub hm', Real.rpow_one]
    have : (0 : ℝ) < π ^ (2 * δ) := by positivity
    have : (0 : ℝ) < (m : ℝ) ^ (2 * δ) := by positivity
    have : (1 : ℝ) - 2 * δ ≠ 0 := by linarith
    field_simp
  have hden : E * π * (m : ℝ) ^ (2 * δ) / m / (1 - 2 * δ) ≤ 2 * (E * π * (m : ℝ) ^ (2 * δ) / m) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ E * π * (m : ℝ) ^ (2 * δ) / m := by positivity
    nlinarith
  calc |1 / (m : ℝ) * g (π / (2 * m) ) - 1 / π * ∫ φ in (0 : ℝ)..π / m, g φ|
      ≤ |1 / (m : ℝ) * g (π / (2 * m))| + |1 / π * ∫ φ in (0 : ℝ)..π / m, g φ| := abs_sub _ _
    _ = 1 / (m : ℝ) * |g (π / (2 * m))| + 1 / π * ‖∫ φ in (0 : ℝ)..π / m, g φ‖ := by
        rw [abs_mul (1 / (m : ℝ)), abs_mul (1 / π), abs_of_pos (by positivity : (0 : ℝ) < 1 / m),
          abs_of_pos (by positivity : 0 < 1 / π),
          Real.norm_eq_abs]
    _ ≤ 1 / (m : ℝ) * (2 * E * (m : ℝ) ^ (2 * δ)) + 1 / π * (2 * (E * π * (m : ℝ) ^ (2 * δ) / m)) := by
        gcongr
        exact (hI.trans hIv.le).trans hden
    _ = 4 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / m := by rw [hE]; field_simp; ring

/-- The samples of `chebAverage` are the midpoint samples `sin²(φ_j/2) f(x/sin²(φ_j/2))`, `φ_j = (2j+1)π/(2m)`. -/
theorem chebAverage_eq_sum (f : ℝ → ℝ) {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    chebAverage m x f = ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * (Real.sin ((2 * k + 1) * π / (2 * m) / 2) ^ 2
      * f (x / Real.sin ((2 * k + 1) * π / (2 * m) / 2) ^ 2)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  unfold chebAverage wavg
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (1 / (m : ℝ)) * (Real.sin ((2 * k + 1) * π / (2 * m) / 2) ^ 2
      * f (x / Real.sin ((2 * k + 1) * π / (2 * m) / 2) ^ 2))) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (2 * (((j : ℕ) : ℝ) + 1) - 1) * π / (4 * m) = (2 * ((j : ℕ) : ℝ) + 1) * π / (2 * m) / 2 := by
    field_simp; ring
  unfold chebNode
  dsimp only
  rw [e, div_div_cancel₀ hx.ne']
  ring

/-- **The midpoint rule for the average.** If `|f y| ≤ K y^{1+δ}` and `|f y − f y′| ≤ K max(y, y′)^δ |y − y′|` for
`y, y′ ≥ 1` (`0 ≤ δ ≤ 1/4`), the `m`-node average is within `20 K x^{1+δ} m^{2δ} (1 + log m)/m` of
`(1/π) ∫₀^π sin²(φ/2) f(x/sin²(φ/2)) dφ`. On the proof path it moves a bound on the finite average to the integral
average, whose transform the Landau step reads. -/
theorem cheb_approx_gen (f : ℝ → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hfc : ContinuousOn f (Ici 1)) (h1 : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (1 + δ))
    (h2 : ∀ y y', 1 ≤ y → 1 ≤ y' → |f y - f y'| ≤ K * (max y y') ^ δ * |y - y'|)
    {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 1 ≤ x) :
    |chebAverage m x f - chebInt f x| ≤ 20 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) * (1 + Real.log m) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hx0 : 0 < x := by linarith
  set g := fun φ : ℝ => Real.sin (φ / 2) ^ 2 * f (x / Real.sin (φ / 2) ^ 2) with hg
  set a : ℕ → ℝ := fun k => (k : ℝ) * π / m with ha
  set c : ℕ → ℝ := fun k => (2 * k + 1) * π / (2 * m) with hc
  have hgi := integrableOn_sample f hK hδ hδ' hfc h1 hx
  have hak : ∀ k ≤ m, 0 ≤ a k ∧ a k ≤ π := by
    intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    refine ⟨by positivity, ?_⟩
    simp only [ha]; rw [div_le_iff₀ hm']; nlinarith
  have hstep : ∀ k, a (k + 1) - a k = π / m := by intro k; simp only [ha]; push_cast; ring
  have hint : ∀ k < m, IntervalIntegrable g volume (a k) (a (k + 1)) := by
    intro k hk
    have hle : a k ≤ a (k + 1) := by have := hstep k; have : 0 < π / m := (by positivity); linarith
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 (hgi.mono_set ?_)
    intro φ hφ
    exact ⟨lt_of_le_of_lt (hak k hk.le).1 hφ.1, hφ.2.trans (hak (k + 1) hk).2⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have h0 : a 0 = 0 := by simp [ha]
  have hmm : a m = π := by simp only [ha]; field_simp
  rw [h0, hmm] at hsum
  set e : ℕ → ℝ := fun k => (1 / (m : ℝ)) * g (c k) - (1 / π) * ∫ φ in a k..a (k + 1), g φ with he
  have hdiff : chebAverage m x f - chebInt f x = ∑ k ∈ Finset.range m, e k := by
    rw [chebAverage_eq_sum f hm hx0]
    unfold chebInt
    rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- interior cells
  have hcell : ∀ k, 1 ≤ k → k < m → |e k| ≤ 3 * π ^ 2 / 2 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / (2 * k + 1) / m := by
    intro k hk1 hkm
    have hle : a k ≤ a (k + 1) := by have := hstep k; have : 0 < π / m := (by positivity); linarith
    have hconst : (1 / (m : ℝ)) * g (c k) = (1 / π) * ∫ _ in a k..a (k + 1), g (c k) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]; field_simp
    have hek : e k = (1 / π) * ∫ φ in a k..a (k + 1), (g (c k) - g φ) := by
      simp only [he]
      rw [hconst, intervalIntegral.integral_sub intervalIntegrable_const (hint k hkm), mul_sub]
    set B := 3 * π ^ 2 / 2 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / (2 * k + 1) with hB
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (f := fun φ => g (c k) - g φ) (C := B) (fun φ hφ => by
        rw [uIoc_of_le hle] at hφ
        rw [Real.norm_eq_abs]
        have hφ' : φ ∈ Ioc ((k : ℝ) * π / m) (((k : ℝ) + 1) * π / m) := by
          refine ⟨hφ.1, ?_⟩
          have := hφ.2; simp only [ha] at this; push_cast at this; exact this
        exact interior_cell_bound f hK hδ h1 h2 hk1 hkm hx hφ')
    rw [hek, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
    rw [Real.norm_eq_abs, hstep, abs_of_pos (by positivity : 0 < π / m)] at hb
    calc 1 / π * |∫ φ in a k..a (k + 1), (g (c k) - g φ)| ≤ 1 / π * (B * (π / m)) := by gcongr
      _ = B / m := by field_simp
  have hfirst : |e 0| ≤ 4 * K * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) / m := by
    have := first_cell_bound f hK hδ hδ' h1 hm hx
    simpa [he, hc, ha, hg] using this
  -- the sum
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set Q := K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hlog : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
  have hH : ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
    have h1' : ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ (harmonic n : ℝ) := by
      rw [harmonic]; push_cast
      refine Finset.sum_le_sum fun k _ => ?_
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2' := harmonic_le_one_add_log n
    have h3 : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · exact Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)
    linarith
  have hpi2 : 3 * π ^ 2 / 2 ≤ 15 := by nlinarith [Real.pi_lt_d2]
  rw [hdiff]
  calc |∑ k ∈ Finset.range (n + 1), e k| ≤ ∑ k ∈ Finset.range (n + 1), |e k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, |e (k + 1)| + |e 0| := Finset.sum_range_succ' _ _
    _ ≤ ∑ k ∈ Finset.range n, 3 * π ^ 2 / 2 * Q / ((n + 1 : ℕ) : ℝ) * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1))
          + 4 * Q / ((n + 1 : ℕ) : ℝ) := by
        gcongr with k hk
        · have := hcell (k + 1) (by omega) (by have := Finset.mem_range.1 hk; omega)
          calc |e (k + 1)| ≤ _ := this
            _ = _ := by rw [hQ]; field_simp
        · rw [hQ]; exact hfirst.trans_eq (by ring)
    _ = 3 * π ^ 2 / 2 * Q / ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range n, (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1))
          + 4 * Q / ((n + 1 : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 15 * Q / ((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) + 4 * Q / ((n + 1 : ℕ) : ℝ)
          * (1 + Real.log ((n + 1 : ℕ) : ℝ)) := by
        gcongr
        · exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ ≤ 20 * K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))
          / ((n + 1 : ℕ) : ℝ) := by
        rw [hQ]
        have : 0 ≤ K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))
            / ((n + 1 : ℕ) : ℝ) := by positivity
        have e2 : 15 * (K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ)) / ((n + 1 : ℕ) : ℝ)
            * (1 + Real.log ((n + 1 : ℕ) : ℝ)) + 4 * (K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ))
            / ((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))
            = 19 * (K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))
            / ((n + 1 : ℕ) : ℝ)) := by ring
        have e3 : 20 * K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ) * (1 + Real.log ((n + 1 : ℕ) : ℝ))
            / ((n + 1 : ℕ) : ℝ) = 20 * (K * x ^ (1 + δ) * ((n + 1 : ℕ) : ℝ) ^ (2 * δ)
            * (1 + Real.log ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ)) := by ring
        rw [e2, e3]; linarith

/-- `Gz` meets the hypotheses of the midpoint rule at every `δ ≥ 0` with `K = 24`. -/
theorem Gz_growth (δ : ℝ) (hδ : 0 ≤ δ) : ∀ y, 1 ≤ y → |Gz y| ≤ 24 * y ^ (1 + δ) := by
  intro y hy
  have h := (gz_lipschitz y y (by linarith) (by linarith)).1
  have : y ≤ y ^ (1 + δ) := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  linarith

theorem Gz_lip (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ y y', 1 ≤ y → 1 ≤ y' → |Gz y - Gz y'| ≤ 24 * (max y y') ^ δ * |y - y'| := by
  intro y y' hy hy'
  have h := (gz_lipschitz y y' (by linarith) (by linarith)).2
  have : 1 ≤ (max y y') ^ δ := Real.one_le_rpow (le_max_of_le_left hy) hδ
  calc |Gz y - Gz y'| ≤ 24 * |y - y'| := h
    _ ≤ 24 * (max y y') ^ δ * |y - y'| := by
        have := abs_nonneg (y - y'); nlinarith

theorem continuousOn_Gz_one : ContinuousOn Gz (Ici 1) :=
  continuousOn_Gz.mono (Ici_subset_Ici.2 (by norm_num))

/-- **The Chebyshev-weighted average approximates `Gcheb`** 
`|chebAverage m x Gz − Gcheb x| ≤ 480 x (1 + log m)/m` for `m > 0`, `x ≥ 1`. On the proof path it moves a one-sided
bound on the `m`-node average to `Gcheb`, whose door is below. -/
theorem cheb_weight_approx_480 (m : ℕ) (x : ℝ) (hm : 0 < m) (hx : 1 ≤ x) :
    |chebAverage m x Gz - Gcheb x| ≤ 480 * x * (1 + Real.log m) / m := by
  have h := cheb_approx_gen Gz (K := 24) (δ := 0) (by norm_num) le_rfl (by norm_num) continuousOn_Gz_one
    (Gz_growth 0 le_rfl) (Gz_lip 0 le_rfl) hm hx
  rw [Gcheb_eq_chebInt]
  rw [add_zero, mul_zero, Real.rpow_one, Real.rpow_zero] at h
  exact h.trans_eq (by ring)

theorem cheb_weight_approx : ∃ K : ℝ, ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
    |chebAverage m x Gz - Gcheb x| ≤ K * x * (1 + Real.log m) / m :=
  ⟨480, cheb_weight_approx_480⟩

/-! ## Landau's lemma on a strip, and the multiplier -/

open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided

/-- **Landau's lemma on a strip.** Let `h ≥ 0` on `(1, ∞)` with `∫₁^∞ x^{−r0−1/2} h` convergent, and let
`P · (transform of h) = Q` on the strip `r0 < Re s < A`, where `P`, `Q` are holomorphic on `Re s < A` and `P` has no
real zero in `(b, A)`, `b < r0 < A`. Then the transform of `h` converges on `Re s > b`. -/
theorem nonneg_mellin_integrable_of_strip (h : ℝ → ℝ) (P Q : ℂ → ℂ) (b r0 A : ℝ) (hrA : r0 < A)
    (hloc : LocallyIntegrableOn h (Ioi 1)) (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x)
    (hP : DifferentiableOn ℂ P {z : ℂ | z.re < A}) (hQ : DifferentiableOn ℂ Q {z : ℂ | z.re < A})
    (hnz : ∀ t : ℝ, b < t → t < A → P (t : ℂ) ≠ 0)
    (hinit : IntegrableOn (tailFun h (r0 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r0 < s.re → s.re < A → P s * tailMellin h s = Q s) :
    ∀ s : ℂ, b < s.re → IntegrableOn (tailFun h s) (Ioi 1) := by
  have hh : AEStronglyMeasurable h (volume.restrict (Ioi (1 : ℝ))) := hloc.aestronglyMeasurable
  intro s₁ hs₁b
  by_contra hs₁
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {σ : ℝ | IntegrableOn (tailFun h (σ : ℂ)) (Ioi 1)} := ⟨_, rfl⟩
  have memS : ∀ σ : ℝ, σ ∈ S ↔ IntegrableOn (tailFun h (σ : ℂ)) (Ioi 1) := by
    intro σ; rw [hS]; rfl
  have hr0S : r0 ∈ S := (memS r0).mpr hinit
  have hlb : ∀ σ ∈ S, s₁.re < σ := by
    intro σ hσ
    by_contra hle
    exact hs₁ (integrableOn_tailFun_mono_vendored h hh (s := (σ : ℂ)) (s' := s₁) ((memS σ).mp hσ)
      (by rw [Complex.ofReal_re]; exact not_lt.mp hle))
  have hBdd : BddBelow S := ⟨s₁.re, fun σ hσ => (hlb σ hσ).le⟩
  have hSne : S.Nonempty := ⟨r0, hr0S⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = sInf S := ⟨_, rfl⟩
  have hbc : b < c := by
    rw [hc]; exact lt_of_lt_of_le hs₁b (le_csInf hSne fun σ hσ => (hlb σ hσ).le)
  have hcr0 : c ≤ r0 := by rw [hc]; exact csInf_le hBdd hr0S
  have hupper : ∀ s : ℂ, c < s.re → IntegrableOn (tailFun h s) (Ioi 1) := by
    intro s hs
    obtain ⟨σ, hσS, hσs⟩ := exists_lt_of_csInf_lt hSne (by rw [← hc]; exact hs)
    exact integrableOn_tailFun_mono_vendored h hh (s := (σ : ℂ)) (s' := s) ((memS σ).mp hσS)
      (by rw [Complex.ofReal_re]; exact hσs.le)
  have hholo : DifferentiableOn ℂ (tailMellin h) {z : ℂ | c < z.re} :=
    differentiableOn_tailMellin_of_integrable_vendored h c hloc hupper
  set V : Set ℂ := {z : ℂ | c < z.re ∧ z.re < A} with hV
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hVc : IsPreconnected V := ((convex_halfSpace_re_gt c).inter (convex_halfSpace_re_lt A)).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (fun z => P z * tailMellin h z) V :=
    ((hP.mono fun z hz => hz.2).mul (hholo.mono fun z hz => hz.1)).analyticOnNhd hVo
  have ha2 : AnalyticOnNhd ℂ Q V := (hQ.mono fun z hz => hz.2).analyticOnNhd hVo
  set m : ℝ := (r0 + A) / 2 with hm
  have hmV : (m : ℂ) ∈ V := ⟨by rw [Complex.ofReal_re, hm]; linarith, by rw [Complex.ofReal_re, hm]; linarith⟩
  have hWo : IsOpen {z : ℂ | r0 < z.re ∧ z.re < A} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hmW : (m : ℂ) ∈ {z : ℂ | r0 < z.re ∧ z.re < A} :=
    ⟨by rw [Complex.ofReal_re, hm]; linarith, by rw [Complex.ofReal_re, hm]; linarith⟩
  have hev : (fun z => P z * tailMellin h z) =ᶠ[𝓝 (m : ℂ)] Q := by
    filter_upwards [hWo.mem_nhds hmW] with z hz using hrel z hz.1 hz.2
  have hEqV : Set.EqOn (fun z => P z * tailMellin h z) Q V :=
    ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hVc hmV hev
  have hcA : c < A := lt_of_le_of_lt hcr0 hrA
  have hPc : P (c : ℂ) ≠ 0 := hnz c hbc hcA
  have hUA : {z : ℂ | z.re < A} ∈ 𝓝 (c : ℂ) :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simpa using hcA)
  have hPev : ∀ᶠ z in 𝓝 (c : ℂ), P z ≠ 0 :=
    ((hP.differentiableAt hUA).continuousAt).eventually_ne hPc
  obtain ⟨ρ₀, hρ₀, hρP⟩ := Metric.eventually_nhds_iff_ball.mp (hPev.and hUA)
  set ρ : ℝ := min ρ₀ (A - c) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ (by linarith)
  have hball : Metric.ball (c : ℂ) ρ ⊆ Metric.ball (c : ℂ) ρ₀ := Metric.ball_subset_ball (min_le_left _ _)
  have hballA : ∀ z ∈ Metric.ball (c : ℂ) ρ, z.re < A := by
    intro z hz
    have h1 : |z.re - c| < ρ := by
      have := Complex.abs_re_le_norm (z - c)
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      simp at this
      linarith
    have : ρ ≤ A - c := min_le_right _ _
    linarith [(abs_lt.1 h1).2]
  have hG : DifferentiableOn ℂ (fun z => Q z / P z) (Metric.ball (c : ℂ) ρ) :=
    (hQ.mono fun z hz => hballA z hz).div (hP.mono fun z hz => hballA z hz)
      (fun z hz => (hρP z (hball hz)).1)
  have hGT : ∀ z ∈ Metric.ball (c : ℂ) ρ, c < z.re → Q z / P z = tailMellin h z := by
    intro z hz hzre
    have hPz : P z ≠ 0 := (hρP z (hball hz)).1
    have he : P z * tailMellin h z = Q z := hEqV ⟨hzre, hballA z hz⟩
    rw [div_eq_iff hPz, ← he, mul_comm]
  have hlow := taylor_step_vendored h hh hpos hρ0 hupper hG hGT
  have hmem : c - ρ / 8 ∈ S := (memS _).mpr hlow
  have hle : sInf S ≤ c - ρ / 8 := csInf_le hBdd hmem
  rw [← hc] at hle
  linarith

/-- The multiplier `W(s) = Γ(3/2 − s) Γ(1/2)/(π Γ(2 − s))` of the Chebyshev average. -/
def Wc (s : ℂ) : ℂ := Complex.Gamma (3 / 2 - s) * Complex.Gamma (1 / 2) / π * (Complex.Gamma (2 - s))⁻¹

theorem differentiableOn_Wc : DifferentiableOn ℂ Wc {z : ℂ | z.re < 3 / 2} := by
  intro z hz
  have hz' : 0 < (3 / 2 - z).re := by simp at hz ⊢; linarith
  have hG : DifferentiableAt ℂ (fun w => Complex.Gamma (3 / 2 - w)) z := by
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).comp z ((differentiableAt_const _).sub differentiableAt_id)
    have := congrArg Complex.re hm
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp at hz'
    linarith
  have hI : DifferentiableAt ℂ (fun w => (Complex.Gamma (2 - w))⁻¹) z :=
    (Complex.differentiable_one_div_Gamma.differentiableAt (x := 2 - z)).comp z
      ((differentiableAt_const _).sub differentiableAt_id)
  exact (((hG.mul_const _).div_const _).mul hI).differentiableWithinAt

theorem Wc_ne_zero {z : ℂ} (hz : z.re < 3 / 2) : Wc z ≠ 0 := by
  unfold Wc
  have h1 : Complex.Gamma (3 / 2 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2 : Complex.Gamma (1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have h3 : Complex.Gamma (2 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h4 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h1 h2) h4) (inv_ne_zero h3)

/-- `(sin² t)^{u−1} (1 − sin² t)^{−1/2} · 2 sin t cos t = 2 (sin² t)^{u − 1/2}` on `(0, π/2)`. -/
theorem beta_sub_integrand {t : ℝ} (ht0 : 0 < t) (ht1 : t < π / 2) (u : ℂ) :
    ((|2 * Real.sin t * Real.cos t| : ℝ) : ℂ) * ((((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1)
      * (1 - ((Real.sin t ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1))
      = 2 * (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1 / 2) := by
  have hS : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht1⟩
  have hS2 : (0 : ℝ) < Real.sin t ^ 2 := by positivity
  have hS2' : (((Real.sin t ^ 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS2.ne'
  rw [abs_of_pos (by positivity)]
  have h1 : (1 - ((Real.sin t ^ 2 : ℝ) : ℂ)) = ((Real.cos t ^ 2 : ℝ) : ℂ) := by
    have := Real.sin_sq_add_cos_sq t
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; linarith
  have h2 : ((Real.cos t ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((Real.cos t)⁻¹ : ℝ) := by
    have e : ((1 / 2 : ℂ) - 1) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
    norm_num
    exact Real.rpow_neg_one _
  have h3 : ((Real.sin t : ℝ) : ℂ) = (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ) := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_cpow hS2.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  rw [h1, h2]
  have h4 : (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1) * (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (1 / 2 : ℂ)
      = (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1 / 2) := by
    rw [← Complex.cpow_add _ _ hS2']; congr 1; ring
  rw [← h4, ← h3, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hCc : ((Real.cos t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  generalize (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1) = P
  generalize ((Real.sin t : ℝ) : ℂ) = A
  generalize ((Real.cos t : ℝ) : ℂ) = B at hCc ⊢
  field_simp

theorem image_sin_sq : (fun t : ℝ => Real.sin t ^ 2) '' Set.Ioo 0 (π / 2) = Set.Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hS : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
    have hS1 : Real.sin t < 1 := by
      have := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], ht1.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ ht1
      rwa [Real.sin_pi_div_two] at this
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    have hq0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
    have hq1 : Real.sqrt y < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hy1
    refine ⟨Real.arcsin (Real.sqrt y), ⟨Real.arcsin_pos.2 hq0, Real.arcsin_lt_pi_div_two.2 hq1⟩, ?_⟩
    simp only
    rw [Real.sin_arcsin (by linarith) hq1.le, Real.sq_sqrt hy0.le]

theorem injOn_sin_sq : InjOn (fun t : ℝ => Real.sin t ^ 2) (Ioo 0 (π / 2)) := by
  intro a ha b hb hab
  have hpi := Real.pi_pos
  have hSa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2])
  have hSb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2])
  have : Real.sin a = Real.sin b := by
    have := (sq_eq_sq₀ hSa.le hSb.le).1 hab; exact this
  exact Real.injOn_sin ⟨by linarith [ha.1], ha.2.le⟩ ⟨by linarith [hb.1], hb.2.le⟩ this

/-- `∫₀^{π/2} (sin² t)^{u − 1/2} dt = B(u, 1/2)/2` for `Re u > 0`. -/
theorem integral_sin_sq_cpow (u : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1 / 2) = Complex.betaIntegral u (1 / 2) / 2 := by
  have hpi := Real.pi_pos
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 (π / 2)) (f := fun t : ℝ => Real.sin t ^ 2)
    (f' := fun t => 2 * Real.sin t * Real.cos t) measurableSet_Ioo
    (fun t _ => by
      have := (Real.hasDerivAt_sin t).pow 2
      exact this.hasDerivWithinAt.congr_deriv (by norm_num))
    injOn_sin_sq (fun x : ℝ => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1))
  rw [image_sin_sq] at hcv
  have hB : Complex.betaIntegral u (1 / 2)
      = ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hR : ∫ t in Set.Ioo 0 (π / 2), |2 * Real.sin t * Real.cos t| •
      ((((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1) * (1 - (((Real.sin t ^ 2 : ℝ)) : ℂ)) ^ ((1 / 2 : ℂ) - 1))
      = ∫ t in Set.Ioo 0 (π / 2), 2 * (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (u - 1 / 2) :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => by
      rw [Complex.real_smul]
      exact beta_sub_integrand ht.1 ht.2 u)
  rw [hB, hcv, hR, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, integral_const_mul]
  ring


/-- The integral form of the multiplier, `(1/π) ∫₀^π (sin²(φ/2))^{1−s} dφ`. -/
def Wint (s : ℂ) : ℂ := (1 / π) * ∫ φ in (0 : ℝ)..π, (((Real.sin (φ / 2) ^ 2 : ℝ)) : ℂ) ^ (1 - s)

/-- **The multiplier as a Beta integral.** For `Re s < 3/2`,
`(1/π) ∫₀^π (sin²(φ/2))^{1−s} dφ = B(3/2 − s, 1/2)/π = Γ(3/2 − s) Γ(1/2)/(π Γ(2 − s))`. -/
theorem Wint_eq_Wc {s : ℂ} (hs : s.re < 3 / 2) : Wint s = Wc s := by
  have h1 := intervalIntegral.integral_comp_div (a := 0) (b := π)
    (fun t : ℝ => (((Real.sin t ^ 2 : ℝ)) : ℂ) ^ (1 - s)) (two_ne_zero' ℝ)
  have h2 := integral_sin_sq_cpow (3 / 2 - s)
  rw [show (3 / 2 - s) - 1 / 2 = 1 - s by ring] at h2
  have hu : 0 < (3 / 2 - s).re := by simp; linarith
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral hu (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)
  rw [show (3 / 2 - s) + 1 / 2 = 2 - s by ring] at hG
  have h3 : Complex.Gamma (2 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h4 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  unfold Wint Wc
  rw [h1, zero_div, h2, hG]
  simp only [Complex.real_smul, Complex.ofReal_ofNat]
  field_simp

/-! ## The transform of the average, on a strip -/

section Transform

variable (f : ℝ → ℝ)

/-- `f` cut to zero on `(−∞, 1]`. -/
def F1 (y : ℝ) : ℝ := if 1 < y then f y else 0

/-- The average of the cut function, `(1/π) ∫₀^π sin²(φ/2) F1(x / sin²(φ/2)) dφ`; it is `chebInt f x` for `x > 1`. -/
def Jf (x : ℝ) : ℝ := (1 / π) * ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)

/-- The reader of `f`: `f(x) x^{−1/2}`. -/
def rd (x : ℝ) : ℝ := f x * x ^ (-(1 / 2 : ℝ))

/-- The reader of the average: `Jf(x) x^{−1/2}`. -/
def ra (x : ℝ) : ℝ := Jf f x * x ^ (-(1 / 2 : ℝ))

/-- The correction `∫₀¹ x^{−s−1} Jf(x) dx` from the samples `x / sin²(φ/2) > 1` with `x ≤ 1`. -/
def Ecor (s : ℂ) : ℂ := ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ)

variable {f}

theorem measurable_F1 (hf : Continuous f) : Measurable (F1 f) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) hf.measurable measurable_const

theorem Jf_eq_chebInt {x : ℝ} (hx : 1 < x) : Jf f x = chebInt f x := by
  unfold Jf chebInt
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rcases (sq_nonneg (Real.sin (φ / 2))).lt_or_eq with h | h
  · have : 1 < x / Real.sin (φ / 2) ^ 2 := by
      rw [lt_div_iff₀ h]; linarith [sin_half_sq_le_one φ]
    simp only [F1, if_pos this]
  · rw [← h]; simp

/-- `((φ/π)²)^{−a} = π^{2a} φ^{−2a}`. -/
theorem sq_div_pi_rpow_neg {φ a : ℝ} (hφ : 0 < φ) :
    ((φ / π) ^ 2) ^ (-a) = π ^ (2 * a) * φ ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.div_rpow hφ.le Real.pi_pos.le]
  rw [show ((2 : ℕ) : ℝ) * -a = -(2 * a) by push_cast; ring, Real.rpow_neg Real.pi_pos.le]
  field_simp

/-- `(sin²(φ/2))^{−a} ≤ π^{2a} φ^{−2a}` on `(0, π]`, `a ≥ 0`. -/
theorem sin_half_sq_rpow_neg_le {φ a : ℝ} (h0 : 0 < φ) (h1 : φ ≤ π) (ha : 0 ≤ a) :
    (Real.sin (φ / 2) ^ 2) ^ (-a) ≤ π ^ (2 * a) * φ ^ (-(2 * a)) := by
  rw [← sq_div_pi_rpow_neg h0]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (sq_div_pi_le h0.le h1) (by linarith)

/-- A cut sample: `|v F1(x/v)| ≤ K x^{5/4} v^{−1/4}` whenever `|f y| ≤ K y^{5/4}` for `y ≥ 1`, and it vanishes for
`x ≤ v`. -/
theorem abs_cut_sample_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) {x v : ℝ}
    (hx : 0 < x) (hv : 0 < v) :
    |v * F1 f (x / v)| ≤ K * x ^ (5 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ)) := by
  unfold F1
  split_ifs with h
  · rw [abs_mul, abs_of_pos hv]
    have hb := hK (x / v) h.le
    calc v * |f (x / v)| ≤ v * (K * (x / v) ^ (5 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hb hv.le
      _ = K * x ^ (5 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ)) := by
          rw [Real.div_rpow hx.le hv.le, Real.rpow_neg hv.le,
            show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hv, Real.rpow_one]
          field_simp
  · simp; positivity

theorem cut_sample_eq_zero {x v : ℝ} (hv : 0 < v) (hxv : x ≤ v) : v * F1 f (x / v) = 0 := by
  have : ¬ 1 < x / v := by rw [lt_div_iff₀ hv]; linarith
  simp [F1, this]

/-- On `(0, π]`: `|sin²(φ/2) F1(x/sin²(φ/2))| ≤ K x^{5/4} π^{1/2} φ^{−1/2}`. -/
theorem abs_cut_sample_le' {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) {x φ : ℝ}
    (hx : 0 < x) (h0 : 0 < φ) (h1 : φ ≤ π) :
    |Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)| ≤ K * x ^ (5 / 4 : ℝ) * (π ^ (1 / 2 : ℝ) * φ ^ (-(1 / 2 : ℝ))) := by
  have h := abs_cut_sample_le hK0 hK hx (sin_half_sq_pos h0 h1)
  have h2 := sin_half_sq_rpow_neg_le h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at h2
  exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem measurable_cut_sample (hf : Continuous f) :
    Measurable (Function.uncurry fun (x φ : ℝ) => Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)) := by
  have hv : Measurable fun p : ℝ × ℝ => Real.sin (p.2 / 2) ^ 2 :=
    ((Real.continuous_sin.comp (continuous_snd.div_const 2)).pow 2).measurable
  exact hv.mul ((measurable_F1 hf).comp (measurable_fst.div hv))

theorem measurable_Jf (hf : Continuous f) : Measurable (Jf f) := by
  have hfun : Jf f = fun x => (1 / π) * ∫ φ in Ioc (0 : ℝ) π,
      Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2) := by
    funext x; unfold Jf; rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [hfun]
  exact measurable_const.mul
    ((measurable_cut_sample hf).stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) π))).measurable

theorem intervalIntegrable_rpow_half (a b : ℝ) :
    IntervalIntegrable (fun φ : ℝ => π ^ (1 / 2 : ℝ) * φ ^ (-(1 / 2 : ℝ))) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _

theorem integral_rpow_half (c : ℝ) :
    ∫ φ in (0 : ℝ)..c, π ^ (1 / 2 : ℝ) * φ ^ (-(1 / 2 : ℝ)) = 2 * π ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- `|Jf x| ≤ 2K x^{5/4}` for `x > 0`. -/
theorem abs_Jf_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) {x : ℝ} (hx : 0 < x) :
    |Jf f x| ≤ 2 * K * x ^ (5 / 4 : ℝ) := by
  have hpi := Real.pi_pos
  unfold Jf
  have hI : ‖∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)‖
      ≤ ∫ φ in (0 : ℝ)..π, K * x ^ (5 / 4 : ℝ) * (π ^ (1 / 2 : ℝ) * φ ^ (-(1 / 2 : ℝ))) :=
    intervalIntegral.norm_integral_le_of_norm_le hpi.le (Eventually.of_forall fun φ hφ => by
      rw [Real.norm_eq_abs]; exact abs_cut_sample_le' hK0 hK hx hφ.1 hφ.2)
      ((intervalIntegrable_rpow_half 0 π).const_mul _)
  rw [intervalIntegral.integral_const_mul, integral_rpow_half π] at hI
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  rw [Real.norm_eq_abs] at hI
  have e : π ^ (1 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π := by
    rw [← Real.rpow_add hpi]; norm_num
  calc 1 / π * |∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)|
      ≤ 1 / π * (K * x ^ (5 / 4 : ℝ) * (2 * π ^ (1 / 2 : ℝ) * π ^ (1 / 2 : ℝ))) := by gcongr
    _ = 2 * K * x ^ (5 / 4 : ℝ) := by rw [show 2 * π ^ (1 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = 2 * π by rw [mul_assoc, e]]; field_simp

/-- `|Jf x| ≤ 2K x^{3/2}` for `0 < x ≤ 1`: only the samples with `sin²(φ/2) < x`, i.e. `φ < π√x`, contribute. -/
theorem abs_Jf_le_small {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) (hf : Continuous f)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    |Jf f x| ≤ 2 * K * x ^ (3 / 2 : ℝ) := by
  have hpi := Real.pi_pos
  set c := π * Real.sqrt x with hc
  have hc0 : 0 < c := by positivity
  have hcπ : c ≤ π := by
    rw [hc]; have : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
    nlinarith
  set g := fun φ : ℝ => Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2) with hg
  have hgi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ π → IntervalIntegrable g volume a b := by
    intro a b ha hab hb
    refine (intervalIntegrable_rpow_half a b).const_mul (K * x ^ (5 / 4 : ℝ)) |>.mono_fun' ?_ ?_
    · exact ((measurable_cut_sample hf).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · rw [uIoc_of_le hab]
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun φ hφ => ?_
      dsimp only
      rw [Real.norm_eq_abs]
      exact abs_cut_sample_le' hK0 hK hx (lt_of_le_of_lt ha hφ.1) (hφ.2.trans hb)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hgi 0 c le_rfl hc0.le hcπ)
    (hgi c π hc0.le hcπ le_rfl)
  have hzero : ∫ φ in c..π, g φ = 0 := by
    rw [← intervalIntegral.integral_zero (a := c) (b := π) (μ := volume)]
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [uIcc_of_le hcπ] at hφ
    have hφ0 : 0 < φ := lt_of_lt_of_le hc0 hφ.1
    have hv := sin_half_sq_pos hφ0 hφ.2
    have hxv : x ≤ Real.sin (φ / 2) ^ 2 := by
      have h1 := sq_div_pi_le hφ0.le hφ.2
      have h2 : Real.sqrt x ≤ φ / π := by rw [le_div_iff₀ hpi]; linarith [hφ.1]
      have h3 : x ≤ (φ / π) ^ 2 := by
        calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
          _ ≤ (φ / π) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      linarith
    simp only [hg]
    exact cut_sample_eq_zero hv hxv
  have hI : ‖∫ φ in (0 : ℝ)..c, g φ‖ ≤ ∫ φ in (0 : ℝ)..c, K * x ^ (5 / 4 : ℝ) * (π ^ (1 / 2 : ℝ) * φ ^ (-(1 / 2 : ℝ))) :=
    intervalIntegral.norm_integral_le_of_norm_le hc0.le (Eventually.of_forall fun φ hφ => by
      rw [Real.norm_eq_abs]; exact abs_cut_sample_le' hK0 hK hx hφ.1 (hφ.2.trans hcπ))
      ((intervalIntegrable_rpow_half 0 c).const_mul _)
  rw [intervalIntegral.integral_const_mul, integral_rpow_half c, Real.norm_eq_abs] at hI
  have hcv : π ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = π * x ^ (1 / 4 : ℝ) := by
    rw [hc, Real.mul_rpow hpi.le (Real.sqrt_nonneg _), ← mul_assoc, ← Real.rpow_add hpi, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx.le]
    norm_num
  unfold Jf
  rw [← hsplit, hzero, add_zero, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  have hx54 : x ^ (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
  calc 1 / π * |∫ φ in (0 : ℝ)..c, g φ| ≤ 1 / π * (K * x ^ (5 / 4 : ℝ) * (2 * π ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ))) := by
        gcongr
    _ = 2 * K * x ^ (3 / 2 : ℝ) := by
        rw [mul_assoc 2, hcv, ← hx54]; field_simp

theorem Jf_of_nonpos {x : ℝ} (hx : x ≤ 0) : Jf f x = 0 := by
  unfold Jf
  have h : ∫ φ in (0 : ℝ)..π, Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)
      = ∫ φ in (0 : ℝ)..π, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have : ¬ 1 < x / Real.sin (φ / 2) ^ 2 := by
      intro h
      have : x / Real.sin (φ / 2) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (sq_nonneg _)
      linarith
    simp [F1, this]
  rw [h, intervalIntegral.integral_zero, mul_zero]

/-- The dilation step: `∫_{x>0} x^{−s−1} v F1(x/v) dx = v^{1−s} ∫_{y>1} y^{−s−1} f(y) dy` for `v > 0`. -/
theorem inner_cheb {s : ℂ} {v : ℝ} (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s - 1) * (((v * F1 f (x / v)) : ℝ) : ℂ)
      = (v : ℂ) ^ (1 - s) * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((f y : ℝ) : ℂ) := by
  have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ (-s - 1) * (((v * F1 f (x / v)) : ℝ) : ℂ) with hg
  have h2 := integral_comp_mul_left_Ioi g 0 hv
  rw [mul_zero] at h2
  have h3 : ∫ y in Ioi (0 : ℝ), g (v * y)
      = ((v : ℂ) ^ (-s - 1) * v) * ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (-s - 1) * ((F1 f y : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy
    simp only [hg]
    rw [mul_div_cancel_left₀ _ hv.ne', Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hv.le hy0]
    ring
  have h4 : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (-s - 1) * ((F1 f y : ℝ) : ℂ)
      = ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((f y : ℝ) : ℂ) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioi (1 : ℝ)) measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) (fun y hy => by
        have : ¬ 1 < y := hy.2
        simp [F1, this])]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by
      have : 1 < y := hy
      simp [F1, this]
  have h5 : (v : ℂ) * ((v : ℂ) ^ (-s - 1) * v) = (v : ℂ) ^ (1 - s) := by
    rw [show (1 : ℂ) - s = (-s - 1) + 1 + 1 by ring, Complex.cpow_add _ _ hv', Complex.cpow_add _ _ hv',
      Complex.cpow_one]
    ring
  have h6 : ∫ x in Ioi (0 : ℝ), g x = (v : ℂ) * ∫ y in Ioi (0 : ℝ), g (v * y) := by
    rw [h2, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hv.ne', Complex.ofReal_one,
      one_mul]
  rw [h6, h3, h4, ← mul_assoc, h5]

/-- The joint integrand of the average's transform, `x^{−s−1} sin²(φ/2) F1(x/sin²(φ/2))`. -/
def Phi (f : ℝ → ℝ) (s : ℂ) (x φ : ℝ) : ℂ :=
  (x : ℂ) ^ (-s - 1) * (((Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2)) : ℝ) : ℂ)

/-- **Fubini for the average.** For `5/4 < Re s < 21/16` the joint integrand is integrable on
`(0, ∞) × (0, π]`, dominated by `K x^{1/4−σ} π^{1/2} φ^{−1/2}` for `x > 1` and by `K x^{−7/8} π^{7/8} φ^{−7/8}` for
`x ≤ 1`. -/
theorem integrable_Phi (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ))
    {s : ℂ} (hs1 : 5 / 4 < s.re) (hs2 : s.re < 21 / 16) :
    Integrable (Function.uncurry (Phi f s))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) π))) := by
  have hpi := Real.pi_pos
  set σ := s.re with hσ
  have hmeas : Measurable (Function.uncurry (Phi f s)) :=
    ((Complex.measurable_ofReal.comp measurable_fst).pow_const _).mul
      (Complex.measurable_ofReal.comp (measurable_cut_sample hf))
  set f1 : ℝ → ℝ := (Ioi (1 : ℝ)).indicator fun x => x ^ (1 / 4 - σ) with hf1
  set f2 : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator fun x => x ^ (-(7 / 8 : ℝ)) with hf2
  set g1 : ℝ → ℝ := fun φ => π ^ (1 / 2 : ℝ) * φ ^ (-(1 / 2 : ℝ)) with hg1
  set g2 : ℝ → ℝ := fun φ => π ^ (7 / 8 : ℝ) * φ ^ (-(7 / 8 : ℝ)) with hg2
  have hif1 : Integrable f1 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hf1, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.2 (Set.Ioi_subset_Ioi zero_le_one)]
    exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hif2 : Integrable f2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hf2, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hig1 : Integrable g1 (volume.restrict (Ioc (0 : ℝ) π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1 (intervalIntegrable_rpow_half 0 π)
  have hig2 : Integrable g2 (volume.restrict (Ioc (0 : ℝ) π)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
  have hH : Integrable (fun p : ℝ × ℝ => K * (f1 p.1 * g1 p.2 + f2 p.1 * g2 p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) π))) :=
    ((hif1.mul_prod hig1).add (hif2.mul_prod hig2)).const_mul K
  refine hH.mono' hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) fun p hp => ?_
  obtain ⟨hx, hφ⟩ := hp
  set x := p.1
  set φ := p.2
  have hx0 : (0 : ℝ) < x := hx
  have hφ0 : 0 < φ := hφ.1
  have hφπ : φ ≤ π := hφ.2
  set v := Real.sin (φ / 2) ^ 2 with hv
  have hv0 : 0 < v := sin_half_sq_pos hφ0 hφπ
  have hv1 : v ≤ 1 := sin_half_sq_le_one φ
  have hg1n : 0 ≤ g1 φ := by positivity
  have hg2n : 0 ≤ g2 φ := by positivity
  have hf1n : 0 ≤ f1 x :=
    Set.indicator_nonneg (fun y hy => Real.rpow_nonneg (le_of_lt (lt_trans one_pos hy)) _) _
  have hf2n : 0 ≤ f2 x := Set.indicator_nonneg (fun y hy => Real.rpow_nonneg hy.1.le _) _
  have hHn : 0 ≤ K * (f1 x * g1 φ + f2 x * g2 φ) := by positivity
  show ‖Phi f s x φ‖ ≤ K * (f1 x * g1 φ + f2 x * g2 φ)
  unfold Phi
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
  have hre : (-s - 1).re = -σ - 1 := by simp [hσ]
  rw [hre, ← hv]
  rcases le_or_gt x v with hxv | hxv
  · rw [cut_sample_eq_zero hv0 hxv, abs_zero, mul_zero]; exact hHn
  have hb := abs_cut_sample_le hK0 hK hx0 hv0
  have hxp : 0 < x ^ (-σ - 1) := Real.rpow_pos_of_pos hx0 _
  have hmain : x ^ (-σ - 1) * |v * F1 f (x / v)| ≤ K * (x ^ (1 / 4 - σ) * v ^ (-(1 / 4 : ℝ))) := by
    calc x ^ (-σ - 1) * |v * F1 f (x / v)| ≤ x ^ (-σ - 1) * (K * x ^ (5 / 4 : ℝ) * v ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hb hxp.le
      _ = K * ((x ^ (-σ - 1) * x ^ (5 / 4 : ℝ)) * v ^ (-(1 / 4 : ℝ))) := by ring
      _ = K * (x ^ (1 / 4 - σ) * v ^ (-(1 / 4 : ℝ))) := by
          rw [← Real.rpow_add hx0]; congr 3; ring
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hK0
  rcases lt_or_ge 1 x with hx1 | hx1
  · have e1 : f1 x = x ^ (1 / 4 - σ) := by simp [hf1, Set.indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1)]
    have e2 : f2 x = 0 := by
      simp only [hf2]; exact Set.indicator_of_notMem (fun h => by linarith [h.2]) _
    rw [e1, e2, zero_mul, add_zero]
    have := sin_half_sq_rpow_neg_le hφ0 hφπ (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · have e1 : f1 x = 0 := by
      simp only [hf1]; exact Set.indicator_of_notMem (fun h => by have : (1 : ℝ) < x := h; linarith) _
    have e2 : f2 x = x ^ (-(7 / 8 : ℝ)) := by
      simp [hf2, Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx0, hx1⟩)]
    rw [e1, e2, zero_mul, zero_add]
    have hsplit : x ^ (1 / 4 - σ) = x ^ (-(7 / 8 : ℝ)) * x ^ (9 / 8 - σ) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h1 : x ^ (9 / 8 - σ) ≤ v ^ (9 / 8 - σ) := Real.rpow_le_rpow_of_nonpos hv0 hxv.le (by linarith)
    have h2 : v ^ (9 / 8 - σ) * v ^ (-(1 / 4 : ℝ)) = v ^ (7 / 8 - σ) := by
      rw [← Real.rpow_add hv0]; congr 1; ring
    have h3 : v ^ (7 / 8 - σ) ≤ v ^ (-(7 / 16 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by linarith)
    have h4 := sin_half_sq_rpow_neg_le hφ0 hφπ (by norm_num : (0 : ℝ) ≤ 7 / 16)
    rw [show 2 * (7 / 16 : ℝ) = 7 / 8 by norm_num] at h4
    rw [hsplit]
    calc x ^ (-(7 / 8 : ℝ)) * x ^ (9 / 8 - σ) * v ^ (-(1 / 4 : ℝ))
        ≤ x ^ (-(7 / 8 : ℝ)) * v ^ (9 / 8 - σ) * v ^ (-(1 / 4 : ℝ)) := by gcongr
      _ = x ^ (-(7 / 8 : ℝ)) * v ^ (7 / 8 - σ) := by rw [mul_assoc, h2]
      _ ≤ x ^ (-(7 / 8 : ℝ)) * v ^ (-(7 / 16 : ℝ)) := by gcongr
      _ ≤ x ^ (-(7 / 8 : ℝ)) * g2 φ := by gcongr

/-- **The transform of the average over `(0, ∞)`.** For `5/4 < Re s < 21/16`, `x^{−s−1} Jf(x)` is integrable on
`(0, ∞)` and `∫₀^∞ x^{−s−1} Jf(x) dx = W(s) ∫₁^∞ y^{−s−1} f(y) dy`. -/
theorem mellin_Jf (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ))
    {s : ℂ} (hs1 : 5 / 4 < s.re) (hs2 : s.re < 21 / 16) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ)) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ)
      = Wc s * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((f y : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hpi' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi.ne'
  have hI := integrable_Phi hf hK0 hK hs1 hs2
  have hmarg : ∀ x : ℝ, ∫ φ in Ioc (0 : ℝ) π, Phi f s x φ = (π : ℂ) * ((x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ)) := by
    intro x
    unfold Phi
    rw [integral_const_mul, integral_complex_ofReal]
    have : ∫ φ in Ioc (0 : ℝ) π, Real.sin (φ / 2) ^ 2 * F1 f (x / Real.sin (φ / 2) ^ 2) = π * Jf f x := by
      unfold Jf
      rw [← intervalIntegral.integral_of_le hpi.le]
      field_simp
    rw [this, Complex.ofReal_mul]
    ring
  have hint1 := hI.integral_prod_left
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ)) (Ioi 0) := by
    have := hint1.const_mul ((π : ℂ)⁻¹)
    refine this.congr (Eventually.of_forall fun x => ?_)
    show (π : ℂ)⁻¹ * ∫ φ in Ioc (0 : ℝ) π, Phi f s x φ = _
    rw [hmarg x]; field_simp
  refine ⟨hint, ?_⟩
  have hswap := integral_integral_swap hI
  have hL : ∫ x in Ioi (0 : ℝ), ∫ φ in Ioc (0 : ℝ) π, Phi f s x φ
      = (π : ℂ) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => hmarg x)
  have hR : ∫ φ in Ioc (0 : ℝ) π, ∫ x in Ioi (0 : ℝ), Phi f s x φ
      = (π : ℂ) * Wint s * ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((f y : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun φ hφ => by
      unfold Phi
      exact inner_cheb (s := s) (sin_half_sq_pos hφ.1 hφ.2)), integral_mul_const]
    unfold Wint
    rw [intervalIntegral.integral_of_le hpi.le]
    field_simp
  have hmain := hL.symm.trans (hswap.trans hR)
  rw [← Wint_eq_Wc (by linarith)]
  apply mul_left_cancel₀ hpi'
  rw [hmain]; ring

theorem tailMellin_rd (s : ℂ) :
    tailMellin (rd f) s = ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (-s - 1) * ((f y : ℝ) : ℂ) := by
  unfold tailMellin rd
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => cpow_half_mul (lt_trans one_pos hy) _

/-- **The transform relation for the average.** For `5/4 < Re s < 21/16`,
`M[Jf x^{−1/2}](s) = W(s) M[f x^{−1/2}](s) − ∫₀¹ x^{−s−1} Jf(x) dx`. -/
theorem tailMellin_ra (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ))
    {s : ℂ} (hs1 : 5 / 4 < s.re) (hs2 : s.re < 21 / 16) :
    tailMellin (ra f) s = Wc s * tailMellin (rd f) s - Ecor f s := by
  obtain ⟨hint, heq⟩ := mellin_Jf hf hK0 hK hs1 hs2
  have hra : tailMellin (ra f) s = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ) := by
    unfold tailMellin ra
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => cpow_half_mul (lt_trans one_pos hy) _
  have hsplit := setIntegral_union (μ := volume) (f := fun x : ℝ => (x : ℂ) ^ (-s - 1) * ((Jf f x : ℝ) : ℂ))
    (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 1)) measurableSet_Ioi
    (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one))
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one, heq] at hsplit
  rw [hra, tailMellin_rd]
  unfold Ecor
  rw [hsplit]; ring

/-- `Ecor` is holomorphic on `Re s < 3/2`: it is the Mellin transform at `−s` of `Jf` on `(0, 1]`, which is
`O(x^{3/2})` at `0`. -/
theorem differentiableOn_Ecor (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) :
    DifferentiableOn ℂ (Ecor f) {z : ℂ | z.re < 3 / 2} := by
  set G : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun x => ((Jf f x : ℝ) : ℂ) with hG
  have hE : Ecor f = fun z => mellin G (-z) := by
    funext z
    unfold Ecor mellin
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • G t = (Ioc (0 : ℝ) 1).indicator
        (fun x : ℝ => (x : ℂ) ^ (-z - 1) * ((Jf f x : ℝ) : ℂ)) t := by
      intro t
      by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [hG, ht]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self]
  have hGm : Measurable G :=
    (Complex.measurable_ofReal.comp (measurable_Jf hf)).indicator measurableSet_Ioc
  have hGb : ∀ x : ℝ, ‖G x‖ ≤ 2 * K := by
    intro x
    by_cases hx : x ∈ Ioc (0 : ℝ) 1
    · rw [hG, Set.indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      have := abs_Jf_le_small hK0 hK hf hx.1 hx.2
      have h1 : x ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by norm_num)
      nlinarith
    · rw [hG, Set.indicator_of_notMem hx, norm_zero]; positivity
  have hGi : Integrable G volume := by
    rw [hG, integrable_indicator_iff measurableSet_Ioc]
    refine Measure.integrableOn_of_bounded (M := 2 * K) measure_Ioc_lt_top.ne
      (Complex.measurable_ofReal.comp (measurable_Jf hf)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have := hGb x
    rwa [hG, Set.indicator_of_mem hx] at this
  intro z hz
  have hz' : z.re < 3 / 2 := hz
  have hd : DifferentiableAt ℂ (mellin G) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -(3 / 2))
      (hGi.locallyIntegrable.locallyIntegrableOn _) ?_ (by simp) ?_ (by simp; linarith)
    · refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [hG, Set.indicator_of_notMem (fun h => by linarith [h.2])]
    · refine Asymptotics.IsBigO.of_bound (2 * K) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
      rw [hG, Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx.2.le⟩), Complex.norm_real, Real.norm_eq_abs, neg_neg,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
      exact abs_Jf_le_small hK0 hK hf hx.1 hx.2.le
  rw [hE]
  exact (hd.comp z differentiableAt_id.neg).differentiableWithinAt

theorem continuousOn_rd (hf : Continuous f) : ContinuousOn (rd f) (Ioi 1) :=
  hf.continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt

theorem measurable_ra (hf : Continuous f) : Measurable (ra f) :=
  (measurable_Jf hf).mul (measurable_id.pow_const _)

/-- `|ra x| ≤ 2K x^{3/4}` for `x > 0`. -/
theorem abs_ra_le {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) {x : ℝ} (hx : 0 < x) :
    |ra f x| ≤ 2 * K * x ^ (3 / 4 : ℝ) := by
  unfold ra
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)]
  calc |Jf f x| * x ^ (-(1 / 2 : ℝ)) ≤ 2 * K * x ^ (5 / 4 : ℝ) * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_Jf_le hK0 hK hx) (Real.rpow_pos_of_pos hx _).le
    _ = 2 * K * x ^ (3 / 4 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num

theorem locallyIntegrableOn_ra (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) : LocallyIntegrableOn (ra f) (Ioi 1) := by
  have hb : ∀ x : ℝ, ‖ra f x‖ ≤ 2 * K * (1 + x ^ 2) := by
    intro x
    rw [Real.norm_eq_abs]
    rcases le_or_gt x 0 with h | h
    · unfold ra; rw [Jf_of_nonpos h, zero_mul, abs_zero]; positivity
    · refine (abs_ra_le hK0 hK h).trans ?_
      gcongr
      rcases le_or_gt x 1 with h1 | h1
      · have := Real.rpow_le_one h.le h1 (by norm_num : (0 : ℝ) ≤ 3 / 4); nlinarith
      · have : x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        rw [Real.rpow_one] at this; nlinarith
  refine (((continuous_const.mul (continuous_const.add (continuous_pow 2))).locallyIntegrable
    (f := fun x : ℝ => 2 * K * (1 + x ^ 2))).mono (measurable_ra hf).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)).locallyIntegrableOn _
  rw [Real.norm_eq_abs (2 * K * (1 + x ^ 2)), abs_of_nonneg (by positivity)]
  exact hb x

theorem integrableOn_tailFun_ra (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) {s : ℂ} (hs : 5 / 4 < s.re) :
    IntegrableOn (tailFun (ra f) s) (Ioi 1) := by
  refine integrableOn_of_bound' (a := 1 / 4 - s.re) (K := 2 * K) ?_ (by linarith) ?_
  · exact ((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.comp (measurable_ra hf))).aestronglyMeasurable
  · intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    simp only [tailFun]
    rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
    have hr := abs_ra_le hK0 hK ht0
    have hp : 0 < t ^ (-s - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
    calc t ^ (-s - 1 / 2).re * |ra f t| ≤ t ^ (-s - 1 / 2).re * (2 * K * t ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr hp.le
      _ = 2 * K * t ^ (1 / 4 - s.re) := by
          rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; simp; ring

theorem integrableOn_tailFun_rd (hf : Continuous f) {K : ℝ}
    (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ)) {s : ℂ} (hs : 5 / 4 < s.re) :
    IntegrableOn (tailFun (rd f) s) (Ioi 1) := by
  refine integrableOn_of_bound' (a := 1 / 4 - s.re) (K := K) ?_ (by linarith) ?_
  · exact ((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.comp (hf.measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
  · intro t ht
    have ht0 : (0 : ℝ) < t := by linarith
    simp only [tailFun, rd]
    rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hr := hK t ht.le
    have hp : 0 < t ^ (-s - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
    have hq : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht0 _
    calc t ^ (-s - 1 / 2).re * (|f t| * t ^ (-(1 / 2 : ℝ)))
        ≤ t ^ (-s - 1 / 2).re * (K * t ^ (5 / 4 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = K * t ^ (1 / 4 - s.re) := by
          rw [mul_left_comm, mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; simp; ring

/-- **Landau's step for the Chebyshev average.** Let `f` be continuous with `|f y| ≤ K y^{5/4}` for `y ≥ 1`, and let
`D · M[f x^{−1/2}] = R` on `Re s > r1` with `D`, `R` entire and `D` without real zero in `(e, 21/16)`. If
`σ · (1/π) ∫₀^π sin²(φ/2) f(x/sin²(φ/2)) dφ ≤ C x^e` for large `x` (`0 < e < 5/4`), there are `T` holomorphic on
`Re s > e` and `C′` with `(s − e) D T = C′ D − σ (s − e)(W R − D Ecor)` on `e < Re s < 21/16`. On the proof path it is
the one-sided step for the average, whose multiplier `W` converges only left of `3/2`. -/
theorem cheb_landau (hf : Continuous f) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y, 1 ≤ y → |f y| ≤ K * y ^ (5 / 4 : ℝ))
    (D R : ℂ → ℂ) (hD : Differentiable ℂ D) (hR : Differentiable ℂ R) (r1 : ℝ)
    (hrel : ∀ s : ℂ, r1 < s.re → D s * tailMellin (rd f) s = R s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he0 : 0 < e) (he1 : e < 5 / 4)
    (hDreal : ∀ t : ℝ, e < t → t < 21 / 16 → D (t : ℂ) ≠ 0)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * chebInt f x ≤ C * x ^ e) :
    ∃ (T : ℂ → ℂ) (C : ℝ), DifferentiableOn ℂ T {z : ℂ | e < z.re} ∧
      ∀ z : ℂ, e < z.re → z.re < 21 / 16 →
        (z - e) * D z * T z = (C : ℂ) * D z - (σ : ℂ) * ((z - e) * (Wc z * R z - D z * Ecor f z)) := by
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  -- the relation for `f`, continued to `Re s > 5/4`
  have hMd : DifferentiableOn ℂ (tailMellin (rd f)) {z : ℂ | 5 / 4 < z.re} :=
    differentiableOn_tailMellin_of_integrable_vendored (rd f) (5 / 4)
      ((continuousOn_rd hf).locallyIntegrableOn measurableSet_Ioi)
      (fun s hs => integrableOn_tailFun_rd hf hK hs)
  have hrel' : ∀ s : ℂ, 5 / 4 < s.re → D s * tailMellin (rd f) s = R s := by
    have hUo : IsOpen {z : ℂ | 5 / 4 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hUc : IsPreconnected {z : ℂ | 5 / 4 < z.re} := (convex_halfSpace_re_gt _).isPreconnected
    have ha1 : AnalyticOnNhd ℂ (fun z => D z * tailMellin (rd f) z) {z : ℂ | 5 / 4 < z.re} :=
      (hD.differentiableOn.mul hMd).analyticOnNhd hUo
    have ha2 : AnalyticOnNhd ℂ R {z : ℂ | 5 / 4 < z.re} := hR.differentiableOn.analyticOnNhd hUo
    set m : ℝ := max r1 (5 / 4) + 1 with hm
    have hmU : (m : ℂ) ∈ {z : ℂ | 5 / 4 < z.re} := by
      show 5 / 4 < (m : ℂ).re; rw [Complex.ofReal_re, hm]; linarith [le_max_right r1 (5 / 4)]
    have hWo : IsOpen {z : ℂ | max r1 (5 / 4) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : (fun z => D z * tailMellin (rd f) z) =ᶠ[𝓝 (m : ℂ)] R := by
      filter_upwards [hWo.mem_nhds (show max r1 (5 / 4) < (m : ℂ).re by rw [Complex.ofReal_re, hm]; linarith)]
        with z hz using hrel z (lt_of_le_of_lt (le_max_left _ _) hz)
    exact fun s hs => ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc hmU hev hs
  -- the one-sided bound on the reader
  set X1 : ℝ := max X0 1 with hX1
  have hX1 : 1 ≤ X1 := le_max_right _ _
  set K' : ℝ := 2 * K * X1 ^ (5 / 4 : ℝ) with hK'
  set C' : ℝ := max C K' with hC'
  have hone : ∀ x : ℝ, 1 < x → σ * ra f x ≤ C' * x ^ (e - 1 / 2) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    have hxe : 0 < x ^ (e - 1 / 2) := Real.rpow_pos_of_pos hx0 _
    rcases le_or_gt X1 x with hX | hX
    · have hX0 : X0 ≤ x := le_trans (le_max_left _ _) hX
      calc σ * ra f x = (σ * chebInt f x) * x ^ (-(1 / 2 : ℝ)) := by unfold ra; rw [Jf_eq_chebInt hx]; ring
        _ ≤ (C * x ^ e) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hC x hX0) hp.le
        _ = C * x ^ (e - 1 / 2) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2
        _ ≤ C' * x ^ (e - 1 / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hxe.le
    · have h1 : x ^ (-(1 / 2 : ℝ)) ≤ x ^ (e - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      have h2 : X1 ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hx0 hX.le (by norm_num)
      have h3 : x ^ (3 / 4 : ℝ) ≤ X1 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hx0.le hX.le (by norm_num)
      have hX0' : (0 : ℝ) < X1 := by linarith
      have e1 : X1 ^ (5 / 4 : ℝ) * X1 ^ (-(1 / 2 : ℝ)) = X1 ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hX0']; norm_num
      calc σ * ra f x ≤ |σ * ra f x| := le_abs_self _
        _ = |ra f x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ 2 * K * x ^ (3 / 4 : ℝ) := abs_ra_le hK0 hK hx0
        _ ≤ 2 * K * X1 ^ (3 / 4 : ℝ) := by gcongr
        _ = K' * X1 ^ (-(1 / 2 : ℝ)) := by rw [hK', mul_assoc (2 * K) (X1 ^ (5 / 4 : ℝ)), e1]
        _ ≤ K' * x ^ (e - 1 / 2) := by
            have : 0 ≤ K' := by positivity
            exact mul_le_mul_of_nonneg_left (h2.trans h1) this
        _ ≤ C' * x ^ (e - 1 / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) hxe.le
  -- the nonnegative function and its transform
  set ε : ℝ := e - 1 / 2 with hε
  set h : ℝ → ℝ := fun x => C' * x ^ ε - σ * ra f x with hh
  have hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x := fun x hx => by have := hone x hx; simp only [hh]; linarith
  have hloc_h : LocallyIntegrableOn h (Ioi 1) := by
    have h1 : LocallyIntegrableOn (fun x : ℝ => C' * x ^ ε) (Ioi 1) := by
      refine ContinuousOn.locallyIntegrableOn (fun x hx => ?_) measurableSet_Ioi
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const x ε
        (Or.inl (lt_trans one_pos hx).ne'))).continuousWithinAt
    have h2 : LocallyIntegrableOn (fun x : ℝ => σ * ra f x) (Ioi 1) := fun x hx => by
      obtain ⟨u, hu, hi⟩ := locallyIntegrableOn_ra hf hK0 hK x hx
      exact ⟨u, hu, hi.const_mul σ⟩
    exact h1.sub h2
  have hsplit : ∀ s : ℂ, tailFun h s = fun x : ℝ => (C' : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ))
      - (σ : ℂ) * tailFun (ra f) s x := by
    intro s; funext x; simp only [hh, tailFun]; push_cast; ring
  have he' : ((1 / 2 + ε : ℝ) : ℂ) = (e : ℂ) := by rw [hε]; push_cast; ring
  have hT : ∀ s : ℂ, 5 / 4 < s.re →
      tailMellin h s = (C' : ℂ) * (1 / (s - (e : ℂ))) - (σ : ℂ) * tailMellin (ra f) s := by
    intro s hs
    have hs' : 1 / 2 + ε < s.re := by rw [hε]; linarith
    show ∫ x in Ioi (1 : ℝ), tailFun h s x
      = (C' : ℂ) * (1 / (s - (e : ℂ))) - (σ : ℂ) * ∫ x in Ioi (1 : ℝ), tailFun (ra f) s x
    rw [hsplit s, integral_sub ((integrableOn_pow_vendored s ε hs').const_mul _)
      ((integrableOn_tailFun_ra hf hK0 hK hs).const_mul _), integral_const_mul, integral_const_mul,
      integral_pow_vendored s ε hs', he']
  set P : ℂ → ℂ := fun z => (z - e) * D z with hP
  set Q : ℂ → ℂ := fun z => (C' : ℂ) * D z - (σ : ℂ) * ((z - e) * (Wc z * R z - D z * Ecor f z)) with hQ
  have hPd : DifferentiableOn ℂ P {z : ℂ | z.re < 21 / 16} :=
    ((differentiable_id.sub_const _).mul hD).differentiableOn
  have hWd := differentiableOn_Wc.mono (fun z (hz : z.re < 21 / 16) => show z.re < 3 / 2 by linarith)
  have hEd := (differentiableOn_Ecor hf hK0 hK).mono (fun z (hz : z.re < 21 / 16) => show z.re < 3 / 2 by linarith)
  have hQd : DifferentiableOn ℂ Q {z : ℂ | z.re < 21 / 16} :=
    (hD.differentiableOn.const_mul _).sub
      ((((differentiable_id.sub_const _).differentiableOn).mul
        ((hWd.mul hR.differentiableOn).sub (hD.differentiableOn.mul hEd))).const_mul _)
  have hnz : ∀ t : ℝ, e < t → t < 21 / 16 → P (t : ℂ) ≠ 0 := by
    intro t ht1 ht2
    have : (t : ℂ) - (e : ℂ) ≠ 0 := by rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (by linarith)
    exact mul_ne_zero this (hDreal t ht1 ht2)
  have hinit : IntegrableOn (tailFun h ((41 / 32 : ℝ) : ℂ)) (Ioi 1) := by
    rw [hsplit]
    exact ((integrableOn_pow_vendored _ ε (by simp; rw [hε]; linarith)).const_mul _).sub
      ((integrableOn_tailFun_ra hf hK0 hK (by simp; norm_num)).const_mul _)
  have hrel_h : ∀ s : ℂ, 41 / 32 < s.re → s.re < 21 / 16 → P s * tailMellin h s = Q s := by
    intro s hs1 hs2
    have hs1' : 5 / 4 < s.re := by linarith
    have hne : s - (e : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [hT s hs1', tailMellin_ra hf hK0 hK hs1' hs2]
    simp only [hP, hQ]
    rw [← hrel' s hs1']
    field_simp
  have hL := nonneg_mellin_integrable_of_strip h P Q e (41 / 32) (21 / 16) (by norm_num) hloc_h hpos hPd hQd hnz
    (by simpa using hinit) (fun s hs1 hs2 => hrel_h s (by simpa using hs1) hs2)
  have hholo : DifferentiableOn ℂ (tailMellin h) {z : ℂ | e < z.re} :=
    differentiableOn_tailMellin_of_integrable_vendored h e hloc_h hL
  refine ⟨tailMellin h, C', hholo, ?_⟩
  set V : Set ℂ := {z : ℂ | e < z.re ∧ z.re < 21 / 16} with hV
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hVc : IsPreconnected V := ((convex_halfSpace_re_gt e).inter (convex_halfSpace_re_lt _)).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (fun z => P z * tailMellin h z) V :=
    ((hPd.mono fun z hz => hz.2).mul (hholo.mono fun z hz => hz.1)).analyticOnNhd hVo
  have ha2 : AnalyticOnNhd ℂ Q V := (hQd.mono fun z hz => hz.2).analyticOnNhd hVo
  have hmV : ((83 / 64 : ℝ) : ℂ) ∈ V := ⟨by simp; linarith, by simp; norm_num⟩
  have hWo : IsOpen {z : ℂ | 41 / 32 < z.re ∧ z.re < 21 / 16} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (fun z => P z * tailMellin h z) =ᶠ[𝓝 ((83 / 64 : ℝ) : ℂ)] Q := by
    filter_upwards [hWo.mem_nhds (show ((83 / 64 : ℝ) : ℂ) ∈ {z : ℂ | 41 / 32 < z.re ∧ z.re < 21 / 16} from
      ⟨by simp; norm_num, by simp; norm_num⟩)] with z hz using hrel_h z hz.1 hz.2
  have hEq := ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hVc hmV hev
  intro z hz1 hz2
  have := hEq ⟨hz1, hz2⟩
  simp only [hP, hQ] at this
  exact this

end Transform

/-! ## From the finite average to the integral average -/

/-- **Transfer.** If the `m`-node average of `f` is within `A_δ x^{1+δ} m^{2δ}(1 + log m)/m` of `chebInt f` for every
`δ ∈ (0, 1/4]`, a one-sided bound `s₀ · chebAverage m x f ≤ C x^{θ+ε}` at some `m ≥ x^{1−θ−ε}` for every `ε` gives
`s₀ · chebInt f x ≤ C′ x^{θ+ε}` for every `ε`. On the proof path it moves the bound asked of the finite average to the
integral average, which the Landau step reads. -/
theorem avg_transfer (f : ℝ → ℝ)
    (happrox : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
      |chebAverage m x f - chebInt f x| ≤ A * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) * (1 + Real.log m) / m)
    (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ : 0 ≤ θ)
    (hyp : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebAverage m x f ≤ C * x ^ (θ + ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * chebInt f x ≤ C * x ^ (θ + ε) := by
  intro ε hε
  set ε₁ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set δ := ε₁ / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨A, hA0, hA⟩ := happrox δ hδ0 (by rw [hδ]; linarith)
  obtain ⟨C, x₀, hC⟩ := hyp (ε₁ / 2) (by positivity)
  have habs : |s₀| = 1 := by rcases hs₀ with h | h <;> simp [h]
  refine ⟨max C 0 + A * (1 + 1 / δ), max x₀ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  obtain ⟨m, hm, hxm, hb⟩ := hC x (le_trans (le_max_left _ _) hx)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have herr := hA m x hm hx1
  -- `1 + log m ≤ (1 + 1/δ) m^δ`
  have hlog : 1 + Real.log m ≤ (1 + 1 / δ) * (m : ℝ) ^ δ := by
    have h1 := Real.log_le_rpow_div hm0.le hδ0
    have h2 : 1 ≤ (m : ℝ) ^ δ := Real.one_le_rpow hm1 hδ0.le
    have : (m : ℝ) ^ δ / δ = 1 / δ * (m : ℝ) ^ δ := by ring
    nlinarith
  set M := x ^ (1 - θ - ε₁ / 2) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hx0 _
  have hmM : (m : ℝ) ^ (3 * δ - 1) ≤ M ^ (3 * δ - 1) :=
    Real.rpow_le_rpow_of_nonpos hM0 hxm (by rw [hδ]; linarith)
  have hMx : M ^ (3 * δ - 1) = x ^ ((1 - θ - ε₁ / 2) * (3 * δ - 1)) := by
    rw [hM, ← Real.rpow_mul hx0.le]
  have hexp : 1 + δ + (1 - θ - ε₁ / 2) * (3 * δ - 1) ≤ θ + ε₁ := by
    rw [hδ]; nlinarith
  have hpow : x ^ (1 + δ) * (m : ℝ) ^ (3 * δ - 1) ≤ x ^ (θ + ε) := by
    calc x ^ (1 + δ) * (m : ℝ) ^ (3 * δ - 1) ≤ x ^ (1 + δ) * x ^ ((1 - θ - ε₁ / 2) * (3 * δ - 1)) := by
          rw [← hMx]; gcongr
      _ = x ^ (1 + δ + (1 - θ - ε₁ / 2) * (3 * δ - 1)) := by rw [← Real.rpow_add hx0]
      _ ≤ x ^ (θ + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hmpow : (m : ℝ) ^ (2 * δ) * (m : ℝ) ^ δ / m = (m : ℝ) ^ (3 * δ - 1) := by
    rw [← Real.rpow_add hm0, Real.rpow_sub hm0, Real.rpow_one]; ring_nf
  have herr' : |chebAverage m x f - chebInt f x| ≤ A * (1 + 1 / δ) * x ^ (θ + ε) := by
    calc |chebAverage m x f - chebInt f x|
        ≤ A * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) * (1 + Real.log m) / m := herr
      _ ≤ A * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) * ((1 + 1 / δ) * (m : ℝ) ^ δ) / m := by gcongr
      _ = A * (1 + 1 / δ) * (x ^ (1 + δ) * ((m : ℝ) ^ (2 * δ) * (m : ℝ) ^ δ / m)) := by ring
      _ = A * (1 + 1 / δ) * (x ^ (1 + δ) * (m : ℝ) ^ (3 * δ - 1)) := by rw [hmpow]
      _ ≤ A * (1 + 1 / δ) * x ^ (θ + ε) := by gcongr
  have hxp : x ^ (θ + ε₁ / 2) ≤ x ^ (θ + ε) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxq : 0 ≤ x ^ (θ + ε) := by positivity
  have h1 : s₀ * chebInt f x ≤ s₀ * chebAverage m x f + |chebAverage m x f - chebInt f x| := by
    have : s₀ * chebInt f x = s₀ * chebAverage m x f - s₀ * (chebAverage m x f - chebInt f x) := by ring
    rw [this]
    have : -(s₀ * (chebAverage m x f - chebInt f x)) ≤ |chebAverage m x f - chebInt f x| := by
      calc _ ≤ |s₀ * (chebAverage m x f - chebInt f x)| := neg_le_abs _
        _ = _ := by rw [abs_mul, habs, one_mul]
    linarith
  have h2 : C * x ^ (θ + ε₁ / 2) ≤ max C 0 * x ^ (θ + ε) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hxp (le_max_right _ _))
  nlinarith

/-! ## The doors for `Gcheb` -/

/-- `zetaReg` does not vanish at real points `t > 0`. -/
theorem zetaReg_real_ne_zero' {t : ℝ} (ht : 0 < t) : zetaReg (t : ℂ) ≠ 0 := by
  rcases le_or_gt 1 t with h1 | h1
  · exact zetaReg_ne_zero_of_one_le_re (by simpa using h1)
  · have hne : (t : ℂ) ≠ 1 := by exact_mod_cast h1.ne
    rw [zetaReg_of_ne hne]
    exact mul_ne_zero (sub_ne_zero.2 hne) (RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo ht h1)

theorem Gint_growth : ∀ y, 1 ≤ y → |Gint y| ≤ 24 * y ^ (5 / 4 : ℝ) := by
  intro y hy
  rw [← Gz_eq_Gint hy]
  have h := Gz_growth (1 / 4) (by norm_num) y hy
  norm_num at h ⊢; exact h

theorem chebInt_congr {f g : ℝ → ℝ} (hfg : ∀ y, 1 ≤ y → f y = g y) {x : ℝ} (hx : 1 ≤ x) :
    chebInt f x = chebInt g x := by
  unfold chebInt
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  rcases (sq_nonneg (Real.sin (φ / 2))).lt_or_eq with h | h
  · have : 1 ≤ x / Real.sin (φ / 2) ^ 2 := by rw [le_div_iff₀ h]; linarith [sin_half_sq_le_one φ]
    simp only [hfg _ this]
  · rw [← h]; simp

theorem chebInt_Gint {x : ℝ} (hx : 1 ≤ x) : chebInt Gint x = Gcheb x := by
  rw [Gcheb_eq_chebInt]; exact chebInt_congr (fun y hy => (Gz_eq_Gint hy).symm) hx

/-- **The Landau door for the Chebyshev average.** If for one sign `σ` and one `e > 0` there are `C, X₀` with
`σ · Gcheb(x) ≤ C x^e` for `x ≥ X₀`, then `ζ(s) ≠ 0` for `Re s > e`. The transform of `Gcheb` is that of `Gz` times
`W(s) = Γ(3/2 − s) Γ(1/2)/(π Γ(2 − s))`, holomorphic and zero-free on `Re s < 3/2`, minus a correction holomorphic
there; Landau's lemma is applied on the strip `e < Re s < 21/16`. On the proof path it is the one-sided door of the
average whose samples reach `x/sin²(π/(4m)) ≈ x m²`. -/
theorem zeta_ne_zero_of_Gcheb_bound (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he0 : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * Gcheb x ≤ C * x ^ e) :
    ∀ s : ℂ, e < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨C, X0, hC⟩ := hbound
  have hb : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * chebInt Gint x ≤ C * x ^ e :=
    ⟨C, max X0 1, fun x hx => by
      rw [chebInt_Gint (le_trans (le_max_right _ _) hx)]; exact hC x (le_trans (le_max_left _ _) hx)⟩
  obtain ⟨T, C', hTd, hTrel⟩ := cheb_landau continuous_Gint (by norm_num) Gint_growth (fun z => z * zetaReg z) Rg
    (differentiable_id.mul differentiable_zetaReg) differentiable_Rg 2 (fun z hz => rel_rG hz) σ hσ e he0
    (by linarith) (fun t ht _ => mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < t).ne')
      (zetaReg_real_ne_zero' (by linarith))) hb
  set U : Set ℂ := {z : ℂ | e < z.re ∧ z.re < 21 / 16} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hsU : s ∈ U := ⟨hs, by linarith⟩
  have hbne : ∀ z : ℂ, e < z.re → z - e ≠ 0 := by
    intro z hz h0; have := congrArg Complex.re h0; simp at this; linarith
  set c : ℂ := ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) with hc
  set q : ℂ → ℂ := fun z => ((c * z - 1) * ((σ : ℂ) * (z - e) * Wc z)
    - (z - 1) * ((C' : ℂ) * z + (σ : ℂ) * (z - e) * z * Ecor Gint z - (z - e) * z * T z))
      / ((σ : ℂ) * (z - e) * Wc z) with hq
  have hTc : ContinuousAt T s :=
    (hTd.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)).continuousAt
  have hs32 : {z : ℂ | z.re < 3 / 2} ∈ 𝓝 s :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (show s.re < 3 / 2 by linarith)
  have hWc : ContinuousAt Wc s := (differentiableOn_Wc.differentiableAt hs32).continuousAt
  have hEc : ContinuousAt (Ecor Gint) s :=
    ((differentiableOn_Ecor continuous_Gint (by norm_num) Gint_growth).differentiableAt hs32).continuousAt
  have hden : (σ : ℂ) * (s - e) * Wc s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ0 (hbne s hs)) (Wc_ne_zero (by linarith))
  have hqc : ContinuousAt q s := by
    refine ContinuousAt.div ?_ ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hWc) hden
    refine ContinuousAt.sub ?_ ?_
    · exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul
        ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hWc)
    · exact (continuousAt_id.sub continuousAt_const).mul
        (((continuousAt_const.mul continuousAt_id).add
          (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul continuousAt_id).mul hEc)).sub
          (((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul hTc))
  have hode : ∀ᶠ z in 𝓝 s, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hsU] with z hz
    have he := hTrel z hz.1 hz.2
    have hdz : (σ : ℂ) * (z - e) * Wc z ≠ 0 :=
      mul_ne_zero (mul_ne_zero hσ0 (hbne z hz.1)) (Wc_ne_zero (by linarith [hz.2]))
    have hsm : (z - 1) * Rg z = R0 z := by
      have := sub_smul_dslope R0 1 z
      rw [smul_eq_mul, R0_one, sub_zero] at this
      exact this
    simp only [R0] at hsm
    rw [← hc] at hsm
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hdz]
    linear_combination ((σ : ℂ) * (z - e) * Wc z) * hsm - (z - 1) * he
  intro hzero
  have hz0 : zetaReg s = 0 := by rw [zetaReg_of_ne hs1, hzero, mul_zero]
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (differentiable_zetaReg.analyticAt s) hqc hode hz0
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

/-- For `0 < θ < 1`, a one-sided bound `s₀ Gcheb(x) ≤ C x^θ` gives `ζ(s) ≠ 0` for `Re s > θ`. -/
theorem zetaLandauCheb (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ0 : 0 < θ) (_hθ1 : θ < 1)
    (hbound : ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ θ) :
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_Gcheb_bound s₀ hs₀ θ hθ0 hbound

/-- For `0 ≤ θ < 1`, a one-sided bound `s₀ Gcheb(x) ≤ C x^{θ+ε}` for every `ε > 0` gives
`ζ(s) ≠ 0` for `Re s > θ`. On the proof path it is the averaged door at every exponent, `θ = 1/2` included. -/
theorem zetaLandauChebEps (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ0 : 0 ≤ θ) (_hθ1 : θ < 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ (θ + ε)) :
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  set ε := (s.re - θ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  exact zeta_ne_zero_of_Gcheb_bound s₀ hs₀ (θ + ε) (by linarith) (hbound ε hε0) s (by rw [hε]; linarith)

/-- The midpoint error of `Gz`, in the form `avg_transfer` takes, with `A = 480`. -/
theorem Gz_approx (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (x : ℝ), 0 < m → 1 ≤ x →
    |chebAverage m x Gz - chebInt Gz x| ≤ A * x ^ (1 + δ) * (m : ℝ) ^ (2 * δ) * (1 + Real.log m) / m :=
  ⟨480, by norm_num, fun m x hm hx => (cheb_approx_gen Gz (by norm_num) hδ0.le hδ1 continuousOn_Gz_one
    (Gz_growth δ hδ0.le) (Gz_lip δ hδ0.le) hm hx).trans_eq (by ring)⟩

/-- **The door for the Chebyshev-weighted average.** For `0 ≤ θ < 1`: if
for one sign `s₀` and every `ε > 0` there are `C, x₀` such that every `x ≥ x₀` has some `m > 0` with
`m ≥ x^{1−θ−ε}` and `s₀ · chebAverage m x Gz ≤ C x^{θ+ε}`, then `ζ(s) ≠ 0` for `Re s > θ`. On the proof path it is the
finite Chebyshev quadrature of `Gz` read as a door: the bound is asked of `m` samples `Gz(x / sin²((2j+1)π/(4m)))`. -/
theorem zeta_ne_zero_of_chebAverage (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 - θ - ε) ≤ m ∧ s₀ * chebAverage m x Gz ≤ C * x ^ (θ + ε)) :
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 :=
  zetaLandauChebEps s₀ hs₀ θ hθ0 hθ1 (by
    have := avg_transfer Gz Gz_approx s₀ hs₀ θ hθ0 hbound
    simpa only [← Gcheb_eq_chebInt] using this)

/-- **RH from the Chebyshev-weighted average with about `√x` nodes.** If for one sign `s₀` and every `ε > 0` there
are `C, x₀` such that every `x ≥ x₀` has some `m ≥ x^{1/2−ε}` with `s₀ · chebAverage m x Gz ≤ C x^{1/2+ε}`, then the
Riemann hypothesis. On the proof path it is the Chebyshev quadrature form of the `Gz` door. -/
theorem riemannHypothesis_of_chebAverage (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      ∃ m : ℕ, 0 < m ∧ x ^ (1 / 2 - ε) ≤ m ∧ s₀ * chebAverage m x Gz ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    zeta_ne_zero_of_chebAverage s₀ hs₀ (1 / 2) (by norm_num) (by norm_num) (fun ε hε => ?_) s hs
  obtain ⟨C, x₀, hC⟩ := hbound ε hε
  refine ⟨C, x₀, fun x hx => ?_⟩
  rw [show (1 : ℝ) - 1 / 2 - ε = 1 / 2 - ε by ring]
  exact hC x hx

/-- **RH from a one-sided bound on `Gcheb`.** -/
theorem riemannHypothesis_of_Gcheb_bound (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → s₀ * Gcheb x ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    zetaLandauChebEps s₀ hs₀ (1 / 2) (by norm_num) (by norm_num) hbound s hs

end RH.GzCheb

#print axioms RH.GzCheb.chebNode_mean
#print axioms RH.GzCheb.sin_half_sq_mean
#print axioms RH.GzCheb.semicircle_mass
#print axioms RH.GzCheb.Gcheb_half_angle
#print axioms RH.GzCheb.cheb_approx_gen
#print axioms RH.GzCheb.cheb_weight_approx
#print axioms RH.GzCheb.nonneg_mellin_integrable_of_strip
#print axioms RH.GzCheb.Wint_eq_Wc
#print axioms RH.GzCheb.tailMellin_ra
#print axioms RH.GzCheb.differentiableOn_Ecor
#print axioms RH.GzCheb.cheb_landau
#print axioms RH.GzCheb.avg_transfer
#print axioms RH.GzCheb.zeta_ne_zero_of_Gcheb_bound
#print axioms RH.GzCheb.zetaLandauCheb
#print axioms RH.GzCheb.zetaLandauChebEps
#print axioms RH.GzCheb.zeta_ne_zero_of_chebAverage
#print axioms RH.GzCheb.riemannHypothesis_of_chebAverage
#print axioms RH.GzCheb.riemannHypothesis_of_Gcheb_bound
