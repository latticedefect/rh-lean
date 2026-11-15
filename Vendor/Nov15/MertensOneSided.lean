-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door): the module laid out at Gate A as Plans.Nov15.MertensOneSided, minus the
-- declarations frozen in ['Def_MertensOneSided'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit62. Do not edit; regenerate.
import Vendor.Nov15.OneSidedGeneral
import Theorems.Thm_RH_Thesis_MoebiusDoor_moebiusIntegral_eq_LSeries
import Theorems.Thm_RH_Thesis_MoebiusDoor_mertens_abs_le
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Definitions.Def_MertensOneSided

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305 RH.Thesis.MoebiusDoor

/-- A measurable function bounded by a monotone function on `x > 1` is locally integrable there. -/
lemma locallyIntegrableOn_of_bound_vendored {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ → ℝ) (hB : Monotone B)
    (hfb : ∀ x : ℝ, 1 < x → |f x| ≤ B x) : LocallyIntegrableOn f (Ioi 1) := by
  intro x hx
  have hx1 : (1 : ℝ) < x := hx
  refine ⟨Ioo 1 (x + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx1 (by linarith)), ?_⟩
  refine Measure.integrableOn_of_bounded (M := B (x + 1)) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs]
  exact (hfb y hy.1).trans (hB hy.2.le)




lemma measurable_mertens_vendored : Measurable (fun x : ℝ => (mertens x : ℝ)) :=
  (measurable_from_nat (f := fun n : ℕ =>
    ((∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k : ℤ) : ℝ))).comp Nat.measurable_floor

lemma measurable_mertensReader_vendored : Measurable mertensReader :=
  measurable_mertens_vendored.mul (measurable_id.pow_const _)

lemma abs_mertensReader_le_vendored {x : ℝ} (hx : 1 ≤ x) : |mertensReader x| ≤ x ^ (1 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  unfold mertensReader
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  calc |(mertens x : ℝ)| * x ^ (-(1 / 2 : ℝ)) ≤ x * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mertens_abs_le hx) (Real.rpow_pos_of_pos hx0 _).le
    _ = x ^ (1 / 2 : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx0]
        norm_num

lemma locallyIntegrableOn_mertensReader_vendored : LocallyIntegrableOn mertensReader (Ioi 1) := by
  refine locallyIntegrableOn_of_bound_vendored measurable_mertensReader_vendored (fun x => max x 1) ?_ ?_
  · intro a b hab
    exact max_le_max hab le_rfl
  · intro x hx
    have h1 := abs_mertensReader_le_vendored hx.le
    have h2 : x ^ (1 / 2 : ℝ) ≤ x := by
      calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
        _ = x := Real.rpow_one x
    exact h1.trans (h2.trans (le_max_left _ _))

lemma integrableOn_tailFun_mertensReader_vendored :
    IntegrableOn (tailFun mertensReader ((2 : ℝ) : ℂ)) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos)
    (aesm_tailFun_vendored _ locallyIntegrableOn_mertensReader_vendored.aestronglyMeasurable _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [norm_tailFun_vendored _ _ hx0, Complex.ofReal_re]
  calc x ^ (-(2 : ℝ) - 1 / 2) * |mertensReader x|
      ≤ x ^ (-(2 : ℝ) - 1 / 2) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (abs_mertensReader_le_vendored hx1.le) (Real.rpow_pos_of_pos hx0 _).le
    _ = x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num

/-- `s · zetaReg(s) · ∫₁^∞ x^(−s−1) M(x) dx = s − 1` for `Re s > 1`: the transform of `M` is `1/(s ζ(s))`. -/
theorem mertensReader_rel_vendored {s : ℂ} (hs : 1 < s.re) :
    s * zetaReg s * tailMellin mertensReader s = s - 1 := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hT : s * tailMellin mertensReader s = moebiusIntegral s := by
    unfold tailMellin moebiusIntegral
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    simp only [mertensReader]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le, Complex.ofReal_intCast,
      mul_comm ((mertens x : ℂ)), ← mul_assoc, ← Complex.cpow_add _ _ hx', mul_comm]
    congr 2
    push_cast
    ring
  have hL : riemannZeta s * moebiusIntegral s = 1 := by
    rw [moebiusIntegral_eq_LSeries hs, ← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  rw [zetaReg_of_ne hs1]
  calc s * ((s - 1) * riemannZeta s) * tailMellin mertensReader s
      = (s - 1) * (riemannZeta s * (s * tailMellin mertensReader s)) := by ring
    _ = s - 1 := by rw [hT, hL, mul_one]

/-- **One sign of `M(x)` at one exponent gives a zero-free half-plane**: if `σ · M(x) ≤ C · x^(½ + e)` for all large `x`,
then `ζ ≠ 0` on `Re s > ½ + e`. Proof path: the one-sided form of the Mertens door. -/
theorem zeta_ne_zero_of_oneSided_mertens_exponent_vendored (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := X1 ^ (1 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hone : ∀ x : ℝ, 1 < x → σ * mertensReader x ≤ max C K * x ^ e := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    rcases le_or_gt X0 x with hX | hX
    · have h1' := hC x hX
      have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * mertensReader x = (σ * (mertens x : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
            unfold mertensReader; ring
        _ ≤ (C * x ^ (1 / 2 + e)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1' hp.le
        _ = C * x ^ e := by
            rw [mul_assoc, ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * mertensReader x ≤ |σ * mertensReader x| := le_abs_self _
        _ = |mertensReader x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ x ^ (1 / 2 : ℝ) := abs_mertensReader_le_vendored hx.le
        _ ≤ K := Real.rpow_le_rpow hx0.le hxX1 (by norm_num)
        _ ≤ K * x ^ e := le_mul_of_one_le_right hK0 hxe
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hz := zetaReg_ne_zero_of_oneSided_inverse_vendored mertensReader (fun z => z) (fun z => z - 1)
    differentiable_id (differentiable_id.sub_const _)
    (fun t ht => Complex.ofReal_ne_zero.mpr (by linarith)) locallyIntegrableOn_mertensReader_vendored 2
    integrableOn_tailFun_mertensReader_vendored (fun z hz => mertensReader_rel_vendored (by linarith)) σ hσ e (max C K) he hone
    s hs (sub_ne_zero.mpr hs1)
  rw [zetaReg_of_ne hs1] at hz
  exact right_ne_zero_of_mul hz

/-- **The one-sided Mertens door.** If for one sign `σ = ±1` and every `ε > 0`, `σ · M(x) ≤ C · x^(½ + ε)` for all large
`x`, then RH. Proof path: `rh_of_mertensSqrt` with its two-sided bound replaced by one sign. -/
theorem riemannHypothesis_of_oneSided_mertens_vendored (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * (mertens x : ℝ) ≤ C * x ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => ?_)
  exact zeta_ne_zero_of_oneSided_mertens_exponent_vendored σ hσ ((s.re - 1 / 2) / 2) (by linarith)
    (hbound _ (by linarith)) s (by linarith)

end RH.OneSided
