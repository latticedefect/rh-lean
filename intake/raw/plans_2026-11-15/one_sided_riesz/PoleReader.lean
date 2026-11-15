-- rh-lean's own (2026-11-15; Tom: "keep working on it", "Go on"). The pole-compensated sharp error `errP x = ψ(x) − x`
-- and its dilation averages. `errP` differs from `err0 x = ψ(x) − ⌊x⌋` by the fractional part, so the one-sided door for
-- dilation averages of `err0` (`DilationDoor`) gives the same door for `errP` (`zeta_ne_zero_of_oneSided_dilAvgP`).
-- `errP` is the error the Weil form's far pairing reads: for a `C¹` function `F` supported in `[c, d]`, `1 < c`,
-- `Σ_n Λ(n) F(n) − ∫ F = −∫ errP · F′` exactly (`sum_vonMangoldt_sub_integral`: Abel summation and one integration by
-- parts), with no Euler–Maclaurin term. Intake only: not built, not in the DAG.
import DilationDoor

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- The pole-compensated sharp error `ψ(x) − x`. -/
def errP (x : ℝ) : ℝ := (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k) - x

lemma errP_eq (x : ℝ) : errP x = err0 x - (x - (⌊x⌋₊ : ℝ)) := by
  unfold errP err0
  rw [Finset.sum_sub_distrib]
  simp

lemma measurable_floorCast : Measurable (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ)) :=
  (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp Nat.measurable_floor

lemma measurable_errP : Measurable errP := by
  have h : errP = fun x => err0 x - (x - ((⌊x⌋₊ : ℕ) : ℝ)) := funext errP_eq
  rw [h]
  exact measurable_err0.sub (measurable_id.sub measurable_floorCast)

lemma frac_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - ((⌊x⌋₊ : ℕ) : ℝ) := sub_nonneg.mpr (Nat.floor_le hx)

lemma frac_le_one (x : ℝ) : x - ((⌊x⌋₊ : ℕ) : ℝ) ≤ 1 := by
  have := Nat.lt_floor_add_one x
  linarith

/-- The pole-compensated error averaged over dilations. -/
def dilAvgP (k : ℝ → ℝ) (w x : ℝ) : ℝ := ∫ u in (1 : ℝ)..w, errP (x * u) * k u

/-- A measurable function bounded on `(a, b]` is interval integrable. -/
lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hf : Measurable f) {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ u ∈ Ioc a b, |f u| ≤ B) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := B) (by simp) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs]
  exact hB u hu

/-- The two dilation averages differ by a bounded term: `|dilAvgP − dilAvg| ≤ Kb`. -/
lemma abs_dilAvgP_sub_le (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {Kb : ℝ}
    (hKb : ∀ u ∈ Icc (1 : ℝ) w, |k u| ≤ Kb) (hKb0 : 0 ≤ Kb) {x : ℝ} (hx : 1 ≤ x) :
    |dilAvgP k w x - dilAvg k w x| ≤ Kb := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hm0 : Measurable (fun u : ℝ => err0 (x * u) * k u) :=
    (measurable_err0.comp (measurable_const.mul measurable_id)).mul hk.measurable
  have hmf : Measurable (fun u : ℝ => (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u) :=
    ((measurable_const.mul measurable_id).sub
      (measurable_floorCast.comp (measurable_const.mul measurable_id))).mul hk.measurable
  have hfb : ∀ u ∈ Ioc (1 : ℝ) w, |(x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u| ≤ Kb := by
    intro u hu
    have hxu : (0 : ℝ) ≤ x * u := mul_nonneg hx0 (by linarith [hu.1])
    rw [abs_mul, abs_of_nonneg (frac_nonneg hxu)]
    calc (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * |k u| ≤ 1 * Kb :=
          mul_le_mul (frac_le_one _) (hKb u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) zero_le_one
      _ = Kb := one_mul _
  have hi0 : IntervalIntegrable (fun u : ℝ => err0 (x * u) * k u) volume 1 w := by
    refine intervalIntegrable_of_bound hm0 hw1.le (B := 4 * x ^ 2 * Kb) (fun u hu => ?_)
    have hxu : (0 : ℝ) ≤ x * u := mul_nonneg hx0 (by linarith [hu.1])
    have hu4 : u ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
    rw [abs_mul]
    refine mul_le_mul ?_ (hKb u ⟨hu.1.le, hu.2⟩) (abs_nonneg _) (by positivity)
    calc |err0 (x * u)| ≤ (x * u) ^ 2 := abs_err0_le hxu
      _ = x ^ 2 * u ^ 2 := by ring
      _ ≤ x ^ 2 * 4 := mul_le_mul_of_nonneg_left hu4 (sq_nonneg _)
      _ = 4 * x ^ 2 := by ring
  have hif : IntervalIntegrable (fun u : ℝ => (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u) volume 1 w :=
    intervalIntegrable_of_bound hmf hw1.le hfb
  have hdiff : dilAvgP k w x - dilAvg k w x
      = -∫ u in (1 : ℝ)..w, (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u := by
    unfold dilAvgP dilAvg
    rw [← intervalIntegral.integral_sub (by
      have h : (fun u : ℝ => errP (x * u) * k u)
          = fun u => err0 (x * u) * k u - (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u := by
        funext u
        rw [errP_eq]
        ring
      rw [h]
      exact hi0.sub hif) hi0, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    simp only [errP_eq]
    ring
  rw [hdiff, abs_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := w)
    (f := fun u : ℝ => (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u) (C := Kb) (fun u hu => by
      rw [Set.uIoc_of_le hw1.le] at hu
      rw [Real.norm_eq_abs]
      exact hfb u hu)
  rw [Real.norm_eq_abs] at h
  have hw : |w - 1| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  calc |∫ u in (1 : ℝ)..w, (x * u - ((⌊x * u⌋₊ : ℕ) : ℝ)) * k u| ≤ Kb * |w - 1| := h
    _ ≤ Kb * 1 := mul_le_mul_of_nonneg_left hw hKb0
    _ = Kb := mul_one _

/-- **The dilation-average door for `ψ(x) − x`.** For a continuous weight `k` on `[1, w]`, `1 < w < 2`, one sign and one
exponent `e > 0`: if `σ · dilAvgP k w x ≤ C · x^(½ + e)` for all large `x`, then `ζ(s) ≠ 0` wherever `Re s > ½ + e` and
`dilMult k w s ≠ 0`. Proof path: the reader of the Weil form's far pairing is a dilation average of `ψ(x) − x`. -/
theorem zeta_ne_zero_of_oneSided_dilAvgP (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (hbound : ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * dilAvgP k w x ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) (hK : dilMult k w s ≠ 0) : riemannZeta s ≠ 0 := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_bound_k k hk w
  obtain ⟨C, X0, hC⟩ := hbound
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  refine zeta_ne_zero_of_oneSided_dilAvg k hk w hw1 hw2 σ hσ e he
    ⟨C + Kb, max X0 1, fun x hx => ?_⟩ s hs hK
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hX0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hd := abs_dilAvgP_sub_le k hk w hw1 hw2 hKb hKb0 hx1
  have hpow : 1 ≤ x ^ (1 / 2 + e) := Real.one_le_rpow hx1 (by linarith)
  have h1 : σ * (dilAvg k w x - dilAvgP k w x) ≤ Kb := by
    calc σ * (dilAvg k w x - dilAvgP k w x) ≤ |σ * (dilAvg k w x - dilAvgP k w x)| := le_abs_self _
      _ = |dilAvgP k w x - dilAvg k w x| := by rw [abs_mul, habsσ, one_mul, abs_sub_comm]
      _ ≤ Kb := hd
  calc σ * dilAvg k w x = σ * dilAvgP k w x + σ * (dilAvg k w x - dilAvgP k w x) := by ring
    _ ≤ C * x ^ (1 / 2 + e) + Kb := add_le_add (hC x hX0) h1
    _ ≤ C * x ^ (1 / 2 + e) + Kb * x ^ (1 / 2 + e) := by
        have := mul_le_mul_of_nonneg_left hpow hKb0
        linarith
    _ = (C + Kb) * x ^ (1 / 2 + e) := by ring

end RH.OneSided

#print axioms RH.OneSided.abs_dilAvgP_sub_le
#print axioms RH.OneSided.zeta_ne_zero_of_oneSided_dilAvgP
