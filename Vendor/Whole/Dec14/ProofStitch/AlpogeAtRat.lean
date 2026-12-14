import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Dec13.AlpogeStatements.Compare

/-!
# Alpöge's ERH statement at `ℚ`, from OpenAI's theorem

Alpöge's `ExtendedRiemannHypothesis.Statement` asks, for every number field `F`, an entire `Z` with `Z = (s − 1) ζ_F` on
`Re s > 1` and every zero with `Re s > 0` on `Re s = ½`. With OpenAI's `CriticalLine` it is exactly `NoZeroRightOfOne`
(`RH.ProofStitch.alpogeERH_iff_noZeroRightOfOne`). At `F = ℚ` that part holds:
* OpenAI's continuation `g` is `(s − 1) ζ(s)` off `s = 1` (`eq_sub_one_mul_riemannZeta`, by the identity theorem on
  `ℂ ∖ {1}`);
* Mathlib's `riemannZeta_ne_zero_of_one_le_re` excludes zeros on `Re s ≥ 1`, and OpenAI's `g 1 ≠ 0` covers `s = 1`.

So Alpöge's statement holds at `ℚ` (`alpogeERH_at_rat`), as does `NoZeroRightOfOne` at `ℚ` (`noZeroRightOfOne_rat`).
-/

set_option autoImplicit false

open NumberField

namespace RH.ProofStitch

/-- **OpenAI's continuation at `ℚ` is `(s − 1) ζ(s)`.** An entire `g` with `g = (s − 1) ζ_ℚ` on `Re s > 1` equals
`(s − 1) ζ(s)` at every `s ≠ 1`. -/
theorem eq_sub_one_mul_riemannZeta {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (heq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta ℚ s) {s : ℂ} (hs : s ≠ 1) :
    g s = (s - 1) * riemannZeta s := by
  set U : Set ℂ := {1}ᶜ with hU
  have hUo : IsOpen U := isOpen_compl_singleton
  have hUc : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hf : AnalyticOnNhd ℂ g U := fun z _ => hg.analyticAt z
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hev : g =ᶠ[nhds (2 : ℂ)] fun z : ℂ => (z - 1) * riemannZeta z := by
    have hO : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [heq z hz, RH.OpenAIERH.dedekindZeta_rat z hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hF hUc h2 hev (show s ∈ U from hs)

/-- **Alpöge's ERH statement at `ℚ`.** There is an entire `Z` with `Z = (s − 1) ζ_ℚ` on `Re s > 1` and every zero with
`Re s > 0` on `Re s = ½`. On the proof path: OpenAI's theorem proves the `F = ℚ` instance of Alpöge's
`ExtendedRiemannHypothesis.Statement`, which his list states as an open claim. -/
theorem alpogeERH_at_rat :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta ℚ s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2) := by
  obtain ⟨g, hd, h1, heq, hz⟩ := RH.OpenAIERH.dedekindZeta_criticalLine ℚ
  refine ⟨g, hd, heq, fun s h0 hs => ?_⟩
  by_cases hlt : s.re < 1
  · exact hz s h0 hlt hs
  · exfalso
    have hle : 1 ≤ s.re := not_lt.1 hlt
    by_cases h1s : s = 1
    · subst h1s
      exact h1 hs
    · rw [eq_sub_one_mul_riemannZeta hd heq h1s] at hs
      rcases mul_eq_zero.1 hs with h | h
      · exact h1s (sub_eq_zero.1 h)
      · exact riemannZeta_ne_zero_of_one_le_re hle h

/-- **`NoZeroRightOfOne` at `ℚ`.** No entire continuation of `(s − 1) ζ_ℚ` vanishes on `Re s ≥ 1`. -/
theorem noZeroRightOfOne_rat (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    (hZeq : ∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta ℚ s) (s : ℂ) (hs : 1 ≤ s.re) : Z s ≠ 0 := by
  obtain ⟨g, hd, h1, heq, -⟩ := RH.OpenAIERH.dedekindZeta_criticalLine ℚ
  have hE : Z = g := RH.AlpogeStatements.eq_of_eq_on_re_gt_one hZ hd (fun t ht => by rw [hZeq t ht, heq t ht])
  subst hE
  intro h0
  by_cases h1s : s = 1
  · subst h1s
    exact h1 h0
  · rw [eq_sub_one_mul_riemannZeta hZ heq h1s] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact h1s (sub_eq_zero.1 h)
    · exact riemannZeta_ne_zero_of_one_le_re hs h

end RH.ProofStitch
