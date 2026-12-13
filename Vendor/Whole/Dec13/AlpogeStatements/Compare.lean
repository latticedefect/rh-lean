import Vendor.Whole.Dec13.AlpogeStatements.ExtendedRiemannHypothesis
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors

/-!
# Alpöge's ERH against OpenAI's and against our RH root

Alpöge's `ExtendedRiemannHypothesis.Statement` asks, for every number field `F`, an entire `Z` with
`Z s = (s − 1) ζ_F(s)` on `Re s > 1` and every zero with `Re s > 0` on `Re s = ½`. OpenAI's `CriticalLine` (our copy,
`RH.OpenAIERH.CriticalLine`) asks such a `g` with `g 1 ≠ 0` and only the zeros in the strip `0 < Re s < 1` on the line.

- `criticalLine_of_alpoge`: Alpöge's statement implies OpenAI's. `Z 1 ≠ 0` because `s = 1` has `Re s = 1 > 0` and is off
  the line.
- `riemannHypothesis_of_alpoge`: so it implies Mathlib's `RiemannHypothesis`, through `CriticalLine.riemannHypothesis`.
- `eq_of_eq_on_re_gt_one`: two entire functions equal on `Re s > 1` are equal (the identity theorem).
- `noZeroRightOfOne_of_alpoge`: Alpöge's statement gives `NoZeroRightOfOne`, no zero on `Re s ≥ 1` of any entire
  continuation of `(s − 1) ζ_K`.
- `alpoge_of_criticalLine`, `alpoge_iff`: Alpöge's statement is exactly `CriticalLine ∧ NoZeroRightOfOne`.
-/

set_option autoImplicit false

namespace RH.AlpogeStatements

open NumberField

/-- No entire continuation of `(s − 1) ζ_K` vanishes on `Re s ≥ 1`, for any number field `K`. -/
def NoZeroRightOfOne : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), Differentiable ℂ Z →
    (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) → ∀ s : ℂ, 1 ≤ s.re → Z s ≠ 0

/-- Alpöge's ERH implies OpenAI's `CriticalLine`. -/
theorem criticalLine_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) : RH.OpenAIERH.CriticalLine := by
  intro K _ _
  obtain ⟨Z, hd, heq, hz⟩ := h K
  refine ⟨Z, hd, fun h1 => ?_, heq, fun s h0 _ hs => hz s h0 hs⟩
  have := hz 1 (by norm_num) h1
  norm_num at this

/-- Alpöge's ERH implies Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) : RiemannHypothesis :=
  RH.OpenAIERH.CriticalLine.riemannHypothesis (criticalLine_of_alpoge h)

/-- Two entire functions equal on `Re s > 1` are equal. -/
theorem eq_of_eq_on_re_gt_one {Z Z' : ℂ → ℂ} (hZ : Differentiable ℂ Z) (hZ' : Differentiable ℂ Z')
    (h : ∀ s : ℂ, 1 < s.re → Z s = Z' s) : Z = Z' := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hev : Z =ᶠ[nhds (2 : ℂ)] Z' := Filter.eventually_of_mem (hU.mem_nhds h2) (fun s hs => h s hs)
  funext s
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hZ.analyticAt x)
    (fun x _ => hZ'.analyticAt x) isPreconnected_univ (Set.mem_univ 2) hev (Set.mem_univ s)

/-- Alpöge's ERH implies that no entire continuation of `(s − 1) ζ_K` vanishes on `Re s ≥ 1`. -/
theorem noZeroRightOfOne_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) : NoZeroRightOfOne := by
  intro K _ _ Z hZ hZeq s hs hzero
  obtain ⟨Z₀, hd, heq, hz⟩ := h K
  have hE : Z = Z₀ := eq_of_eq_on_re_gt_one hZ hd (fun t ht => by rw [hZeq t ht, heq t ht])
  have := hz s (by linarith) (by rw [← hE]; exact hzero)
  linarith

/-- OpenAI's `CriticalLine` with `NoZeroRightOfOne` gives Alpöge's ERH. -/
theorem alpoge_of_criticalLine (hC : RH.OpenAIERH.CriticalLine) (hN : NoZeroRightOfOne) :
    Alpoge.ExtendedRiemannHypothesis.Statement := by
  intro K _ _
  obtain ⟨g, hd, _, heq, hz⟩ := hC K
  refine ⟨g, hd, heq, fun s h0 hs => ?_⟩
  by_cases h1 : s.re < 1
  · exact hz s h0 h1 hs
  · exact absurd hs (hN K g hd heq s (not_lt.mp h1))

/-- **Alpöge's ERH is OpenAI's `CriticalLine` together with no zero on `Re s ≥ 1`.** -/
theorem alpoge_iff :
    Alpoge.ExtendedRiemannHypothesis.Statement ↔ RH.OpenAIERH.CriticalLine ∧ NoZeroRightOfOne :=
  ⟨fun h => ⟨criticalLine_of_alpoge h, noZeroRightOfOne_of_alpoge h⟩, fun h => alpoge_of_criticalLine h.1 h.2⟩

end RH.AlpogeStatements
