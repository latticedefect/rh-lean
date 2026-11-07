-- VENDORED from intake/raw/plans_2026-11-03/screw/Screw.lean@7865a33b (whole file; commit 7865a33b, Suzuki: RH iff Psi >= 0): the module laid out at Gate A as Plans.Nov03.Screw, minus the
-- declarations frozen in ['Def_RH_Triangle_Screw'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Triangle_Screw

/-!
# Suzuki's screw function in the repo's normalisation (2026-11-03)

Tom: "so do it" (after the planner found M. Suzuki, *Aspects of the screw function corresponding to the Riemann zeta
function*, arXiv:2206.03682: RH ⟺ Ψ(t) ≥ 0 for all t (Thm 1.7) ⟺ Ψ = O(1) (Thm 1.6); Ψ(t) = W(Δ_t), Δ_t the tent).

Here `Psi t = ½ · weilForm (eᵗ) (box of half-width t/2)` term by term (hand check: 2M₀² = 8(e^{t/2}+e^{−t/2}−2); the
archimedean integral of the Fejér kernel against `k = k(0) + Σ termK` gives `(t/2)k(0) + ¼Σ(1 − e^{−2A t})/A²`,
`A = k + ¼`; the comb gives the ramps `Λ(n) n^{−1/2}(t − log n)`). The box is not a smooth `IsWindow`, so that identity is
not yet a Lean theorem. Proved: `Psi_zero`, `lerch_summable`, `arch_series`. Numerics (receipt `2026-11-03_screw_psi`):
`Ψ ∈ [0.016, 0.069]` on `0 < t ≤ 14`, oscillating about `Σ_ρ 1/γ² ≈ 0.046`, as RH predicts. Intake (not built).
-/

open Real RH.Thesis ArithmeticFunction

namespace RH.Screw










theorem Psi_zero_vendored : Psi 0 = 0 := by
  simp [Psi, Cconst]; norm_num

lemma lerch_summable_vendored {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun k : ℕ => z ^ k / ((k : ℝ) + 1 / 4) ^ 2) := by
  have hb : Summable (fun k : ℕ => 16 / ((k : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr this
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left 16
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hb
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hzk : z ^ k ≤ 1 := pow_le_one₀ hz0 hz1
  have hpos : (0:ℝ) < ((k:ℝ) + 1/4) ^ 2 := by positivity
  calc z ^ k / ((k : ℝ) + 1 / 4) ^ 2 ≤ 1 / ((k : ℝ) + 1 / 4) ^ 2 := by
        exact div_le_div_of_nonneg_right hzk hpos.le
    _ ≤ 16 / ((k : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ hpos (by positivity)]; nlinarith

/-- **The archimedean part as a sum of saturating pieces** (`t ≥ 0`). -/
theorem arch_series_vendored {t : ℝ} (ht : 0 ≤ t) :
    1 / 4 * (Cconst - exp (-t / 2) * lerch (exp (-2 * t))) =
      1 / 4 * ∑' k : ℕ, (1 - exp (-2 * ((k : ℝ) + 1 / 4) * t)) / ((k : ℝ) + 1 / 4) ^ 2 := by
  have hz0 : 0 ≤ exp (-2 * t) := (exp_pos _).le
  have hz1 : exp (-2 * t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hs1 := lerch_summable_vendored (z := 1) zero_le_one le_rfl
  have hs2 := lerch_summable_vendored hz0 hz1
  have key : ∀ k : ℕ, (1 - exp (-2 * ((k : ℝ) + 1 / 4) * t)) / ((k : ℝ) + 1 / 4) ^ 2 =
      (1:ℝ) ^ k / ((k : ℝ) + 1 / 4) ^ 2 - exp (-t / 2) * (exp (-2 * t) ^ k / ((k : ℝ) + 1 / 4) ^ 2) := by
    intro k
    rw [← Real.exp_nat_mul, ← mul_div_assoc, ← Real.exp_add, one_pow]
    ring_nf
  simp_rw [key]
  rw [hs1.tsum_sub (hs2.mul_left _), tsum_mul_left]
  rfl

/-- **Suzuki's criterion, named** (arXiv:2206.03682 Thm 1.7, cited, not proved here): RH ⟺ `Ψ ≥ 0` on `[0, ∞)`. -/
def SuzukiCriterion : Prop := RiemannHypothesis ↔ ∀ t : ℝ, 0 ≤ t → 0 ≤ Psi t

end RH.Screw
