-- VENDORED from intake/raw/plans_2026-11-07/zq_switch/GoldenRH.lean@8ffc9165 (whole file, sealed as it is; source sha256 809b51fe5ca02ba4352a1504fc25c673a03597da5bbbdff88ced9febb328df7f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Golden_zeta_ne_zero_of_goldenRH

/-!
# GoldenRH: the golden field's prime comb is empty below level 4

Tom: "Yes, GoldenRH", "23 is the leech".

The sealed door `RH.Golden.zeta_ne_zero_of_goldenRH` takes `GoldenRH`: `ζ(s) L(χ₅, s) ≠ 0` on `Re s > ½`, the Dedekind zeta of
`ℚ(√5)`, whose unit is `φ`. Its prime comb has the weights `Λ(n)(1 + χ₅(n))` (`goldenWeight`). The primes `2` and `3` are inert in
`ℚ(√5)` (`χ₅(2) = χ₅(3) = −1`), so they enter only at the norms `4` and `9`: `goldenWeight 2 = goldenWeight 3 = 0`,
`goldenWeight 4 = 2 log 2`. On a level-`x` window with `x ≤ 4` the golden comb reads nothing (`goldenComb_eq_zero`), so the golden
Weil form (`goldenWeilForm`: the pole term, the kernel `2k + log 5` of `Γ_ℝ(s)²` and the conductor `5`, minus the golden comb) is
purely archimedean there (`goldenWeilForm_le_four`). Compare `ζ` alone: the prime `2` enters at `log 2`, at level `2`.
That this form's photon-free positivity at every level is `GoldenRH` is the Weil criterion for `ζ · L(χ₅)`, which is not in Lean.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/GoldenRH.lean`.
Checked with `lake env lean` at the pin: every theorem below depends on at most `[propext, Classical.choice, Quot.sound]`.
-/

open RH.Thesis
open scoped ArithmeticFunction

namespace RH.ZQSwitch.GoldenRH

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The prime weight of `ζ · L(χ₅)`: `Λ(n)(1 + χ₅(n))`, with `χ₅ = (·/5)`. -/
noncomputable def goldenWeight (n : ℕ) : ℝ := Λ n * (1 + (quadraticChar (ZMod 5) (n : ZMod 5) : ℝ))

/-- `2` is inert in `ℚ(√5)`: `goldenWeight 2 = 0`. -/
theorem goldenWeight_two : goldenWeight 2 = 0 := by
  unfold goldenWeight
  have : quadraticChar (ZMod 5) ((2 : ℕ) : ZMod 5) = -1 := by decide
  rw [this]; push_cast; ring

/-- `3` is inert in `ℚ(√5)`: `goldenWeight 3 = 0`. -/
theorem goldenWeight_three : goldenWeight 3 = 0 := by
  unfold goldenWeight
  have : quadraticChar (ZMod 5) ((3 : ℕ) : ZMod 5) = -1 := by decide
  rw [this]; push_cast; ring

/-- The first golden prime weight is at the norm `4` of the inert prime `2`: `goldenWeight 4 = 2 log 2`. -/
theorem goldenWeight_four : goldenWeight 4 = 2 * Real.log 2 := by
  unfold goldenWeight
  have : quadraticChar (ZMod 5) ((4 : ℕ) : ZMod 5) = 1 := by decide
  rw [this, show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  push_cast; ring

/-- The golden prime comb `∑_{n ≤ x} Λ(n)(1 + χ₅(n)) n^{−1/2} A_g(log n)`. -/
noncomputable def goldenComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, goldenWeight n / Real.sqrt n * autocorr g (Real.log n)

/-- **The golden comb is empty below level 4**: on a level-`x` window with `1 < x ≤ 4`, `goldenComb x g = 0`. -/
theorem goldenComb_eq_zero {x : ℝ} (hx : 1 < x) (hx4 : x ≤ 4) {g : ℝ → ℝ} (hg : IsWindow x g) : goldenComb x g = 0 := by
  unfold goldenComb
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hn.2
  have hn4 : n ≤ 4 := by exact_mod_cast hnx.trans hx4
  obtain ⟨hn1, -⟩ := hn
  interval_cases n
  · simp [goldenWeight, ArithmeticFunction.vonMangoldt_apply_one]
  · rw [goldenWeight_two]; simp
  · rw [goldenWeight_three]; simp
  · have hA : autocorr g (Real.log ((4 : ℕ) : ℝ)) = 0 := by
      rcases hx4.lt_or_eq with h | h
      · exact RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg
          (by push_cast; exact Real.log_lt_log (by linarith) h)
      · subst h; push_cast; exact RH.Stitch.B2.autocorr_endpoint_zero (by norm_num) hg
    rw [hA, mul_zero]

/-- **The golden Weil form at level `x`**: `2M₀² + (1/π)∫₀^∞ ĝ² (2k + log 5) − 2 · goldenComb x g`, the explicit-formula form of
`ζ · L(χ₅)` (archimedean factor `Γ_ℝ(s)²`, conductor `5`, one pole from `ζ`). -/
noncomputable def goldenWeilForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (2 * archKernel τ + Real.log 5))
    - 2 * goldenComb x g

/-- **Below level 4 the golden Weil form is purely archimedean**: `goldenWeilForm x g = 2M₀² + (1/π)∫ ĝ² (2k + log 5)` on every
level-`x` window, `1 < x ≤ 4`. -/
theorem goldenWeilForm_le_four {x : ℝ} (hx : 1 < x) (hx4 : x ≤ 4) {g : ℝ → ℝ} (hg : IsWindow x g) :
    goldenWeilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (2 * archKernel τ + Real.log 5)) := by
  unfold goldenWeilForm; rw [goldenComb_eq_zero hx hx4 hg]; ring

end RH.ZQSwitch.GoldenRH
