import RHClose.LambdaWeld

/-!
# RHClose.OpenAIStrip — OpenAI's quasi-Riemann theorem on the de Bruijn–Newman ladder (2026-10-20)

OpenAI (openai/math entry 003, Lean 4.34.1) proves `riemannZeta s ≠ 0` for `7/8 < Re s`. In the fork
`openai-math`, branch `thesis-bridge`, `OAI.Bridge.DeBruijnLadder.zeros_near_line` turns it, with the
functional equation, into `|Re ρ − ½| ≤ 3/8` for every nontrivial zero (no hypothesis; standard axioms).
That tree is on Lean 4.34.1 and this one on 4.28, so the strip enters here as `Strip38`, the exact
statement proved there.

* `lambda_le_of_strip` — a strip `Δ` gives `Λ ≤ Δ²/2` (`LambdaWeld.lambda_le_of_zeros_near_line`);
* **`lambda_le_openai`** — OpenAI's strip gives `Λ ≤ 9/128`, below this tree's unconditional `⅛ = 16/128`
  (`DeBruijnStrip.lambda_le_eighth`). Normalization: Ki–Kim–Lee's `Ξ_λ`; Rodgers–Tao's constant is `4Λ`,
  so this is `Λ_RT ≤ 9/32`, weaker than the numerical `Λ_RT ≤ 0.2` (Platt–Trudgian) but with no computation;
* the ladder: the ceilings of `OAI/Bridge/Ceiling.lean` would give `5/6 ↦ 1/18`, `3/4 ↦ 1/32`; `½ ↦ 0` is RH
  (`LambdaWeld.rh_iff_lambda_nonpos`).
-/

namespace RHClose.OpenAIStrip

open RHClose.DeBruijnNewman

/-- The zero strip OpenAI's theorem gives (proved in the fork as `DeBruijnLadder.zeros_near_line`). -/
def Strip38 : Prop :=
  ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ 3 / 8

theorem lambda_le_of_strip {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ Δ) :
    Lambda ≤ Δ ^ 2 / 2 :=
  RHClose.LambdaWeld.lambda_le_of_zeros_near_line hΔ h

/-- **OpenAI's 7/8 bounds the de Bruijn–Newman constant by `9/128`.** -/
theorem lambda_le_openai (h : Strip38) : Lambda ≤ 9 / 128 := by
  have := lambda_le_of_strip (by norm_num : (0 : ℝ) ≤ 3 / 8) h
  norm_num at this
  linarith

theorem openai_beats_eighth : (9 / 128 : ℝ) < 1 / 8 := by norm_num

/-- The ladder: a zero-free half-plane `Re s > θ` (`θ ≥ ½`) gives `Λ ≤ (θ − ½)²/2`; at `θ = ½` this is RH. -/
theorem lambda_le_of_zero_free_strip {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (h : ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ θ - 1 / 2) :
    Lambda ≤ (θ - 1 / 2) ^ 2 / 2 :=
  lambda_le_of_strip (by linarith) h

theorem rh_of_half_strip
    (h : ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ 0) :
    RiemannHypothesis.RiemannHypothesis := by
  rw [RHClose.LambdaWeld.rh_iff_lambda_nonpos]
  have := lambda_le_of_strip le_rfl h
  simpa using this

/-- **The same strip in Casimir coordinates** (`CasimirHeat.stripCasimir Δ = ¼ − Δ²`): OpenAI's `Δ = 3/8`
sits at Casimir level `7/64`; the RH floor is `¼ = 16/64` (`CasimirHub.casimirFloor_iff_rh`). The ceilings of
`OAI/Bridge/Ceiling.lean` would sit at `5/36` (`5/6`) and `3/16` (`3/4`). -/
theorem openai_casimir_level : RHClose.CasimirHeat.stripCasimir (3 / 8) = 7 / 64 := by
  rw [RHClose.CasimirHeat.stripCasimir_eq]; norm_num

theorem casimir_ladder :
    RHClose.CasimirHeat.stripCasimir (1 / 3) = 5 / 36 ∧ RHClose.CasimirHeat.stripCasimir (1 / 4) = 3 / 16 ∧
      RHClose.CasimirHeat.stripCasimir 0 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [RHClose.CasimirHeat.stripCasimir_eq] <;> norm_num

end RHClose.OpenAIStrip

#print axioms RHClose.OpenAIStrip.lambda_le_openai
#print axioms RHClose.OpenAIStrip.rh_of_half_strip
#print axioms RHClose.OpenAIStrip.openai_casimir_level
