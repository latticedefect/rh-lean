-- VENDORED from intake/raw/lattice_collab/pin/V319AtPin.lean@eda6e1d7 (whole file, sealed as it is; source sha256 3421217be53c88796fe5b0acafadc9388df88bbeac12b7fc0a3edf0fe628fb06): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own test (2026-11-15; Tom: "seth is asking for help can you see if we have a solution?", "can you test to see
-- maybe a bit more and try and serach a bit more carefully"). Seth Schultz's V319 (seth-schultz/lattice-collab @
-- 0d9c598d97ed884b992c1176bae42e935903e073, research/candidates/v319-e8-shell-count/SCOPE.md) targets
-- `(shell n).card = 240 * σ 3 n` on his octavian shells through θ_E8 = E₄. His scope lists as MISSING at his pin
-- (Lean 4.28, Mathlib 8f9d9cff): Δ = η²⁴ as a weight-12 cusp form with its S-law (his unit U5, "hardest"), and
-- S₄ = 0 / dim M₄(SL₂ℤ) = 1 (his unit U6). Both are in Mathlib at our pin (0df444a): `Mathlib/NumberTheory/ModularForms/
-- Discriminant.lean` and `LevelOne/DimensionFormula.lean` (Chris Birkbeck, 2026). This file checks that, and proves at our
-- pin the gate his assembly unit U7 needs: a level-one form of weight 4 with constant coefficient 1 has `n`-th coefficient
-- `240 σ₃(n)`. Intake only: not built, not in the DAG. No definition of his is used here; his `thetaE8` (units U2, U4:
-- the frame theta sum as a `ModularForm 𝒮ℒ 4`) is not built, by him or here.
import Mathlib

open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass ModularFormClass
  CuspFormClass MatrixGroups OnePoint Filter EisensteinSeries Asymptotics
open scoped ArithmeticFunction.sigma

namespace RH.Connections.SethV319

-- His U5, present in Mathlib at our pin.
noncomputable example : CuspForm 𝒮ℒ 12 := CuspForm.discriminant
#check @ModularForm.discriminant_S_invariant
#check @ModularForm.discriminant_T_invariant
#check @ModularForm.discriminant_ne_zero
#check @ModularForm.exp_isBigO_discriminant
-- His U6, present in Mathlib at our pin.
#check @ModularForm.levelOne_weight_four_rank_one
#check @ModularForm.sturm_bound_levelOne
#check @EisensteinSeries.E_qExpansion_coeff

/-- His U6 in the form his scope states it: a level-one modular form of weight 4 whose constant `q`-coefficient is `0`
is `0`. From Mathlib's Sturm bound at level one. -/
theorem eq_zero_of_coeff_zero (f : ModularForm 𝒮ℒ 4) (h0 : (qExpansion 1 f).coeff 0 = 0) :
    f = 0 := by
  apply ModularForm.sturm_bound_levelOne
  have h1 : ((1 : ℕ) : ℕ∞) ≤ (qExpansion 1 f).order :=
    PowerSeries.le_order _ _ (fun i hi => by
      have hi' : i < 1 := by exact_mod_cast hi
      have : i = 0 := Nat.lt_one_iff.mp hi'
      subst this; exact h0)
  have h2 : ((((4 : ℤ).toNat / 12 : ℕ)) : ℕ∞) = 0 := by norm_num
  rw [h2]
  exact lt_of_lt_of_le (by norm_num) h1

/-- A level-one modular form of weight 4 with constant `q`-coefficient `1` is `E₄`. -/
theorem eq_E4_of_coeff_zero (f : ModularForm 𝒮ℒ 4) (h0 : (qExpansion 1 f).coeff 0 = 1) :
    f = E₄ := by
  have h : f - E₄ = 0 := by
    apply eq_zero_of_coeff_zero
    have hsub : qExpansion 1 (⇑(f - E₄)) = qExpansion 1 f - qExpansion 1 E₄ :=
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f E₄
    rw [hsub, map_sub, h0, E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩, sub_self]
  exact sub_eq_zero.mp h

/-- The gate of his assembly unit U7: a level-one modular form of weight 4 with constant `q`-coefficient `1` has `n`-th
`q`-coefficient `240 σ₃(n)` for every `n ≥ 1`. -/
theorem coeff_eq_240_sigma3 (f : ModularForm 𝒮ℒ 4) (h0 : (qExpansion 1 f).coeff 0 = 1)
    (n : ℕ) (hn : 1 ≤ n) : (qExpansion 1 f).coeff n = 240 * (σ 3 n : ℂ) := by
  rw [eq_E4_of_coeff_zero f h0, E_qExpansion_coeff (by norm_num) ⟨2, rfl⟩ n,
    if_neg (by omega)]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

end RH.Connections.SethV319

#print axioms RH.Connections.SethV319.eq_zero_of_coeff_zero
#print axioms RH.Connections.SethV319.eq_E4_of_coeff_zero
#print axioms RH.Connections.SethV319.coeff_eq_240_sigma3
