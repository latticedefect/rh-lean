module
public import Mathlib.NumberTheory.ModularForms.LevelOne

/-!
# Backport: level-one dimension facts stated for `Γ(1)`

Port helper (not in Math Inc's source). At this Mathlib pin, `ModularForm.levelOne_neg_weight_rank_zero` and
`ModularForm.levelOne_weight_zero_rank_one` are stated for the subgroup `(Matrix.SpecialLinearGroup.mapGL ℝ).range` of
`GL (Fin 2) ℝ`, whereas Math Inc's development writes `ModularForm Γ(1) k`, which elaborates to
`ModularForm (Subgroup.map (mapGL ℝ) Γ(1)) k`. The two subgroups are equal (`Γ(1) = ⊤`), and the rank is transported along
that equality.  No new mathematics.
-/

open scoped MatrixGroups CongruenceSubgroup

namespace SpherePacking.Backport

theorem rank_modularForm_congr (G G' : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne] [G'.HasDetOne]
    (hG : G = G') (w : ℤ) :
    Module.rank ℂ (ModularForm G w) = Module.rank ℂ (ModularForm G' w) := by
  subst hG
  rfl

theorem map_Gamma_one_eq_range :
    Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ) (CongruenceSubgroup.Gamma 1) =
      (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range := by
  rw [CongruenceSubgroup.Gamma_one_top, MonoidHom.range_eq_map]

/-- Level one, negative weight: no non-zero modular forms. -/
public theorem levelOne_neg_weight_rank_zero {k : ℤ} (hk : k < 0) :
    Module.rank ℂ (ModularForm (CongruenceSubgroup.Gamma 1) k) = 0 :=
  (rank_modularForm_congr _ _ map_Gamma_one_eq_range k).trans
    (ModularForm.levelOne_neg_weight_rank_zero hk)

/-- Level one, weight zero: the constants. -/
public theorem levelOne_weight_zero_rank_one :
    Module.rank ℂ (ModularForm (CongruenceSubgroup.Gamma 1) 0) = 1 :=
  (rank_modularForm_congr _ _ map_Gamma_one_eq_range 0).trans
    ModularForm.levelOne_weight_zero_rank_one

end SpherePacking.Backport
