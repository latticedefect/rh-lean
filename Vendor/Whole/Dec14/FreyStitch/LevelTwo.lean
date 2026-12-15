import Vendor.Whole.Dec14.FreyStitch.FreyModularity
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-!
# `S₂(Γ₀(2)) = 0`

A weight-2 cusp form on `Γ₀(2)` is zero (`cuspForm_Gamma0_two_eq_zero`), so there is no normalized weight-2 eigenform of
level `2` (`noLevelTwo`). The proof:
- the norm of `f` over the cosets of `Γ₀(2)` in `SL₂(ℤ)` is a level-one form (Mathlib's `ModularForm.norm`);
- it is a cusp form, since every translate of a cusp form vanishes at the cusps (`cuspNorm`, after Mathlib's
  `CuspForm.trace`);
- there are at most three cosets, those of `1`, `S`, `TS`, because one of `c`, `a`, `c − a` is even
  (`card_quot_Gamma0_two_le`), so its weight is at most `6 < 12`;
- Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve` makes it zero, and `ModularForm.norm_eq_zero_iff` gives `f = 0`.

With it, the Frey chain needs only modularity and Mazur–Ribet (`no_freyPackage_of_modularity`).
-/

set_option autoImplicit false

open UpperHalfPlane SlashInvariantForm
open scoped ModularForm Topology Filter Manifold MatrixGroups

namespace RH.FreyStitch

section Norm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

/-- The norm of a cusp form on `𝒢` to `ℋ`, as a cusp form: every translate of `f` vanishes at the cusps. -/
noncomputable def cuspNorm (ℋ : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsFiniteRelIndex ℋ] [ℋ.HasDetPlusMinusOne]
    [CuspFormClass F 𝒢 k] (f : F) : CuspForm ℋ (k * Nat.card (ℋ ⧸ 𝒢.subgroupOf ℋ)) where
  __ := ModularForm.norm ℋ f
  zero_at_cusps' h γ := by
    rintro rfl
    simp_rw [ModularForm.toFun_eq_coe, ModularForm.coe_norm, IsZeroAtImInfty, Filter.ZeroAtFilter]
    let := Fintype.ofFinite (ℋ ⧸ 𝒢.subgroupOf ℋ)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ModularForm.prod_slash, Finset.prod_fn]
    have hne : (Finset.univ : Finset (ℋ ⧸ 𝒢.subgroupOf ℋ)).Nonempty := ⟨⟦1⟧, Finset.mem_univ _⟩
    have hlim : Filter.Tendsto (fun τ => ∏ q : ℋ ⧸ 𝒢.subgroupOf ℋ, (quotientFunc f q ∣[k] γ) τ)
        atImInfty (𝓝 (∏ _q : ℋ ⧸ 𝒢.subgroupOf ℋ, (0 : ℂ))) :=
      tendsto_finsetProd _ (Quotient.forall.mpr fun ⟨r, hr⟩ _ ↦ by
        refine (CuspForm.translate f _).zero_at_cusps' ?_ γ rfl
        simpa using h.of_isFiniteRelIndex_conj hr)
    rw [Finset.prod_const, zero_pow (Finset.card_ne_zero.mpr hne)] at hlim
    have := hlim.const_smul (|γ.det.val| ^ ((Finset.univ : Finset (ℋ ⧸ 𝒢.subgroupOf ℋ)).card - 1 : ℤ))
    rw [smul_zero] at this
    exact this

end Norm

section Index

/-- `Γ₀(2)` in `GL(2, ℝ)`. -/
abbrev Γ0two : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 2)

/-- The image in `𝒮ℒ` of an element of `SL(2, ℤ)`. -/
noncomputable def toSL (γ : SL(2, ℤ)) : 𝒮ℒ := ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, γ, rfl⟩

/-- Membership in `Γ₀(2)`: the lower-left entry is even. -/
theorem mem_Gamma0_two_iff (δ : SL(2, ℤ)) : δ ∈ CongruenceSubgroup.Gamma0 2 ↔ (2 : ℤ) ∣ δ 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ 2

/-- `γ = g δ` with `δ ∈ Γ₀(2)` puts `γ` in the coset of `g`. -/
theorem quot_eq_of_eq_mul (g γ δ : SL(2, ℤ)) (hδ : δ ∈ CongruenceSubgroup.Gamma0 2) (h : γ = g * δ) :
    (QuotientGroup.mk (toSL g) : 𝒮ℒ ⧸ Γ0two.subgroupOf 𝒮ℒ) = QuotientGroup.mk (toSL γ) := by
  subst h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine ⟨δ, hδ, ?_⟩
  simp [toSL, map_mul]

/-- `Γ₀(2)` has at most three cosets in `SL₂(ℤ)`: those of `1`, `S` and `TS`. -/
theorem card_quot_Gamma0_two_le : Nat.card (𝒮ℒ ⧸ Γ0two.subgroupOf 𝒮ℒ) ≤ 3 := by
  let reps : Fin 3 → SL(2, ℤ) := ![1, ModularGroup.S, ModularGroup.T * ModularGroup.S]
  have hsurj : Function.Surjective fun i : Fin 3 =>
      (QuotientGroup.mk (toSL (reps i)) : 𝒮ℒ ⧸ Γ0two.subgroupOf 𝒮ℒ) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      rcases h with ⟨_, γ, rfl⟩
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.2; rw [Matrix.det_fin_two] at this; exact this
      rcases Int.emod_two_eq_zero_or_one (γ 1 0) with hc | hc
      · exact ⟨0, quot_eq_of_eq_mul _ _ γ ((mem_Gamma0_two_iff γ).mpr (by omega)) (by simp [reps])⟩
      · rcases Int.emod_two_eq_zero_or_one (γ 0 0) with ha | ha
        · let δ : SL(2, ℤ) := ⟨!![γ 1 0, γ 1 1; -γ 0 0, -γ 0 1], by
            rw [Matrix.det_fin_two_of]; linarith⟩
          have hδ : (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 1 0, γ 1 1; -γ 0 0, -γ 0 1] := rfl
          refine ⟨1, quot_eq_of_eq_mul _ _ δ ((mem_Gamma0_two_iff δ).mpr ?_) ?_⟩
          · rw [hδ]; simp; omega
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [reps, hδ, ModularGroup.coe_S, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        · let δ : SL(2, ℤ) := ⟨!![γ 1 0, γ 1 1; γ 1 0 - γ 0 0, γ 1 1 - γ 0 1], by
            rw [Matrix.det_fin_two_of]; linarith⟩
          have hδ : (δ : Matrix (Fin 2) (Fin 2) ℤ) = !![γ 1 0, γ 1 1; γ 1 0 - γ 0 0, γ 1 1 - γ 0 1] := rfl
          refine ⟨2, quot_eq_of_eq_mul _ _ δ ((mem_Gamma0_two_iff δ).mpr ?_) ?_⟩
          · rw [hδ]; simp; omega
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp [reps, hδ, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_mul,
                Matrix.mul_apply, Fin.sum_univ_two]
  calc Nat.card (𝒮ℒ ⧸ Γ0two.subgroupOf 𝒮ℒ) ≤ Nat.card (Fin 3) := Nat.card_le_card_of_surjective _ hsurj
    _ = 3 := by simp

end Index

/-- **`S₂(Γ₀(2)) = 0`.** Every weight-2 cusp form on `Γ₀(2)` is zero. On the Frey stitch: the last step of the Frey
chain, the level-2 space Ribet's theorem lands in. -/
theorem cuspForm_Gamma0_two_eq_zero (f : CuspForm (CongruenceSubgroup.Gamma0 2) 2) : f = 0 := by
  have hcard := card_quot_Gamma0_two_le
  have hk : (2 : ℤ) * (Nat.card (𝒮ℒ ⧸ Γ0two.subgroupOf 𝒮ℒ) : ℤ) < 12 := by omega
  have hsub : Subsingleton (CuspForm 𝒮ℒ (2 * (Nat.card (𝒮ℒ ⧸ Γ0two.subgroupOf 𝒮ℒ) : ℤ))) :=
    rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve hk)
  have hN0 : cuspNorm 𝒮ℒ f = 0 := Subsingleton.elim _ _
  have hnorm : (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) = 0 := by
    funext τ
    have := congrArg (fun g : CuspForm 𝒮ℒ _ => (g : ℍ → ℂ) τ) hN0
    exact this
  have hf := (ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp (DFunLike.coe_injective (by simpa using hnorm))
  ext τ
  simpa using congrFun hf τ

/-- **No weight-2 eigenform of level `2`**: the stated input `NoLevelTwo` of the Frey chain, proved. -/
theorem noLevelTwo : NoLevelTwo := by
  intro f hf
  have h1 := hf.qCoeff_one
  rw [cuspForm_Gamma0_two_eq_zero f] at h1
  simp [ModularFormClass.qCoeff, UpperHalfPlane.qExpansion_zero] at h1

/-- **The Frey chain with `S₂(Γ₀(2)) = 0` proved**: modularity of semistable curves and Mazur–Ribet leave no Frey
package. -/
theorem no_freyPackage_of_modularity (hMod : SemistableModularity) (hRib : MazurRibet) (P : FreyPackage) : False :=
  no_freyPackage hMod hRib noLevelTwo P

end RH.FreyStitch
