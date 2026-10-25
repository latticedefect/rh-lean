-- Port (2026-10-24): dropped `import SpherePacking.ModularForms.EisensteinBase`,
-- `import SpherePacking.ModularForms.DimensionFormulas`, `import SpherePacking.ModularForms.CuspFormIsoModforms`.
-- SpherePacking is not a dependency here. Its level-one modular-forms results used below are now in Mathlib
-- (`Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula`, `...Discriminant`, `...EisensteinSeries.*`);
-- SpherePacking's `E₄` and `Delta` are read as Mathlib's `ModularForm.E₄` and `CuspForm.discriminant`.
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import OAI.Thesis.RHProof.BW32Rootless

/-!
# The d=32 construction: wiring Sphere-Packing's proven infrastructure

Every theorem below uses ONLY Sphere-Packing-Lean imports (sorry-free).
-/

namespace RHProof.MagicFunction32

open scoped CongruenceSubgroup
-- Port (2026-10-24): `MatrixGroups` opened for `𝒮ℒ` in the proofs.
open scoped MatrixGroups

-- Port (2026-10-24): SpherePacking's `E₄` (`SpherePacking.ModularForms.EisensteinBase`) and `Delta`
-- (`SpherePacking.ModularForms.Delta.ImagAxis`) are read as Mathlib's `ModularForm.E₄` and
-- `CuspForm.discriminant` (the same normalized forms, on `𝒮ℒ` = the image of `Γ(1)`).
open ModularForm (E₄)
open CuspForm renaming discriminant → Delta

noncomputable section

-- The Δ-multiplication isomorphism: S_k ≅ M_{k-12} (SP proven)
-- Port (2026-10-24): was `CuspForms_iso_Modforms 16` (SpherePacking.ModularForms.CuspFormIsoModforms);
-- now Mathlib's `CuspForm.discriminantEquiv`, transported from `𝒮ℒ` to `Γ(1)` (`Gamma_one_top`).
def cusp_16_iso_mod_4 :
    CuspForm Γ(1) (16 : ℤ) ≃ₗ[ℂ] ModularForm Γ(1) ((16 : ℤ) - 12) :=
  have key : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      (CuspForm G (16 : ℤ) ≃ₗ[ℂ] ModularForm G ((16 : ℤ) - 12)) := by
    rintro G _ rfl
    exact CuspForm.discriminantEquiv
  key _ (by rw [CongruenceSubgroup.Gamma_one_top, ← MonoidHom.range_eq_map])

-- dim M₄ = 1 (SP dimension formula at k=4)
-- Port (2026-10-24): SpherePacking's `ModularForm.dimension_level_one` (k, 3 ≤ k, Even k) is now Mathlib's
-- `ModularForm.dimension_level_one` (k, Even k) on `𝒮ℒ`; the proof transports it to `Γ(1)`.
theorem dim_M4_one :
    Module.rank ℂ (ModularForm Γ(1) (4 : ℕ)) = 1 := by
  have key : ∀ (G : Subgroup (GL (Fin 2) ℝ)) [G.HasDetOne], G = 𝒮ℒ →
      Module.rank ℂ (ModularForm G (4 : ℕ)) = 1 := by
    rintro G _ rfl
    rw [ModularForm.dimension_level_one 4 ⟨2, by norm_num⟩]
    norm_num [Nat.ModEq]
  exact key _ (by rw [CongruenceSubgroup.Gamma_one_top, ← MonoidHom.range_eq_map])

-- E₄[q⁰] = 1: Eisenstein normalization (SP proven)
-- Port (2026-10-24): `ModularFormClass.qExpansion` is now `UpperHalfPlane.qExpansion`; SpherePacking's
-- `E4_q_exp_zero` is Mathlib's `EisensteinSeries.E_qExpansion_coeff_zero` at k = 4.
theorem E4_const : (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (↑E₄)) = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (k := 4) (by norm_num) (by decide)

-- E₄[q¹] = 240 = |roots(E₈)| (SP proven). Θ_{E₈} = E₄.
-- Port (2026-10-24): SpherePacking's `E4_q_exp_one` is Mathlib's `ModularForm.E₄_qExpansion_coeff_one`.
theorem E4_linear : (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (↑E₄)) = 240 :=
  ModularForm.E₄_qExpansion_coeff_one

-- Δ[q¹] = 1: τ(1) = 1 (SP proven)
-- Port (2026-10-24): SpherePacking's `Delta_q_one_term` is Mathlib's
-- `ModularForm.discriminant_qExpansion_coeff_one`.
theorem Delta_linear : (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (↑Delta)) = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

-- E₄ ≠ 0 (SP proven)
-- Port (2026-10-24): SpherePacking's `E4_ne_zero` is Mathlib's `EisensteinSeries.E_ne_zero` at k = 4.
theorem E4_nz : E₄ ≠ 0 := EisensteinSeries.E_ne_zero (k := 4) (by norm_num) (by decide)

-- dim M₁₆ = 2 (proven from SP dimension formula, in BW32Rootless)
theorem dim_M16 :
    Module.rank ℂ (ModularForm (CongruenceSubgroup.Gamma 1) (16 : ℕ)) = 2 :=
  BW32Rootless.dim_M16

end

end RHProof.MagicFunction32
