import SpherePacking.ModularForms.EisensteinBase
import SpherePacking.ModularForms.DimensionFormulas
import SpherePacking.ModularForms.CuspFormIsoModforms
import RHProof.BW32Rootless

/-!
# The d=32 construction: wiring Sphere-Packing's proven infrastructure

Every theorem below uses ONLY Sphere-Packing-Lean imports (sorry-free).
-/

namespace RHProof.MagicFunction32

open scoped CongruenceSubgroup

noncomputable section

-- The Δ-multiplication isomorphism: S_k ≅ M_{k-12} (SP proven)
def cusp_16_iso_mod_4 :
    CuspForm Γ(1) (16 : ℤ) ≃ₗ[ℂ] ModularForm Γ(1) ((16 : ℤ) - 12) :=
  CuspForms_iso_Modforms 16

-- dim M₄ = 1 (SP dimension formula at k=4)
theorem dim_M4_one :
    Module.rank ℂ (ModularForm Γ(1) (4 : ℕ)) = 1 := by
  rw [ModularForm.dimension_level_one 4 (by norm_num) ⟨2, by norm_num⟩]
  norm_num
  suffices h : ⌊(1 : ℚ) / 3⌋₊ = 0 by rw [h]; norm_num
  rw [Nat.floor_eq_iff (by norm_num : (0 : ℚ) ≤ 1/3)]
  constructor <;> norm_num

-- E₄[q⁰] = 1: Eisenstein normalization (SP proven)
theorem E4_const : (PowerSeries.coeff 0) (ModularFormClass.qExpansion 1 (↑E₄)) = 1 :=
  E4_q_exp_zero

-- E₄[q¹] = 240 = |roots(E₈)| (SP proven). Θ_{E₈} = E₄.
theorem E4_linear : (PowerSeries.coeff 1) (ModularFormClass.qExpansion 1 (↑E₄)) = 240 :=
  E4_q_exp_one

-- Δ[q¹] = 1: τ(1) = 1 (SP proven)
theorem Delta_linear : (PowerSeries.coeff 1) (ModularFormClass.qExpansion 1 (↑Delta)) = 1 :=
  Delta_q_one_term

-- E₄ ≠ 0 (SP proven)
theorem E4_nz : E₄ ≠ 0 := E4_ne_zero

-- dim M₁₆ = 2 (proven from SP dimension formula, in BW32Rootless)
theorem dim_M16 :
    Module.rank ℂ (ModularForm (CongruenceSubgroup.Gamma 1) (16 : ℕ)) = 2 :=
  BW32Rootless.dim_M16

end

end RHProof.MagicFunction32
