-- MOVED from intake/raw/plans_2026-11-08/loogle_connections/DoorsFromSource.lean@b75b7a677 (whole file, raw).
-- rh-lean's own test (2026-11-08; Tom: "on the sealed RH please use the mcp to find loogle and stuff to find hidden
-- connections and proof path", "put the work intake folder with date").
-- Two of the eight open frozen statements are doors whose proofs exist in their intake source:
--   RH.PhotonRenorm.riemannHypothesis_of_renormalized   (Theorems/Thm_RH_PhotonRenorm_riemannHypothesis_of_renormalized.lean)
--   RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels (Theorems/Thm_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels.lean)
-- Source: intake/raw/brandt_bridge/BrandtBridge/PhotonRenorm.lean (RenormalizedTower.toPhotonTower,
-- toPhotonTower_locallyZeroFree, riemannHypothesis_of_renormalized) and
-- intake/raw/brandt_bridge/BrandtBridge/SymmetricLevels.lean (SymmetricLevelTower.locallyZeroFree, toPhotonTower,
-- toPhotonTower_locallyZeroFree, riemannHypothesis_of_symmetricLevels); the statements were generated from
-- new-physics brandt_bridge @ 406163015 (unit 8, wave <= 1, statement stubs only), the intake copy is @ 677706748.
-- Both source proofs go through a `def ... : PhotonTower` whose `converges` field carries a proof; unit 8 kept the
-- statements and never generated the solutions. The bodies below are the source bodies verbatim, under scratch names,
-- applied to the frozen statements RH.PhotonSector.riemannHypothesis_of_photonTower, RH.PhotonRenorm.E_ne_zero,
-- RH.PhotonRenorm.E_differentiable and the fields of RH.SymmetricLevels.SymmetricLevelTower.
-- Checked 2026-11-08 at the pin (Lean v4.33.1, Mathlib 0df444a) with lean-lsp `lean_run_code` from the repository root:
-- no errors; `#print axioms` on both: [propext, Classical.choice, Quot.sound].
-- Intake only: not built, not in the DAG. Both doors keep RH-strength inputs (a locally zero-free renormalized tower;
-- a symmetric level tower with `visible_on_line`).
import Mathlib
import Theorems.Thm_RH_PhotonSector_riemannHypothesis_of_photonTower
import Theorems.Thm_RH_PhotonRenorm_E_ne_zero
import Theorems.Thm_RH_PhotonRenorm_E_differentiable
import Definitions.Def_RH_SymmetricLevels_SymmetricLevelTower

open Filter Topology

namespace ScratchDoors
open RH RH.PhotonSector RH.PhotonRenorm RH.SymmetricLevels

noncomputable def renormToPT (T : RenormalizedTower) : PhotonTower where
  Φ k s := T.Rreg k s / E s
  analytic k := (T.analytic k).div E_differentiable.differentiableOn fun s hs => E_ne_zero hs
  converges := by
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hEinv : ContinuousOn (fun s => (E s)⁻¹) U :=
      E_differentiable.continuous.continuousOn.inv₀ fun s hs => E_ne_zero hs
    have hc0 := T.converges
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hc0 ⊢
    intro K hKU hK
    have hc := hc0 K hKU hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hEinv.mono hKU)
    rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
    intro ε hε
    have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [hc (ε / max M 1) (div_pos hε hM1)] with k hk z hz
    have hEz := E_ne_zero (hKU hz)
    have hreg : regularizedL z * E z / E z = regularizedL z := by
      field_simp
    rw [← hreg, dist_eq_norm, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, norm_mul, ← dist_eq_norm]
    calc dist (regularizedL z * E z) (T.Rreg k z) * ‖(E z)⁻¹‖
        ≤ dist (regularizedL z * E z) (T.Rreg k z) * max M 1 :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left _ _)) dist_nonneg
      _ < ε / max M 1 * max M 1 := mul_lt_mul_of_pos_right (hk z hz) hM1
      _ = ε := div_mul_cancel₀ ε hM1.ne'

/-- The frozen statement of `RH.PhotonRenorm.riemannHypothesis_of_renormalized`. -/
theorem renorm_door (T : RenormalizedTower) (hzf : T.LocallyZeroFree) : RiemannHypothesis :=
  riemannHypothesis_of_photonTower (renormToPT T) (by
    intro K hKU hK
    filter_upwards [hzf K hKU hK] with k hk z hz
    exact div_ne_zero (hk z hz) (E_ne_zero (hKU hz)))

noncomputable def symToPT (T : SymmetricLevelTower) : PhotonTower where
  Φ k s := T.Ξ k s / (T.g s * E s)
  analytic k := (T.analytic k).div (T.g_analytic.mul E_differentiable.differentiableOn)
    fun s hs => mul_ne_zero (T.g_ne s hs) (E_ne_zero hs)
  converges := by
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hden : ContinuousOn (fun s => (T.g s * E s)⁻¹) U :=
      (T.g_analytic.continuousOn.mul E_differentiable.continuous.continuousOn).inv₀
        fun s hs => mul_ne_zero (T.g_ne s hs) (E_ne_zero hs)
    have hc0 := T.converges
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hc0 ⊢
    intro K hKU hK
    have hc := hc0 K hKU hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hden.mono hKU)
    rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
    intro ε hε
    have hM1 : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [hc (ε / max M 1) (div_pos hε hM1)] with k hk z hz
    have hgz := T.g_ne z (hKU hz)
    have hEz := E_ne_zero (hKU hz)
    have hreg : T.g z * (regularizedL z * E z) / (T.g z * E z) =
        regularizedL z := by
      field_simp
    rw [← hreg, dist_eq_norm, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, norm_mul, ← dist_eq_norm]
    calc dist (T.g z * (regularizedL z * E z)) (T.Ξ k z) * ‖(T.g z * E z)⁻¹‖
        ≤ dist (T.g z * (regularizedL z * E z)) (T.Ξ k z) * max M 1 :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans (le_max_left _ _)) dist_nonneg
      _ < ε / max M 1 * max M 1 := mul_lt_mul_of_pos_right (hk z hz) hM1
      _ = ε := div_mul_cancel₀ ε hM1.ne'

/-- The frozen statement of `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`. -/
theorem sym_door (T : SymmetricLevelTower) : RiemannHypothesis :=
  riemannHypothesis_of_photonTower (symToPT T) (by
    intro K hKU hK
    have hlzf : ∀ᶠ k in atTop, ∀ z ∈ K, T.Ξ k z ≠ 0 := by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
        (f := fun z : ℂ => z.im) Complex.continuous_im.continuousOn
      filter_upwards [T.H_tendsto.eventually_gt_atTop B] with k hk z hz h0
      have hzim : |z.im| < T.H k := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hB z hz) hk
      have hre := T.visible_on_line k z hzim h0
      have hU : (1 / 2 : ℝ) < z.re := hKU hz
      linarith
    filter_upwards [hlzf] with k hk z hz
    exact div_ne_zero (hk z hz) (mul_ne_zero (T.g_ne z (hKU hz)) (E_ne_zero (hKU hz))))

end ScratchDoors

#print axioms ScratchDoors.renorm_door
#print axioms ScratchDoors.sym_door
