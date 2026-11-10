-- VENDORED from intake/raw/plans_2026-11-10/photon_doors/PhotonDoors.lean@9e7f1790 (whole file; commit 9e7f1790, the photon towers the two photon doors need: a renormalized tower and a symmetric level tower each give an eventually zero-free photon tower): the module laid out at Gate A as Plans.Nov10.PhotonDoors, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit58. Do not edit; regenerate.
import Theorems.Thm_RH_PhotonRenorm_E_ne_zero
import Theorems.Thm_RH_PhotonRenorm_E_differentiable
import Theorems.Thm_RH_SymmetricLevels_SymmetricLevelTower_locallyZeroFree
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The photon towers of the two photon doors

`RH.PhotonSector.riemannHypothesis_of_photonTower` gives RH from a photon tower that is eventually zero-free on every
compact part of `Re s > 1/2`. A renormalized tower with eventually zero-free regularized levels, and a symmetric level
tower, each give such a photon tower: divide the levels by `E` (by `g · E`), which is analytic and nonzero on
`Re s > 1/2`. The two existence statements below are what `RH.PhotonRenorm.riemannHypothesis_of_renormalized` and
`RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` need: each door is the photon-tower door applied to one of them.
-/

namespace RH.PhotonDoors

open Filter Topology

/-- If `F k → f * h` locally uniformly on an open set `U`, and `h` is continuous and nonzero on `U`, then
`F k / h → f` locally uniformly on `U`. -/
theorem tendstoLocallyUniformlyOn_div_of_mul {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ} {f h : ℂ → ℂ}
    (hh : ContinuousOn h U) (hne : ∀ z ∈ U, h z ≠ 0)
    (hF : TendstoLocallyUniformlyOn F (fun z => f z * h z) atTop U) :
    TendstoLocallyUniformlyOn (fun k z => F k z / h z) f atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hF ⊢
  intro K hKU hK
  have hcont : ContinuousOn (fun z => (h z)⁻¹) K :=
    (hh.mono hKU).inv₀ (fun z hz => hne z (hKU hz))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hFK := hF K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hFK ⊢
  intro ε hε
  have hC1 : (0 : ℝ) < |C| + 1 := by positivity
  filter_upwards [hFK (ε / (|C| + 1)) (div_pos hε hC1)] with k hk
  intro z hz
  have hz0 : h z ≠ 0 := hne z (hKU hz)
  have h1 := hk z hz
  have hCz : ‖(h z)⁻¹‖ ≤ |C| + 1 := (hC z hz).trans ((le_abs_self C).trans (by linarith))
  rw [dist_eq_norm] at h1 ⊢
  have heq : f z - F k z / h z = (f z * h z - F k z) * (h z)⁻¹ := by
    field_simp
  rw [heq, norm_mul]
  calc ‖f z * h z - F k z‖ * ‖(h z)⁻¹‖ ≤ ‖f z * h z - F k z‖ * (|C| + 1) :=
        mul_le_mul_of_nonneg_left hCz (norm_nonneg _)
    _ < ε / (|C| + 1) * (|C| + 1) := by
        apply mul_lt_mul_of_pos_right h1 hC1
    _ = ε := by field_simp

/-- The half-plane `Re s > 1/2` is open. -/
theorem isOpen_U : IsOpen RH.PhotonSector.U :=
  isOpen_lt continuous_const Complex.continuous_re

end RH.PhotonDoors

namespace RH.PhotonRenorm

open Filter Topology

/-- For a renormalized tower `T` whose regularized levels are eventually zero-free on every compact part of `Re s > 1/2`
(`T.LocallyZeroFree`), there is a photon tower that is eventually zero-free on every compact part of `Re s > 1/2`.
Proof path: the photon-tower door riemannHypothesis_of_photonTower (an eventually zero-free photon tower implies RH) —
the tower that door needs, obtained by dividing the regularized levels by `E`; riemannHypothesis_of_renormalized is that
door applied to it. -/
theorem exists_photonTower_of_renormalized_vendored (T : RH.PhotonRenorm.RenormalizedTower) (hzf : T.LocallyZeroFree) :
    ∃ P : RH.PhotonSector.PhotonTower, P.LocallyZeroFree := by
  have hE : ∀ z ∈ RH.PhotonSector.U, E z ≠ 0 := fun z hz => E_ne_zero hz
  refine ⟨{ Φ := fun k z => T.Rreg k z / E z
            analytic := fun k => (T.analytic k).div E_differentiable.differentiableOn hE
            converges := RH.PhotonDoors.tendstoLocallyUniformlyOn_div_of_mul RH.PhotonDoors.isOpen_U
              E_differentiable.continuous.continuousOn hE T.converges }, ?_⟩
  intro K hKU hK
  filter_upwards [hzf K hKU hK] with k hk
  intro z hz
  exact div_ne_zero (hk z hz) (hE z (hKU hz))

end RH.PhotonRenorm

namespace RH.SymmetricLevels

open Filter Topology

/-- For every symmetric level tower `T` there is a photon tower that is eventually zero-free on every compact part of
`Re s > 1/2`. Proof path: the photon-tower door riemannHypothesis_of_photonTower (an eventually zero-free photon tower
implies RH) — the tower that door needs, obtained by dividing the levels by `g · E`, zero-free by
SymmetricLevelTower.locallyZeroFree; riemannHypothesis_of_symmetricLevels is that door applied to it. -/
theorem exists_photonTower_of_symmetricLevels_vendored (T : RH.SymmetricLevels.SymmetricLevelTower) :
    ∃ P : RH.PhotonSector.PhotonTower, P.LocallyZeroFree := by
  have hgE : ∀ z ∈ RH.PhotonSector.U, T.g z * RH.PhotonRenorm.E z ≠ 0 :=
    fun z hz => mul_ne_zero (T.g_ne z hz) (RH.PhotonRenorm.E_ne_zero hz)
  have hconv : TendstoLocallyUniformlyOn T.Ξ
      (fun z => RH.PhotonSector.regularizedL z * (T.g z * RH.PhotonRenorm.E z)) atTop RH.PhotonSector.U := by
    have := T.converges
    convert this using 2 with z
    ring
  refine ⟨{ Φ := fun k z => T.Ξ k z / (T.g z * RH.PhotonRenorm.E z)
            analytic := fun k =>
              (T.analytic k).div (T.g_analytic.mul RH.PhotonRenorm.E_differentiable.differentiableOn) hgE
            converges := RH.PhotonDoors.tendstoLocallyUniformlyOn_div_of_mul RH.PhotonDoors.isOpen_U
              (T.g_analytic.continuousOn.mul RH.PhotonRenorm.E_differentiable.continuous.continuousOn) hgE hconv }, ?_⟩
  intro K hKU hK
  filter_upwards [T.locallyZeroFree K hKU hK] with k hk
  intro z hz
  exact div_ne_zero (hk z hz) (hgE z (hKU hz))

end RH.SymmetricLevels
