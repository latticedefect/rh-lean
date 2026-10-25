import BrandtBridge.PhotonRenorm

/-!
# Symmetric photon levels with their visible zeros on the line (2026-10-20)

Port of `openai-math/lean/OAI/Bridge/SymmetricLevels.lean` to the Mathlib-only tree (2026-10-25): `LFunction η₀`
replaced by `riemannZeta · L(χ₋₃)` (`PhotonSector.Leta0`), `regularizedL` by
`PhotonSector.regularizedL`.

`TowerProbe.photon_towerZeros_exists` and `PhotonRenorm.renormalizedTower_exists` constrain the levels only through
their limit. The constant tower `R_k = L_*` satisfies both if RH holds, so as written neither target uses anything
the levels do. This file puts the level's own property into the tower as a field.

The levels are the symmetrized photon levels `Ξ_p = ½[Λ_R(s) + Λ_R(1 − s)]` of `photon_xi_count.sage`:
* `sym`: `Ξ_k(1 − s) = Ξ_k(s)`;
* `real_coeffs`: `Ξ_k(s̄) = conj Ξ_k(s)`;
* `converges`: locally uniformly on `Re s > ½`, to the completed photon target `g · (s − 1)L(η₀) · E`, with `g`
  analytic and zero-free there (the Γ-factor and conductor normalization);
* **`visible_on_line`, the level-intrinsic field**: every zero of `Ξ_k` below the visible height `H_k` lies on
  `Re s = ½`, with `H_k → ∞`.

Data (`PHOTON_RESULTS.md`): at `p = 50021`, all 16 zeros of `Ξ_p` in `[−½, 3/2] × [0.3, 20]` are on the line. At
`p = 5003` and `20021` the off-line zeros are collided pairs (a zero of `L` next to a Ward zero of `E`) above the
level's front, and they return to the line as `p` grows.

Proved here (standard axioms):
* `real_on_line`: `Ξ_k(½ + it)` is real. So a simple zero on the line is a sign change, which a small symmetric
  real perturbation cannot move off the line.
* `zero_quadruple`: off the line, zeros come in fours `s, 1 − s, s̄, 1 − s̄`.
* `locallyZeroFree`: each compact part of `Re s > ½` is eventually zero-free for the levels.
* `toPhotonTower`, `riemannHypothesis_of_symmetricLevels`: such a tower gives RH, through Hurwitz and
  `PhotonSector.riemannHypothesis_of_photonTower`.

Open: `symmetricLevelTower_exists`, built from the CM(−108) levels with `visible_on_line` proved level by level.
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Complex

namespace Bridge.SymmetricLevels
open Bridge.Hurwitz Bridge.PhotonSector Bridge.PhotonRenorm

/-- **Symmetric photon levels with their visible zeros on the line.** -/
structure SymmetricLevelTower where
  Ξ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Ξ k) U
  sym : ∀ k s, Ξ k (1 - s) = Ξ k s
  real_coeffs : ∀ k s, Ξ k (starRingEnd ℂ s) = starRingEnd ℂ (Ξ k s)
  g : ℂ → ℂ
  g_analytic : DifferentiableOn ℂ g U
  g_ne : ∀ s ∈ U, g s ≠ 0
  converges : TendstoLocallyUniformlyOn Ξ
    (fun s => g s * (regularizedL s * E s)) atTop U
  H : ℕ → ℝ
  H_tendsto : Tendsto H atTop atTop
  /-- **The level-intrinsic field:** the zeros the level can see lie on the line. -/
  visible_on_line : ∀ k s, |s.im| < H k → Ξ k s = 0 → s.re = 1 / 2

namespace SymmetricLevelTower

variable (T : SymmetricLevelTower)

/-- **A symmetric level is real on the critical line.** -/
theorem real_on_line (k : ℕ) (t : ℝ) : (T.Ξ k (1 / 2 + t * I)).im = 0 := by
  have hc : starRingEnd ℂ (1 / 2 + t * I) = 1 - (1 / 2 + t * I) := by
    apply Complex.ext <;> norm_num
  have h := T.real_coeffs k (1 / 2 + t * I)
  rw [hc, T.sym] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith

/-- **Off-line zeros come in fours.** -/
theorem zero_quadruple (k : ℕ) {s : ℂ} (hs : T.Ξ k s = 0) :
    T.Ξ k (1 - s) = 0 ∧ T.Ξ k (starRingEnd ℂ s) = 0 ∧ T.Ξ k (1 - starRingEnd ℂ s) = 0 := by
  have h2 : T.Ξ k (starRingEnd ℂ s) = 0 := by rw [T.real_coeffs, hs, map_zero]
  exact ⟨by rw [T.sym, hs], h2, by rw [T.sym, h2]⟩

/-- **Each compact part of `Re s > ½` is eventually zero-free.** -/
theorem locallyZeroFree : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Ξ k z ≠ 0 := by
  intro K hKU hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun z : ℂ => z.im) Complex.continuous_im.continuousOn
  filter_upwards [T.H_tendsto.eventually_gt_atTop B] with k hk z hz h0
  have hzim : |z.im| < T.H k := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hB z hz) hk
  have hre := T.visible_on_line k z hzim h0
  have hU : (1 / 2 : ℝ) < z.re := hKU hz
  linarith

/-- **Dividing by the normalization and the Ramanujan factor gives a photon tower.** -/
def toPhotonTower : PhotonTower where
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

theorem toPhotonTower_locallyZeroFree : T.toPhotonTower.LocallyZeroFree := by
  intro K hKU hK
  filter_upwards [T.locallyZeroFree K hKU hK] with k hk z hz
  exact div_ne_zero (hk z hz) (mul_ne_zero (T.g_ne z (hKU hz)) (E_ne_zero (hKU hz)))

end SymmetricLevelTower

/-- **RH from symmetric photon levels with their visible zeros on the line.** -/
theorem riemannHypothesis_of_symmetricLevels (T : SymmetricLevelTower) : RiemannHypothesis :=
  riemannHypothesis_of_photonTower T.toPhotonTower T.toPhotonTower_locallyZeroFree

/-- **The target (open).** Symmetric levels from the CM(−108) photon tower, with `visible_on_line` proved level by
level. -/
theorem symmetricLevelTower_exists : Nonempty SymmetricLevelTower := by
  -- OPEN INPUT (same as source)
  sorry

/-- RH, conditional on the open target. -/
theorem riemannHypothesis_of_symmetric : RiemannHypothesis := by
  obtain ⟨T⟩ := symmetricLevelTower_exists
  exact riemannHypothesis_of_symmetricLevels T

end Bridge.SymmetricLevels

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.real_on_line
#print axioms BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.zero_quadruple
#print axioms BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.locallyZeroFree
#print axioms BrandtBridge.Bridge.SymmetricLevels.riemannHypothesis_of_symmetricLevels
#print axioms BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.toPhotonTower
#print axioms BrandtBridge.Bridge.SymmetricLevels.SymmetricLevelTower.toPhotonTower_locallyZeroFree
#print axioms BrandtBridge.Bridge.SymmetricLevels.symmetricLevelTower_exists
#print axioms BrandtBridge.Bridge.SymmetricLevels.riemannHypothesis_of_symmetric
