-- VENDORED from intake/raw/plans_2026-11-15/compositions/Compositions.lean@d53ba084e (whole file, sealed as it is; source sha256 78dba373dacb7cfd0860a18233682add8507184095248443115a3a09abccf08c): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "do we wire it all in and togther", "Yes, both in order").
-- Doors that compose proved statements which no door applied (read off `dag/intake_graph.jsonl` and `dag/routes.jsonl`):
-- the rung route's two operator theorems (sealed `rungMap_of_isometry`, `rungMap_of_contraction`) with the sealed door at
-- the bottom rung, and Connes–van Suijlekom's Proposition 4.1 for a continuous density (`specialQ_continuousOn`,
-- `plans_2026-11-08/connes_quadratic/Prop41.lean`) with the ground-state door of `plans_2026-11-10/wire_connes`.
-- Intake only: not built, not in the DAG.
import Theorems.Thm_RH_RungRoute_rungMap_of_contraction
import Theorems.Thm_RH_RungRoute_rungMap_of_isometry
import Theorems.Thm_RH_Connections_Wire_riemannHypothesis_of_rungMap_two
import Vendor.Whole.Nov10.WireConnes
import Definitions.Def_U63_ConnesQuadProp41
import Vendor.Nov08.ConnesQuadProp41
import Theorems.Thm_RH_ConnesVSQuad_star_mul_exp
import Theorems.Thm_RH_ConnesVSQuad_integrand_pos
import Theorems.Thm_RH_ConnesVSQuad_integrand_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_pos
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_neg
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_off
import Theorems.Thm_RH_ConnesVSQuad_convStar_Ub_diag
import Theorems.Thm_RH_ConnesVSQuad_exp_arg
import Theorems.Thm_RH_ConnesVSQuad_qPt_off
import Theorems.Thm_RH_ConnesVSQuad_qPt_diag
import Theorems.Thm_RH_ConnesVSQuad_qPt_re
import Theorems.Thm_RH_ConnesVSQuad_psiDirac_int
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiDirac
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDirac_int
import Theorems.Thm_RH_ConnesVSQuad_psiDirac_neg
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDirac_neg
import Theorems.Thm_RH_ConnesVSQuad_qPt_off_psi
import Theorems.Thm_RH_ConnesVSQuad_qPt_diag_psi
import Theorems.Thm_RH_ConnesVSQuad_qPt_zero
import Theorems.Thm_RH_ConnesVSQuad_specialQ_add
import Theorems.Thm_RH_ConnesVSQuad_deriv_psiDiracComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_dirac
import Theorems.Thm_RH_ConnesVSQuad_psiDensity_eq
import Theorems.Thm_RH_ConnesVSQuad_continuous_psiDirac_left
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_psiDirac_mul
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiDensity
import Theorems.Thm_RH_ConnesVSQuad_specialQ_density
import Theorems.Thm_RH_ConnesVSQuad_specialQ_continuousOn
import Theorems.Thm_RH_ConnesVSQuad_specialQ_pole
import Theorems.Thm_RH_ConnesVSQuad_specialQ_primeComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_pole_primeComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_smul
import Theorems.Thm_RH_ConnesVSQuad_specialQ_congr
import Theorems.Thm_RH_ConnesVSQuad_specialQ_delta
import Theorems.Thm_RH_ConnesVSQuad_aestronglyMeasurable_of_mul
import Theorems.Thm_RH_ConnesVSQuad_abs_psiDirac_sub_le
import Theorems.Thm_RH_ConnesVSQuad_abs_derivPsi_sub_le
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FP
import Theorems.Thm_RH_ConnesVSQuad_hasDerivAt_psiFP
import Theorems.Thm_RH_ConnesVSQuad_specialQ_FP
import Theorems.Thm_RH_ConnesVSQuad_abs_mul_levyW_le
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_mul_levyW
import Theorems.Thm_RH_ConnesVSQuad_specialQ_arch
import Theorems.Thm_RH_ConnesVSQuad_specialQ_weilKernel
import Theorems.Thm_RH_ConnesVSQuad_dotProduct_trunc
import Theorems.Thm_RH_ConnesVSQuad_qForm_add
import Theorems.Thm_RH_ConnesVSQuad_phiV_zero
import Theorems.Thm_RH_ConnesVSQuad_integrable_Ub_pos
import Theorems.Thm_RH_ConnesVSQuad_integrable_Ub_neg
import Theorems.Thm_RH_ConnesVSQuad_star_fV_mul
import Theorems.Thm_RH_ConnesVSQuad_convStar_fV
import Theorems.Thm_RH_ConnesVSQuad_phiV_eq
import Theorems.Thm_RH_ConnesVSQuad_norm_convStar_le
import Theorems.Thm_RH_ConnesVSQuad_convStar_self_zero
import Theorems.Thm_RH_ConnesVSQuad_integrable_normSq_fV
import Theorems.Thm_RH_ConnesVSQuad_abs_phiV_le
import Theorems.Thm_RH_ConnesVSQuad_qPt_re_kC
import Theorems.Thm_RH_ConnesVSQuad_continuous_kC
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_fun_sum
import Theorems.Thm_RH_ConnesVSQuad_integral_sum_sum
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_density_qPt
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FPd
import Theorems.Thm_RH_ConnesVSQuad_intervalIntegrable_FP_qPt
import Theorems.Thm_RH_ConnesVSQuad_qForm_qDirac
import Theorems.Thm_RH_ConnesVSQuad_qForm_qDensity
import Theorems.Thm_RH_ConnesVSQuad_qForm_qArch
import Theorems.Thm_RH_ConnesVSQuad_levyW_nonneg'
import Theorems.Thm_RH_ConnesVSQuad_archPair_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_integral_pole
import Theorems.Thm_RH_ConnesVSQuad_pole_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_primes_phiV_ge
import Theorems.Thm_RH_ConnesVSQuad_differentiableAt_psiArch
import Theorems.Thm_RH_ConnesVSQuad_differentiableAt_psiDiracComb
import Theorems.Thm_RH_ConnesVSQuad_specialQ_qWeil
import Theorems.Thm_RH_ConnesVSQuad_qWeil_lower
import Theorems.Thm_RH_ConnesVSQuad_rayleigh_nonempty
import Theorems.Thm_RH_ConnesVSQuad_rayleigh_lower
import Theorems.Thm_RH_ConnesVSQuad_lamWeil_le_lamStar
import Theorems.Thm_RH_ConnesVSQuad_H1_weil
import Theorems.Thm_RH_ConnesVSQuad_theorem_6_1_weil

set_option autoImplicit false

/-! ### The rung route: an operator realising `ξ′/ξ` -/

namespace RH.RungRoute

open RH.Thesis RH.Thesis.Xi Complex

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Let `W` be an isometry of a complex Hilbert space, `v` a vector and `c` real. If
`ξ′/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` for every `s` with `Re s > ½`, `ξ s ≠ 0`, and every `x` with `x − zWx = v`,
`z = cayD (1/2) s`, then the Riemann hypothesis holds.
Proof path: the rung route with its open input stated as an operator: the isometry gives the rung map at the bottom
rung `D = 2`, and the bottom rung gives RH. -/
theorem riemannHypothesis_of_isometry (W : E →L[ℂ] E) (hW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y) (v : E) (c : ℝ)
    (hF : ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 → ∀ x : E, x - cayD (1 / 2) s • W x = v →
      logDeriv xi s = 2 * inner ℂ v x - inner ℂ v v + c * I) : _root_.RiemannHypothesis := by
  have h24 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  refine RH.Connections.Wire.riemannHypothesis_of_rungMap_two (rungMap_of_isometry (D := 2) W hW v c ?_)
  rw [h24]
  exact hF

/-- Let `W` be a contraction of a complex Hilbert space with defect operator `Dw`
(`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`), `v` a vector and `c` real. If `ξ′/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` for every `s`
with `Re s > ½`, `ξ s ≠ 0`, and every `x` with `x − zWx = v`, `z = cayD (1/2) s`, then the Riemann hypothesis holds.
Proof path: the rung route with its open input stated as an operator: the contraction gives the rung map at the bottom
rung `D = 2`, and the bottom rung gives RH. -/
theorem riemannHypothesis_of_contraction (W Dw : E →L[ℂ] E)
    (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y)) (v : E) (c : ℝ)
    (hF : ∀ s : ℂ, 1 / 2 < s.re → xi s ≠ 0 → ∀ x : E, x - cayD (1 / 2) s • W x = v →
      logDeriv xi s = 2 * inner ℂ v x - inner ℂ v v + c * I) : _root_.RiemannHypothesis := by
  have h24 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  refine RH.Connections.Wire.riemannHypothesis_of_rungMap_two (rungMap_of_contraction (D := 2) W Dw hD v c ?_)
  rw [h24]
  exact hF

end RH.RungRoute

/-! ### Ground states of a continuous density -/

namespace RH.ConnesVSQuad.Wire

open MeasureTheory Filter Topology Matrix RH.ConnesVS

/-- Let `D k` be continuous on `[0, L k]`, `L k > 0`, and `q k = qDensity (L k) (D k)` its matrix. If the truncations
of `q k` are bounded below by `lam k` (H1), have a gap `δ k > 0` above `lam k` on the vectors orthogonal to `ξ k` (H2),
and admit even unit trial vectors close to `ξ k` with energy below `lam k + ε` (H3), where `ξ k` is even and is the
sequence of Fourier coefficients of a function `g k` square-integrable on `(0, 1]`, and `c k z · ĝ_k(σ_k z)` (`c k`
entire and zero-free) converges locally uniformly to `xiLine`, then the Riemann hypothesis holds.
Proof path: the Connes–van Suijlekom route for any continuous density in place of the Weil matrix; Proposition 4.1
supplies the special form the ground-state door asks for. -/
theorem riemannHypothesis_of_density_ground_states (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (D : ℕ → ℝ → ℝ)
    (hD : ∀ k, ContinuousOn (D k) (Set.Icc 0 (L k))) (lam δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℕ → ℤ → ℝ)
    (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lam k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qDensity (L k) (D k)) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lam k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qDensity (L k) (D k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qDensity (L k) (D k)) N *ᵥ u < lam k + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ) (hcd : ∀ k, Differentiable ℂ (c k))
    (hc : ∀ k z, c k z ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (hconv : TendstoLocallyUniformly (fun k z => c k z * ftOn01 (g k) ((σ k : ℂ) * z))
      RH.ConnectLeeYang.xiLine atTop) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_specialQ_ground_states (fun k => qDensity (L k) (D k))
    (fun k n => deriv (psiDensity (L k) (D k)) n) (fun k n => psiDensity (L k) (D k) n)
    (fun k => specialQ_continuousOn (hL k) (hD k)) lam δ hδ g hg ξ hcoef H1 H2 H3 hev c hcd hc σ hσ hconv

end RH.ConnesVSQuad.Wire

#print axioms RH.RungRoute.riemannHypothesis_of_isometry
#print axioms RH.RungRoute.riemannHypothesis_of_contraction
#print axioms RH.ConnesVSQuad.Wire.riemannHypothesis_of_density_ground_states
