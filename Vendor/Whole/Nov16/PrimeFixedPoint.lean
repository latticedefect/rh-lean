-- VENDORED from intake/raw/plans_2026-11-16/blowup_reader/PrimeFixedPoint.lean@c44ec74e4 (whole file, sealed as it is; source sha256 1eedf63eecc1e91b37eb4b3328dda42ed6794da04a659bb9906be7935c2c517b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. One prime's map `f ↦ h + f(p·)` is a contraction in the sections door's strip norm, its fixed point has the
-- local Euler factor as Mellin multiplier, and the door: a correction of the partial Euler products that makes
-- `ζ · ∏(1 − p^{−s}) · W_P` tend to `1` on the strip right of the line gives RH.
import Mathlib
import Definitions.Def_U63_Sections
import Vendor.Nov14.Sections
import Theorems.Thm_RH_Sections_mellinConvergent_dilate
import Theorems.Thm_RH_Sections_hasMellin_dilate_periodizedReg
import Theorems.Thm_RH_Sections_hasMellin_section_of_zeta_eq_zero
import Theorems.Thm_RH_Sections_wt_pos
import Theorems.Thm_RH_Sections_dualK_Ioc
import Theorems.Thm_RH_Sections_dualK_Ioi
import Theorems.Thm_RH_Sections_integrableOn_dualK_Ioc
import Theorems.Thm_RH_Sections_integral_dualK_Ioc
import Theorems.Thm_RH_Sections_integrableOn_dualK_Ioi
import Theorems.Thm_RH_Sections_integral_dualK_Ioi
import Theorems.Thm_RH_Sections_integrableOn_dualK
import Theorems.Thm_RH_Sections_integral_dualK
import Theorems.Thm_RH_Sections_mass_pos
import Theorems.Thm_RH_Sections_pointwise_le
import Theorems.Thm_RH_Sections_sq_le_of_forall
import Theorems.Thm_RH_Sections_mellin_bound
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_close
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_approx
import Theorems.Thm_RH_Sections_riemannHypothesis_of_approx
import Theorems.Thm_RH_Sections_riemannHypothesis_of_approx_xi
import Theorems.Thm_RH_Sections_tame_zero
import Theorems.Thm_RH_Sections_Tame_add
import Theorems.Thm_RH_Sections_Tame_smul
import Theorems.Thm_RH_Sections_Tame_dilate
import Theorems.Thm_RH_Sections_measurable_wt
import Theorems.Thm_RH_Sections_wt_le
import Theorems.Thm_RH_Sections_Tame_finiteNorm
import Theorems.Thm_RH_Sections_isBigO_exp_neg_mul_sq
import Theorems.Thm_RH_Sections_periodizedReg_eq
import Theorems.Thm_RH_Sections_tame_periodizedReg
import Theorems.Thm_RH_Sections_tame_xi
import Theorems.Thm_RH_Sections_tame_of_mem_sections
import Theorems.Thm_RH_Sections_finiteNorm_section_sub_xi
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_section_close_xi
import Theorems.Thm_RH_Sections_riemannHypothesis_of_dist_xi
import Definitions.Def_U63_SectionsLevel
import Vendor.Nov14.SectionsLevel
import Theorems.Thm_RH_Sections_prime_of_mem_primesLe
import Theorems.Thm_RH_Sections_hasMellin_grass_eulerDet
import Theorems.Thm_RH_Sections_natCast_cpow_neg_re_im
import Theorems.Thm_RH_Sections_norm_natCast_cpow_neg_lt_one
import Theorems.Thm_RH_Sections_one_sub_cpow_ne_zero
import Theorems.Thm_RH_Sections_logDeriv_eulerDet
import Theorems.Thm_RH_Sections_local_factor_eq
import Theorems.Thm_RH_Sections_Ex_eq_archKernel_sub_logDeriv
import Theorems.Thm_RH_Sections_pfLevel_of_grass_completion
import Theorems.Thm_RH_Sections_riemannHypothesis_of_grass_completions
import Definitions.Def_U63_SectionsGrassmann
import Vendor.Nov14.SectionsGrassmann
import Theorems.Thm_RH_Sections_sum_powerset_neg_one_pow_mul_prod
import Theorems.Thm_RH_Sections_sum_powerset_dvd
import Theorems.Thm_RH_Sections_xi_nonneg
import Theorems.Thm_RH_Sections_summable_xi
import Theorems.Thm_RH_Sections_periodized_mul
import Theorems.Thm_RH_Sections_grass_periodized
import Theorems.Thm_RH_Sections_grass_periodized_eq
import Theorems.Thm_RH_Sections_roughTail_le
import Theorems.Thm_RH_Sections_grass_poleTerm
import Theorems.Thm_RH_Sections_grass_sub
import Theorems.Thm_RH_Sections_grass_periodizedReg
import Theorems.Thm_RH_Sections_grass_mem_sections
import Theorems.Thm_RH_Sections_hasMellin_finset_sum
import Theorems.Thm_RH_Sections_natCast_prod_cpow
import Theorems.Thm_RH_Sections_hasMellin_grass
import Theorems.Thm_RH_Sections_hasMellin_grass_sub_xi
import Theorems.Thm_RH_Sections_euler_error_le
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_grass_close

/-!
# One prime's fixed point and the corrected-blow-up door

For `p ≥ 1` the dilation `f ↦ f(p·)` contracts the weighted square norm of the strip `(a, b)` by `p^{−2a}`
(`normSq_comp_mul_le`), so the per-prime map `f ↦ h + f(p·)` contracts geometrically (`primeMap_contracts`). A fixed
point `F = h + F(p·)` has the local Euler factor as Mellin multiplier: `(1 − p^{−s}) 𝓜F(s) = 𝓜h(s)`
(`mellin_fixedPoint`).

The door is `riemannHypothesis_of_corrected_tendsto`: if a correction `W` of the partial Euler products makes
`ζ(s) · ∏_{p≤P}(1 − p^{−s}) · W P s` tend to `1` at every `s` with `½ < Re s < 1`, the Riemann hypothesis holds. It
applies `RH.riemann_hypothesis_of_zeta_ne_zero`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.BlowupReader

open MeasureTheory Set Filter Topology RH.Sections

/-! ### One prime's map contracts in the strip norm -/

/-- For `p ≥ 1`, `a ≤ b` and `v > 0`, the strip weight at `v/p` is at most `p^{1−2a}` times the weight at `v`. On the
blow-up route: the change of variables `v = pu` in the strip norm of `f(p·)`. -/
lemma wt_div_le {a b p v : ℝ} (hab : a ≤ b) (hp : 1 ≤ p) (hv : 0 < v) :
    wt a b (v / p) ≤ p ^ (1 - 2 * a) * wt a b v := by
  have hp0 : 0 < p := by linarith
  have hpow : ∀ c : ℝ, (v / p) ^ c = p ^ (-c) * v ^ c := fun c => by
    rw [Real.div_rpow hv.le hp0.le, Real.rpow_neg hp0.le]; ring
  unfold wt
  by_cases h1 : v ≤ 1
  · have h2 : v / p ≤ 1 := by rw [div_le_one hp0]; linarith
    rw [if_pos h2, if_pos h1, hpow]; ring_nf; exact le_rfl
  · push Not at h1
    rw [if_neg (not_le.mpr h1)]
    by_cases h2 : v / p ≤ 1
    · rw [if_pos h2, hpow, show -(2 * a - 1) = 1 - 2 * a by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1.le (by linarith))
        (Real.rpow_nonneg hp0.le _)
    · rw [if_neg h2, hpow, show -(2 * b - 1) = 1 - 2 * b by ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp (by linarith))
        (Real.rpow_nonneg hv.le _)

/-- For `p ≥ 1`, `a ≤ b` and `f` of finite strip norm, `‖f(p·)‖² ≤ p^{−2a} ‖f‖²` in the weighted square norm of the
strip `(a, b)`. On the blow-up route: one prime's dilation contracts, so the per-prime map contracts. -/
theorem normSq_comp_mul_le {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : FiniteNorm a b f) :
    normSq a b (fun u => f (p * u)) ≤ p ^ (-2 * a) * normSq a b f := by
  have hp0 : 0 < p := by linarith
  unfold normSq
  have hsub : ∫ u in Ioi (0 : ℝ), f (p * u) ^ 2 * wt a b u
      = p⁻¹ * ∫ v in Ioi (0 : ℝ), f v ^ 2 * wt a b (v / p) := by
    have := integral_comp_mul_left_Ioi (fun v => f v ^ 2 * wt a b (v / p)) 0 hp0
    rw [mul_zero, smul_eq_mul] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [mul_div_cancel_left₀ u hp0.ne']
  rw [hsub]
  have hmono : ∫ v in Ioi (0 : ℝ), f v ^ 2 * wt a b (v / p)
      ≤ ∫ v in Ioi (0 : ℝ), p ^ (1 - 2 * a) * (f v ^ 2 * wt a b v) := by
    refine integral_mono_of_nonneg ?_ (hf.2.const_mul _) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
      exact mul_nonneg (sq_nonneg _) (wt_pos a b (div_pos hv hp0)).le
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_
      have := wt_div_le hab hp hv
      calc f v ^ 2 * wt a b (v / p) ≤ f v ^ 2 * (p ^ (1 - 2 * a) * wt a b v) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = p ^ (1 - 2 * a) * (f v ^ 2 * wt a b v) := by ring
  rw [integral_const_mul] at hmono
  have hpi : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  calc p⁻¹ * ∫ v in Ioi (0 : ℝ), f v ^ 2 * wt a b (v / p)
      ≤ p⁻¹ * (p ^ (1 - 2 * a) * ∫ v in Ioi (0 : ℝ), f v ^ 2 * wt a b v) :=
        mul_le_mul_of_nonneg_left hmono hpi
    _ = p ^ (-2 * a) * ∫ v in Ioi (0 : ℝ), f v ^ 2 * wt a b v := by
        rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hp0]; ring_nf

/-- The per-prime map `T_p h f = h + f(p·)`, whose fixed point is `Σ_k h(p^k ·)`. On the blow-up route: the map whose
fixed point carries one prime's Euler factor. -/
def primeMap (p : ℝ) (h f : ℝ → ℝ) : ℝ → ℝ := fun u => h u + f (p * u)

/-- After `k` steps of the per-prime map, the difference of two starts `f` and `g` is `f − g` dilated by `p^k`. On the
blow-up route: the iterates of `T_p` contract geometrically. -/
lemma primeMap_iterate_sub (p : ℝ) (h f g : ℝ → ℝ) (k : ℕ) :
    (primeMap p h)^[k] f - (primeMap p h)^[k] g = fun u => (f - g) (p ^ k * u) := by
  induction k with
  | zero => funext u; simp
  | succ k ih =>
    funext u
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := congrFun ih (p * u)
    simp only [Pi.sub_apply] at this ⊢
    simp only [primeMap]
    rw [show p ^ (k + 1) * u = p ^ k * (p * u) by ring]
    linarith

/-- For `p ≥ 1`, `a ≤ b` and starts `f`, `g` at finite strip distance, `‖T_p^k f − T_p^k g‖² ≤ (p^k)^{−2a} ‖f − g‖²`.
On the blow-up route: as in Banach's fixed point theorem, the per-prime map is a geometric contraction in the strip
norm. -/
theorem primeMap_contracts {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p) (h f g : ℝ → ℝ) (hfg : FiniteNorm a b (f - g))
    (k : ℕ) :
    normSq a b ((primeMap p h)^[k] f - (primeMap p h)^[k] g) ≤ (p ^ k) ^ (-2 * a) * normSq a b (f - g) := by
  rw [primeMap_iterate_sub]
  exact normSq_comp_mul_le hab (one_le_pow₀ hp) hfg

/-! ### The fixed point's closed form -/

/-- If `F = h + F(p·)` on `(0, ∞)` and both have convergent Mellin transforms at `s`, then `(1 − p^{−s}) 𝓜F(s) =
𝓜h(s)`. On the blow-up route: one prime's fixed point carries the local Euler factor. -/
theorem mellin_fixedPoint {p : ℝ} (hp : 0 < p) {F h : ℝ → ℂ} {s : ℂ}
    (hfix : ∀ u, 0 < u → F u = h u + F (p * u)) (hF : MellinConvergent F s) (hh : MellinConvergent h s) :
    (1 - (p : ℂ) ^ (-s)) * mellin F s = mellin h s := by
  have hFp : MellinConvergent (fun t => F (p * t)) s := (MellinConvergent.comp_mul_left hp).2 hF
  have hsum : mellin F s = mellin h s + mellin (fun t => F (p * t)) s := by
    unfold mellin
    rw [← integral_add hh hFp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [hfix u hu, smul_add]
  rw [mellin_comp_mul_left F s hp, smul_eq_mul] at hsum
  linear_combination hsum

/-! ### The door -/

/-- The partial Euler product `∏_{p ≤ P}(1 − p^{−s})` over the primes `≤ P`, as `RH.Sections.eulerDet` of those
primes. On the blow-up route: the products whose blow-ups the correction `W` removes. -/
def partialDet (P : ℕ) (s : ℂ) : ℂ := RH.Sections.eulerDet ((Finset.range (P + 1)).filter Nat.Prime) s

/-- For any correction `W`, the Ward term `exp(li(P^{1−s}))` among them: if `ζ(s) · ∏_{p≤P}(1 − p^{−s}) · W P s → 1`
as `P → ∞` at every `s` with `½ < Re s < 1`, the Riemann hypothesis holds. The door of the blow-up route, through
`RH.riemann_hypothesis_of_zeta_ne_zero`: its input is that what is left of the partial Euler products after their
blow-ups are removed converges on the strip right of the line. -/
theorem riemannHypothesis_of_corrected_tendsto (W : ℕ → ℂ → ℂ)
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
      Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * W P s) atTop (𝓝 1)) :
    RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs => ?_
  rcases lt_or_ge s.re 1 with h1 | h1
  · intro hz
    have h0 : Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * W P s) atTop (𝓝 0) := by
      simp only [hz, zero_mul]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique (h s hs h1) h0)
  · exact riemannZeta_ne_zero_of_one_le_re h1

end RH.BlowupReader

#print axioms RH.BlowupReader.wt_div_le
#print axioms RH.BlowupReader.normSq_comp_mul_le
#print axioms RH.BlowupReader.primeMap_iterate_sub
#print axioms RH.BlowupReader.primeMap_contracts
#print axioms RH.BlowupReader.mellin_fixedPoint
#print axioms RH.BlowupReader.riemannHypothesis_of_corrected_tendsto
