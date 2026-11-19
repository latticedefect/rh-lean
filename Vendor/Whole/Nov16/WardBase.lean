-- VENDORED from intake/raw/plans_2026-11-16/blowup_reader/WardBase.lean@4b16eef1d (whole file, sealed as it is; source sha256 9d565d3bca61d066106e3fc9dce5224bd2192dca473272abb3cf380b3a992545): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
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
import Definitions.Def_FoldStep
import Definitions.Def_RH_Triangle_FoldOrbits
import Theorems.Thm_RH_FoldStepChase_rungs_definite_iff_zeroFree
import Theorems.Thm_RH_FoldStepChase_rh_iff_abscissa
import Theorems.Thm_RH_FoldOrbits_rh_of_rungDefinite

/-!
# Ward convergence and the rung ladder

Ward's corrected Euler product `ζ(s) · ∏_{p ≤ P}(1 − p^{−s}) · exp(li(P^{1−s}))`, with the Ward factor in its `Re s > 1`
form `exp(−∫_P^∞ u^{−s}/log u du)`, tends to `1` on `Re s > 1` (`ward_tendsto_of_one_lt_re`): the top rung `D = 4`. Any
correction `W` with `ζ · ∏ · W → 1` on `θ < Re s < 1` makes `ζ` zero-free on `Re s > θ` (`zeroFreeAbove_of_corrected_tendsto`)
and every rung `D ∈ (4θ, 4]` definite (`rungs_of_corrected_tendsto`). At `θ = ½` it gives the Riemann hypothesis through the
rungs (`riemannHypothesis_of_ward_convergence`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.BlowupReader

open MeasureTheory Set Filter Topology Complex RH.FoldStepChase RH.FoldOrbits

/-- The partial Euler product over the primes `≤ P` (the sections' `eulerDet`). -/
def partialDet (P : ℕ) (s : ℂ) : ℂ := RH.Sections.eulerDet ((Finset.range (P + 1)).filter Nat.Prime) s

/-- The Ward integral `∫_P^∞ u^{−s}/log u du`; on `Re s > 1` it is `E₁((s−1) log P) = −li(P^{1−s})`. -/
def wardInt (P : ℕ) (s : ℂ) : ℂ := ∫ u in Ioi (P : ℝ), (u : ℂ) ^ (-s) / (Real.log u : ℂ)

/-- The Ward factor `exp(li(P^{1−s}))` in its `Re s > 1` form `exp(−∫_P^∞ u^{−s}/log u du)`. -/
def ward (P : ℕ) (s : ℂ) : ℂ := Complex.exp (-wardInt P s)

/-- On `Re s > 1`, `ζ(s) ∏_{p≤P}(1 − p^{−s}) → 1`.
Proof path: the Euler half of Ward convergence at the top rung (Mathlib's `riemannZeta_eulerProduct`). -/
theorem euler_part_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun P : ℕ => riemannZeta s * partialDet P s) atTop (𝓝 1) := by
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  set e : ℕ → ℂ := fun P => ∏ p ∈ Nat.primesBelow (P + 1), (1 - (p : ℂ) ^ (-s))⁻¹ with he
  have hE : Tendsto e atTop (𝓝 (riemannZeta s)) :=
    (riemannZeta_eulerProduct hs).comp (tendsto_add_atTop_nat 1)
  have heq : ∀ P : ℕ, partialDet P s = (e P)⁻¹ := by
    intro P
    simp only [he, partialDet, RH.Sections.eulerDet, Nat.primesBelow, Finset.prod_inv_distrib, inv_inv]
  have := (hE.inv₀ hz).const_mul (riemannZeta s)
  rw [mul_inv_cancel₀ hz] at this
  exact this.congr fun P => by rw [heq P]

/-- For `u ≥ 3` and `Re s = σ`, `‖u^{−s}/log u‖ ≤ u^{−σ}`. Proof path: the bound that sends the Ward integral to `0`. -/
lemma norm_ward_integrand_le {s : ℂ} {u : ℝ} (hu : 3 ≤ u) :
    ‖(u : ℂ) ^ (-s) / (Real.log u : ℂ)‖ ≤ u ^ (-s.re) := by
  have hu0 : 0 < u := by linarith
  have hlog : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]; exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hu
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith), neg_re]
  exact div_le_self (Real.rpow_nonneg hu0.le _) hlog

/-- On `Re s > 1` the Ward integral tends to `0`: `‖∫_P^∞ u^{−s}/log u‖ ≤ P^{1−σ}/(σ − 1)` for `P ≥ 3`.
Proof path: the counterterm half of Ward convergence at the top rung. -/
theorem wardInt_tendsto_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun P : ℕ => wardInt P s) atTop (𝓝 0) := by
  have hσ : -s.re < -1 := by linarith
  have hbound : ∀ P : ℕ, 3 ≤ P → ‖wardInt P s‖ ≤ (P : ℝ) ^ (-s.re + 1) / (s.re - 1) := by
    intro P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hP3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
    have hint := integrableOn_Ioi_rpow_of_lt hσ hP0
    calc ‖wardInt P s‖ ≤ ∫ u in Ioi (P : ℝ), u ^ (-s.re) :=
          norm_integral_le_of_norm_le hint
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
              norm_ward_integrand_le (hP3.trans (le_of_lt hu)))
      _ = (P : ℝ) ^ (-s.re + 1) / (s.re - 1) := by
          rw [integral_Ioi_rpow_of_lt hσ hP0, show (-s.re + 1) = -(s.re - 1) by ring, div_neg, neg_div, neg_neg]
  have hlim : Tendsto (fun P : ℕ => (P : ℝ) ^ (-s.re + 1) / (s.re - 1)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop
    have h2 := this.div_const (s.re - 1)
    rw [zero_div] at h2
    refine h2.congr fun P => ?_
    simp only [Function.comp, neg_sub]; ring_nf
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨3, hbound⟩) hlim

/-- **Ward convergence at the top rung:** on `Re s > 1`, `ζ(s) · ∏_{p≤P}(1 − p^{−s}) · exp(li(P^{1−s})) → 1`.
Proof path: the base of the Ward route; the open input is the same convergence on `½ < Re s ≤ 1`. -/
theorem ward_tendsto_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * ward P s) atTop (𝓝 1) := by
  have hw : Tendsto (fun P : ℕ => ward P s) atTop (𝓝 1) := by
    have := (wardInt_tendsto_zero hs).neg.cexp
    simpa [ward] using this
  simpa using (euler_part_tendsto hs).mul hw

/-- Any correction `W` with `ζ · ∏ · W → 1` on `θ < Re s < 1` (`θ ≥ ½`) makes `ζ` zero-free on `Re s > θ`.
Proof path: Ward convergence on a half-plane is a zero-free half-plane (at a zero the sequence is `0`). -/
theorem zeroFreeAbove_of_corrected_tendsto {θ : ℝ} (W : ℕ → ℂ → ℂ)
    (h : ∀ s : ℂ, θ < s.re → s.re < 1 → Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * W P s) atTop (𝓝 1)) :
    ZeroFreeAbove θ := by
  intro s hs
  rcases lt_or_ge s.re 1 with h1 | h1
  · intro hz
    have h0 : Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * W P s) atTop (𝓝 0) := by
      simp only [hz, zero_mul]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique (h s hs h1) h0)
  · exact riemannZeta_ne_zero_of_one_le_re h1

/-- **The rungs in Ward coordinates:** Ward convergence (any correction `W`) on `θ < Re s < 1`, `θ ≥ ½`, makes every rung
`D ∈ (4θ, 4]` definite. Proof path: each rung below the top is Ward convergence down to `Re s = D/4`; through
`rungs_definite_iff_zeroFree`. -/
theorem rungs_of_corrected_tendsto {θ : ℝ} (hθ : 1 / 2 ≤ θ) (W : ℕ → ℂ → ℂ)
    (h : ∀ s : ℂ, θ < s.re → s.re < 1 → Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * W P s) atTop (𝓝 1)) :
    ∀ D : ℝ, 4 * θ < D → D ≤ 4 → RungDefinite D :=
  (rungs_definite_iff_zeroFree hθ).2 (zeroFreeAbove_of_corrected_tendsto W h)

/-- The top rung in Ward coordinates: `ZeroFreeAbove 1`, from Ward convergence on `Re s > 1` with the actual Ward factor.
Proof path: the base case of the rung ladder read as Ward convergence. -/
theorem zeroFreeAbove_one_of_ward : ZeroFreeAbove 1 := fun _ hs => riemannZeta_ne_zero_of_one_lt_re hs

/-- **The Ward door.** If some correction `W` makes `ζ(s) · ∏_{p ≤ P}(1 − p^{−s}) · W P s → 1` at every `s` with
`½ < Re s < 1`, then Mathlib's `RiemannHypothesis` holds.
Proof path: Ward convergence down to `Re s = ½` makes every rung `2 < D ≤ 4` definite (`rungs_of_corrected_tendsto`), and the
fold route's door `rh_of_rungDefinite` closes. The open input is the convergence on the critical strip's right half. -/
theorem riemannHypothesis_of_ward_convergence (W : ℕ → ℂ → ℂ)
    (h : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
      Tendsto (fun P : ℕ => riemannZeta s * partialDet P s * W P s) atTop (𝓝 1)) :
    RiemannHypothesis :=
  rh_of_rungDefinite fun D hD h4 => rungs_of_corrected_tendsto le_rfl W h D (by linarith) h4

end RH.BlowupReader

#print axioms RH.BlowupReader.euler_part_tendsto
#print axioms RH.BlowupReader.wardInt_tendsto_zero
#print axioms RH.BlowupReader.ward_tendsto_of_one_lt_re
#print axioms RH.BlowupReader.zeroFreeAbove_of_corrected_tendsto
#print axioms RH.BlowupReader.rungs_of_corrected_tendsto
#print axioms RH.BlowupReader.riemannHypothesis_of_ward_convergence
