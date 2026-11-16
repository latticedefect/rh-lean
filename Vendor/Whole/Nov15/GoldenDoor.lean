-- VENDORED from intake/raw/plans_2026-11-15/golden_door/GoldenDoor.lean@9f45bbd3 (whole file, sealed as it is; source sha256 eddb1a5f34a1a6e1f95190109eade1a92df8de1ea59a0fbb83c7e7290d43d1a2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "a lot of stuff has been left in intake and not used", "Yes, start wiring").
-- Doors for `plans_2026-11-08/golden_residue` (the Dedekind zeta function of `ℚ(√5)` is `ζ · L(·, χ₅)` right of `1`, and
-- `L(1, χ₅) = 2 log φ / √5`): the sealed `RH.Golden.GoldenRH` is zero-freeness of the continued Dedekind zeta function, and
-- the general one-sided door of `plans_2026-11-15/one_sided_riesz/OneSidedZ` applies to it.
-- Intake only: not built, not in the DAG.
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Nov15.OneSidedZ
import Theorems.Thm_RH_OneSided_landau_core_Z
import Theorems.Thm_RH_OneSided_ne_zero_of_oneSided_general_Z
import Vendor.Nov15.OneSidedDoor
import Theorems.Thm_RH_OneSided_cpow_mul_rpow
import Theorems.Thm_RH_OneSided_re_pow_exp
import Theorems.Thm_RH_OneSided_integrableOn_pow
import Theorems.Thm_RH_OneSided_integral_pow
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_real
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided
import Definitions.Def_NonnegativeMellinBoundary
import Vendor.Nov15.NonnegativeMellinBoundary
import Theorems.Thm_DesertTargetAudit_V305_re_tailExp
import Theorems.Thm_DesertTargetAudit_V305_ofReal_cpow_eq_exp'
import Theorems.Thm_DesertTargetAudit_V305_ofReal_cpow_hasDerivAt
import Theorems.Thm_DesertTargetAudit_V305_norm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_dist_ofReal_ofReal
import Theorems.Thm_DesertTargetAudit_V305_aesm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_aesm_logWeight
import Theorems.Thm_DesertTargetAudit_V305_aesm_logPow
import Theorems.Thm_DesertTargetAudit_V305_logPow_zero
import Theorems.Thm_DesertTargetAudit_V305_logPow_succ
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_tailFun_mono
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_logWeight
import Theorems.Thm_DesertTargetAudit_V305_hint_logPow
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_tailFun_of_real
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_moment
import Theorems.Thm_DesertTargetAudit_V305_hasDerivAt_tailFun
import Theorems.Thm_DesertTargetAudit_V305_hasDerivAt_tailMellin
import Theorems.Thm_DesertTargetAudit_V305_differentiableOn_tailMellin_of_integrable
import Theorems.Thm_DesertTargetAudit_V305_iteratedDeriv_tailMellin
import Theorems.Thm_DesertTargetAudit_V305_iteratedDeriv_eqOn_of_eqOn
import Theorems.Thm_DesertTargetAudit_V305_hasSum_exp_real
import Theorems.Thm_DesertTargetAudit_V305_hasSum_momentTerm
import Theorems.Thm_DesertTargetAudit_V305_integral_momentTerm
import Theorems.Thm_DesertTargetAudit_V305_integrableOn_real_of_summable_moments
import Theorems.Thm_DesertTargetAudit_V305_tailMellin_logPow_real
import Theorems.Thm_DesertTargetAudit_V305_taylor_coeff_algebra
import Theorems.Thm_DesertTargetAudit_V305_taylor_step
import Theorems.Thm_DesertTargetAudit_V305_nonnegative_mellin_integrable_of_entire_relation
import Theorems.Thm_RH_Collab_Mellin_zetaReg_one
import Theorems.Thm_RH_Golden_zeta_ne_zero_of_goldenRH
import Theorems.Thm_RH_Golden_golden_ne_zero_of_one_le_re
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.GoldenResidue

open RH.Golden RH.Collab.Mellin NumberField Set Filter Topology MeasureTheory
open DesertTargetAudit.V305

/-! ### The regular golden function -/

/-- The regular golden function `zetaReg(s) · L(s, χ₅)`: `(s − 1) ζ(s) L(s, χ₅)` away from `1`, with its value at `1`.
Proof path: the function whose zeros `GoldenRH` is about, in the entire form the one-sided door takes. -/
def goldenReg (s : ℂ) : ℂ := zetaReg s * DirichletCharacter.LFunction chi5 s

/-- `goldenReg` is entire. Proof path: the first hypothesis of the one-sided door for the golden field. -/
theorem differentiable_goldenReg : Differentiable ℂ goldenReg :=
  differentiable_zetaReg.mul (DirichletCharacter.differentiable_LFunction chi5_ne_one)

/-- `2 log φ / √5 > 0`. Proof path: the golden function does not vanish at `1`. -/
theorem residue_pos : 0 < 2 * Real.log Real.goldenRatio / Real.sqrt 5 := by
  have hl : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  positivity

/-- `goldenReg 1 = 2 log φ / √5`, the residue of the Dedekind zeta function of `ℚ(√5)`.
Proof path: the value at the one point where `GoldenRH`'s product is not the Dedekind zeta function's continuation. -/
theorem goldenReg_one : goldenReg 1 = ((2 * Real.log Real.goldenRatio / Real.sqrt 5 : ℝ) : ℂ) := by
  rw [goldenReg, zetaReg_one, one_mul, LFunction_chi5_one]

/-- `goldenReg 1 ≠ 0`. Proof path: the point `1` in the equivalence of `GoldenRH` with zero-freeness of `goldenReg`. -/
theorem goldenReg_one_ne_zero : goldenReg 1 ≠ 0 := by
  rw [goldenReg_one]
  exact_mod_cast residue_pos.ne'

/-- Away from `1`, `goldenReg s = (s − 1) · (ζ(s) L(s, χ₅))`. Proof path: `GoldenRH`'s product inside `goldenReg`. -/
theorem goldenReg_of_ne {s : ℂ} (hs : s ≠ 1) :
    goldenReg s = (s - 1) * (riemannZeta s * DirichletCharacter.LFunction chi5 s) := by
  rw [goldenReg, zetaReg_of_ne hs, mul_assoc]

/-- For `Re s > 1`, `goldenReg s = (s − 1) · ζ_K(s)` with `ζ_K` Mathlib's Dedekind zeta function of `K = ℚ(√5)`.
Proof path: `goldenReg` continues the number field's own zeta function, so the golden route is about `ℚ(√5)`. -/
theorem goldenReg_eq_dedekind {s : ℂ} (hs : 1 < s.re) : goldenReg s = (s - 1) * dedekindZeta K s := by
  have hne : s ≠ 1 := by
    rintro rfl
    simp at hs
  rw [goldenReg_of_ne hne, dedekindZeta_eq s hs]

/-- A function holomorphic on `Re s > ½` that equals `(s − 1) ζ_K(s)` on `Re s > 1` equals `goldenReg` on `Re s > ½`.
Proof path: the continuation is unique, so zero-freeness of any continuation is `GoldenRH`. -/
theorem goldenReg_unique {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re})
    (hGK : ∀ s : ℂ, 1 < s.re → G s = (s - 1) * dedekindZeta K s) :
    EqOn G goldenReg {s : ℂ | 1 / 2 < s.re} := by
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {s : ℂ | 1 / 2 < s.re} := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hGa : AnalyticOnNhd ℂ G {s : ℂ | 1 / 2 < s.re} := hG.analyticOnNhd hU
  have hRa : AnalyticOnNhd ℂ goldenReg {s : ℂ | 1 / 2 < s.re} :=
    differentiable_goldenReg.differentiableOn.analyticOnNhd hU
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
    simp only [Set.mem_ofPred_eq, Complex.re_ofNat]
    norm_num
  refine hGa.eqOn_of_preconnected_of_eventuallyEq hRa hpre h2 ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2' : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    simp only [Set.mem_ofPred_eq, Complex.re_ofNat]
    norm_num
  filter_upwards [hopen.mem_nhds h2'] with s hs
  rw [hGK s hs, goldenReg_eq_dedekind hs]

/-! ### `GoldenRH` in terms of the field -/

/-- `GoldenRH` holds iff `goldenReg` has no zero with real part `> ½`.
Proof path: the sealed golden door's hypothesis in the entire form; at `s = 1` the value is `2 log φ / √5 ≠ 0`. -/
theorem goldenRH_iff_goldenReg : GoldenRH ↔ ∀ s : ℂ, 1 / 2 < s.re → goldenReg s ≠ 0 := by
  constructor
  · intro h s hs
    by_cases h1 : s = 1
    · rw [h1]
      exact goldenReg_one_ne_zero
    · rw [goldenReg_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (h s hs)
  · intro h
    unfold GoldenRH
    intro s hs
    by_cases h1 : s = 1
    · rw [h1]
      exact golden_ne_zero_of_one_le_re 1 (by simp)
    · have h2 := h s hs
      rw [goldenReg_of_ne h1] at h2
      exact right_ne_zero_of_mul h2

/-- `GoldenRH` holds iff some function holomorphic on `Re s > ½` that equals `(s − 1) ζ_K(s)` on `Re s > 1`
(`ζ_K` Mathlib's Dedekind zeta function of `K = ℚ(√5)`) has no zero with real part `> ½`.
Proof path: the golden route's open input stated for the number field's zeta function. -/
theorem goldenRH_iff_dedekind :
    GoldenRH ↔ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = (s - 1) * dedekindZeta K s) ∧ ∀ s : ℂ, 1 / 2 < s.re → G s ≠ 0 := by
  rw [goldenRH_iff_goldenReg]
  constructor
  · intro h
    exact ⟨goldenReg, differentiable_goldenReg.differentiableOn, fun s hs => goldenReg_eq_dedekind hs, h⟩
  · rintro ⟨G, hG, hGK, hne⟩ s hs
    rw [← goldenReg_unique hG hGK hs]
    exact hne s hs

/-- If a holomorphic continuation of `(s − 1) ζ_K(s)` to `Re s > ½`, `K = ℚ(√5)`, has no zero there, the Riemann
hypothesis holds. Proof path: the golden route's door, through the sealed `zeta_ne_zero_of_goldenRH`. -/
theorem riemannHypothesis_of_dedekindGolden
    (h : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = (s - 1) * dedekindZeta K s) ∧ ∀ s : ℂ, 1 / 2 < s.re → G s ≠ 0) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (zeta_ne_zero_of_goldenRH (goldenRH_iff_dedekind.mpr h))

/-! ### The one-sided door for the golden field -/

/-- If `L(t, χ₅) ≠ 0` for real `½ < t < 1`, then `goldenReg` does not vanish at real points right of `½`.
Proof path: the real-axis hypothesis of the one-sided door; right of `1` and at `1` it is proved, between `½` and `1`
the factor `zetaReg` is nonzero and the factor `L(·, χ₅)` is the hypothesis. -/
theorem goldenReg_ne_zero_of_real
    (hL : ∀ t : ℝ, 1 / 2 < t → t < 1 → DirichletCharacter.LFunction chi5 (t : ℂ) ≠ 0)
    {t : ℝ} (ht : 1 / 2 < t) : goldenReg (t : ℂ) ≠ 0 := by
  unfold goldenReg
  refine mul_ne_zero (RH.OneSided.zetaReg_ne_zero_of_real ht) ?_
  rcases lt_or_ge t 1 with h1 | h1
  · exact hL t ht h1
  · exact right_ne_zero_of_mul (golden_ne_zero_of_one_le_re (t : ℂ) (by simpa using h1))

/-- Let a reader `r` satisfy `D · goldenReg · ∫₁^∞ x^(−s−½) r(x) dx = −N · goldenReg′ + E · goldenReg` on a right
half-plane, with `D`, `N`, `E` entire and `D` nonzero at real points right of `½`. If `σ · r(x) ≤ C · x^ε` for one sign
and all `x > 1`, and `L(t, χ₅) ≠ 0` for real `½ < t < 1`, then `goldenReg s₀ ≠ 0` wherever `Re s₀ > ½ + ε` and
`N s₀ ≠ 0`. Proof path: the general one-sided door applied to the golden function. -/
theorem goldenReg_ne_zero_of_oneSided
    (hL : ∀ t : ℝ, 1 / 2 < t → t < 1 → DirichletCharacter.LFunction chi5 (t : ℂ) ≠ 0)
    (r : ℝ → ℝ) (D N E : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hN : Differentiable ℂ N) (hE : Differentiable ℂ E)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re →
      D s * goldenReg s * tailMellin r s = -(N s * deriv goldenReg s) + E s * goldenReg s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) (hN₀ : N s₀ ≠ 0) : goldenReg s₀ ≠ 0 :=
  RH.OneSided.ne_zero_of_oneSided_general_Z goldenReg differentiable_goldenReg
    (fun _ ht => goldenReg_ne_zero_of_real hL ht) r D N E hD hN hE hDreal hloc r1 hinit hrel σ hσ ε C hε hone
    s₀ hs₀ hN₀

/-- If `L(t, χ₅) ≠ 0` for real `½ < t < 1` and, for every `ε > 0`, some reader of the golden function (a relation
`D · goldenReg · ∫₁^∞ x^(−s−½) r(x) dx = −N · goldenReg′ + E · goldenReg` with `N` nonzero on `Re s > ½ + ε`) is bounded
on one side by `C · x^ε`, the Riemann hypothesis holds.
Proof path: a one-sided bound in the field `ℚ(√5)` as the golden route's open input, in place of zero-freeness. -/
theorem riemannHypothesis_of_oneSided_golden
    (hL : ∀ t : ℝ, 1 / 2 < t → t < 1 → DirichletCharacter.LFunction chi5 (t : ℂ) ≠ 0)
    (H : ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ → ℝ) (D N E : ℂ → ℂ) (r1 σ C : ℝ),
      Differentiable ℂ D ∧ Differentiable ℂ N ∧ Differentiable ℂ E ∧
      (∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0) ∧
      LocallyIntegrableOn r (Ioi 1) ∧ IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1) ∧
      (∀ s : ℂ, r1 < s.re →
        D s * goldenReg s * tailMellin r s = -(N s * deriv goldenReg s) + E s * goldenReg s) ∧
      (σ = 1 ∨ σ = -1) ∧ (∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε) ∧
      ∀ s : ℂ, 1 / 2 + ε < s.re → N s ≠ 0) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero (zeta_ne_zero_of_goldenRH (goldenRH_iff_goldenReg.mpr ?_))
  intro s hs
  obtain ⟨r, D, N, E, r1, σ, C, hD, hN, hE, hDreal, hloc, hinit, hrel, hσ, hone, hNne⟩ :=
    H ((s.re - 1 / 2) / 2) (by linarith)
  have hs₀ : 1 / 2 + (s.re - 1 / 2) / 2 < s.re := by linarith
  exact goldenReg_ne_zero_of_oneSided hL r D N E hD hN hE hDreal hloc r1 hinit hrel σ hσ _ C (by linarith) hone
    s hs₀ (hNne s hs₀)

end RH.GoldenResidue

#print axioms RH.GoldenResidue.goldenReg_one
#print axioms RH.GoldenResidue.goldenReg_unique
#print axioms RH.GoldenResidue.goldenRH_iff_goldenReg
#print axioms RH.GoldenResidue.goldenRH_iff_dedekind
#print axioms RH.GoldenResidue.riemannHypothesis_of_dedekindGolden
#print axioms RH.GoldenResidue.goldenReg_ne_zero_of_oneSided
#print axioms RH.GoldenResidue.riemannHypothesis_of_oneSided_golden
