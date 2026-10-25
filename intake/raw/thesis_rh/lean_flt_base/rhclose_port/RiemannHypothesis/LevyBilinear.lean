/-
# LevyBilinear — polarizing the Lévy-energy and ground-state identities

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "levyTermBilinear\|levyEnergyBilinear\|
crossCorr_eq\|arch_bilinear\|weilFormBilinear_eq\|integral_mul_eq_polar\|summable_levyTerm\|
levyTerm_polar" RiemannHypothesis ClassicalRH PrimeNumberTheoremAnd` — no matches anywhere;
none of these names or shapes exist yet, confirmed absence.

This file stands on `RiemannHypothesis/LevyEnergy.lean` (whole, read) for `levyTerm`,
`levyEnergy`, `combEnergy`, `combMass`, `termK`, `archKernel_series`, `termK_nonneg`,
`termK_continuous`, `summable_termK`, `pairing_term`, `arch_eq_levy`,
`weilForm_eq_ground_state`; on `RiemannHypothesis/PairGramExpansion.lean` (whole, read) for
`isWindow_hasCompactSupport`, `isWindow_integrable_mul`, `isWindow_pencil`, `crossCorr`,
`autocorr_pencil`, `poleMoment_pencil`, `archLeg_pencil`, `primeComb_pencil`; on
`RiemannHypothesis/PairGram.lean` lines 1-70 for `PairGram.weilFormBilinear`; on
`RiemannHypothesis/FlankStep.lean` (whole, read) — imported per the mandate, not directly
used (its content is the Asano/flank step, orthogonal to polarization); on
`RiemannHypothesis/WeilForm.lean` lines 55-200 for `IsWindow`, `poleMoment`, `cosTransform`,
`autocorr`, `archKernel`, `primeComb`, `weilForm`, `autocorr_eq_zero_of_window`; on
`RiemannHypothesis/Assembly.lean:116 autocorr_isWindow` (`autocorr g` is itself a window at
level `x²` — smooth, compactly supported) for the integrability of the Lévy `u`-integrand,
which `LevyEnergy.lean`'s `pairing_term`/`arch_eq_levy` never isolates as a standalone
`IntegrableOn` fact on the `u`-side (only the *joint* `τ,u` integrability `hFint` and the
*value* of the τ-slice `hinner`, via Fubini) — so `integrableOn_levyIntegrand` below is a new
small lemma, proved directly from `autocorr_isWindow` + `autocorr_eq_zero_of_window` +
`integrableOn_exp_mul_Ioi`, rather than reusing an unnamed `have`.

## What is proved

Polarizing the four proved quadratic identities of `LevyEnergy.lean` /
`PairGramExpansion.lean` along the pencil `g₁ + g₂` (no new Fubini/Wiener–Khinchin — every
new identity here is algebra on the already-proved squares):

* `integral_mul_eq_polar`, `crossCorr_eq_polar` — the two elementary polarizations.
* `levyTermBilinear`, `levyEnergyBilinear`, `levyTerm_polar`, `summable_levyTermBilinear`,
  `levyEnergy_polar` — the bilinear Lévy energy.
* `arch_bilinear_eq_levy` — the bilinear archimedean identity, polarizing `arch_eq_levy`.
* `combEnergyBilinear`, `weilFormBilinear_eq_ground_state` — the polarized ground-state form
  of `PairGram.weilFormBilinear`.
* `weilFormBilinear_of_disjoint` — the cross term in elementary coordinates when the two
  windows have disjoint L² overlap.
-/
import RiemannHypothesis.LevyEnergy
import RiemannHypothesis.PairGramExpansion
import RiemannHypothesis.FlankStep

namespace RiemannHypothesis

open MeasureTheory
open scoped ArithmeticFunction
open RiemannHypothesis.LevyEnergy
open RiemannHypothesis.PairGramExpansion

/-! ## Part 0 — integrability of the Lévy `u`-integrand -/

/-- The `u`-integrand `2e^{-bu}(C - A_g(u))` of a Lévy term is integrable on `Ioi 0`, for any
real constant `C`: `autocorr g` is itself a window at level `x²` (`Assembly.autocorr_isWindow`),
hence continuous, and vanishes beyond `log x` (`autocorr_eq_zero_of_window`), so the integrand
is continuous everywhere and reduces to `2Ce^{-bu}` (integrable by exponential decay) past
`log x`. -/
theorem integrableOn_levyIntegrand {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {b : ℝ} (hb : 0 < b) (C : ℝ) :
    IntegrableOn (fun u : ℝ => 2 * Real.exp (-b * u) * (C - autocorr g u)) (Set.Ioi (0 : ℝ)) := by
  have hAcont : Continuous (autocorr g) := (Assembly.autocorr_isWindow x hx g hg).smooth.continuous
  have hcont : Continuous (fun u : ℝ => 2 * Real.exp (-b * u) * (C - autocorr g u)) := by fun_prop
  have hL : (0 : ℝ) < Real.log x := Real.log_pos hx
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (Real.log x) ∪ Set.Ioi (Real.log x) :=
    (Set.Ioc_union_Ioi_eq_Ioi hL.le).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · have hzero : Set.EqOn (fun u : ℝ => 2 * Real.exp (-b * u) * (C - autocorr g u))
        (fun u : ℝ => (2 * C) * Real.exp (-b * u)) (Set.Ioi (Real.log x)) := by
      intro u hu
      have hu0 : Real.log x < u := hu
      have hu' : Real.log x < |u| := by
        rw [abs_of_pos (by linarith : (0 : ℝ) < u)]; exact hu0
      simp only [autocorr_eq_zero_of_window x hx g hg u hu']
      ring
    have hexpTail : IntegrableOn (fun u : ℝ => (2 * C) * Real.exp (-b * u))
        (Set.Ioi (Real.log x)) :=
      (integrableOn_exp_mul_Ioi (a := -b) (by linarith) (Real.log x)).const_mul (2 * C)
    exact hexpTail.congr_fun hzero.symm measurableSet_Ioi

/-! ## Part I — the two elementary polarizations -/

/-- **L² pairing of two windows, polarized from the squares.** -/
theorem integral_mul_eq_polar {x : ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂) :
    ∫ w, g₁ w * g₂ w = ((∫ w, (g₁ w + g₂ w) ^ 2) - (∫ w, g₁ w ^ 2) - (∫ w, g₂ w ^ 2)) / 2 := by
  have hsq1 : HasCompactSupport (fun w => g₁ w ^ 2) :=
    (isWindow_hasCompactSupport h₁).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hsq2 : HasCompactSupport (fun w => g₂ w ^ 2) :=
    (isWindow_hasCompactSupport h₂).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have i11 : Integrable (fun w => g₁ w ^ 2) :=
    (h₁.smooth.continuous.pow 2).integrable_of_hasCompactSupport hsq1
  have i22 : Integrable (fun w => g₂ w ^ 2) :=
    (h₂.smooth.continuous.pow 2).integrable_of_hasCompactSupport hsq2
  have i12 : Integrable (fun w => g₁ w * g₂ w) := isWindow_integrable_mul h₁ g₂ h₂.smooth.continuous
  have i12' : Integrable (fun w => 2 * (g₁ w * g₂ w)) := i12.const_mul 2
  have iAB : Integrable (fun w => g₁ w ^ 2 + 2 * (g₁ w * g₂ w)) := i11.add i12'
  have hexp : (fun w => (g₁ w + g₂ w) ^ 2) = fun w => g₁ w ^ 2 + 2 * (g₁ w * g₂ w) + g₂ w ^ 2 := by
    funext w; ring
  rw [hexp, integral_add iAB i22, integral_add i11 i12', integral_const_mul]
  ring

/-- **Cross-correlation polarized from autocorrelations** (`autocorr_pencil` at `t = 1`). -/
theorem crossCorr_eq_polar {x : ℝ} {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁) (h₂ : IsWindow x g₂)
    (u : ℝ) :
    crossCorr g₁ g₂ u = (autocorr (fun w => g₁ w + g₂ w) u - autocorr g₁ u - autocorr g₂ u) / 2 := by
  have h := autocorr_pencil h₁ h₂ 1 u
  simp only [one_mul, one_pow] at h
  linarith

/-! ## Part II — the bilinear Lévy term -/

/-- The bilinear Lévy term. -/
noncomputable def levyTermBilinear (g₁ g₂ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u)

/-- The bilinear Lévy energy. -/
noncomputable def levyEnergyBilinear (g₁ g₂ : ℝ → ℝ) : ℝ := ∑' n : ℕ, levyTermBilinear g₁ g₂ n

/-- **Polarization of `levyTerm`.** -/
theorem levyTerm_polar {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) (n : ℕ) :
    levyTerm (fun w => g₁ w + g₂ w) n = levyTerm g₁ n + 2 * levyTermBilinear g₁ g₂ n + levyTerm g₂ n := by
  unfold levyTerm levyTermBilinear
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hgsum : IsWindow x (fun w => g₁ w + g₂ w) := by
    have h := isWindow_pencil h₁ h₂ 1; simpa using h
  have hCsum := integrableOn_levyIntegrand hx hgsum hb (∫ w, (g₁ w + g₂ w) ^ 2)
  have hC1 := integrableOn_levyIntegrand hx h₁ hb (∫ w, g₁ w ^ 2)
  have hC2 := integrableOn_levyIntegrand hx h₂ hb (∫ w, g₂ w ^ 2)
  have hidentity : (fun u : ℝ => 2 * Real.exp (-b * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u))
      = fun u : ℝ => (1 / 2) *
        (2 * Real.exp (-b * u) * ((∫ w, (g₁ w + g₂ w) ^ 2) - autocorr (fun w => g₁ w + g₂ w) u)
          - 2 * Real.exp (-b * u) * ((∫ w, g₁ w ^ 2) - autocorr g₁ u)
          - 2 * Real.exp (-b * u) * ((∫ w, g₂ w ^ 2) - autocorr g₂ u)) := by
    funext u
    rw [crossCorr_eq_polar h₁ h₂ u, integral_mul_eq_polar h₁ h₂]
    ring
  have hCB : IntegrableOn
      (fun u : ℝ => 2 * Real.exp (-b * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u))
      (Set.Ioi (0 : ℝ)) := by
    rw [hidentity]; exact ((hCsum.sub hC1).sub hC2).const_mul (1 / 2)
  have hmain : (fun u : ℝ =>
      2 * Real.exp (-b * u) * ((∫ w, (g₁ w + g₂ w) ^ 2) - autocorr (fun w => g₁ w + g₂ w) u))
      = fun u : ℝ =>
        2 * Real.exp (-b * u) * ((∫ w, g₁ w ^ 2) - autocorr g₁ u)
          + 2 * (2 * Real.exp (-b * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u))
          + 2 * Real.exp (-b * u) * ((∫ w, g₂ w ^ 2) - autocorr g₂ u) := by
    funext u
    rw [crossCorr_eq_polar h₁ h₂ u, integral_mul_eq_polar h₁ h₂]
    ring
  have hCB2 : IntegrableOn
      (fun u : ℝ => 2 * (2 * Real.exp (-b * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u)))
      (Set.Ioi (0 : ℝ)) := hCB.const_mul 2
  have hC1B : IntegrableOn (fun u : ℝ =>
      2 * Real.exp (-b * u) * ((∫ w, g₁ w ^ 2) - autocorr g₁ u)
        + 2 * (2 * Real.exp (-b * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u)))
      (Set.Ioi (0 : ℝ)) := hC1.add hCB2
  rw [hmain, integral_add hC1B hC2, integral_add hC1 hCB2, integral_const_mul]

/-- **Summability of `levyTerm`** (restated standalone from `arch_eq_levy`'s internal
partial-sum bound, since `LevyEnergy.lean` only proves it as a `have` on the τ-side value). -/
theorem summable_levyTerm {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    Summable (fun n => levyTerm g n) := by
  have hg2 := TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hk := TheProof.arch_integrable x hx g hg
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      (Set.Ioi 0) := by
    refine (hk.sub (hg2.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2
        (termK_continuous n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← MeasureTheory.integral_finset_sum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finset_sum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [archKernel_series τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (summable_termK τ).sum_le_tsum (Finset.range N) (fun n _ => termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ =>
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (termK_nonneg n τ)) hpartial
  have heq : ∀ n : ℕ,
      (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) = levyTerm g n := by
    intro n; unfold levyTerm; exact pairing_term x hx g hg n
  exact (hsumInt.mul_left _).congr heq

/-- **Summability of the bilinear Lévy term.** -/
theorem summable_levyTermBilinear {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) : Summable (fun n => levyTermBilinear g₁ g₂ n) := by
  have hgsum : IsWindow x (fun w => g₁ w + g₂ w) := by
    have h := isWindow_pencil h₁ h₂ 1; simpa using h
  have hS1 := summable_levyTerm hx h₁
  have hS2 := summable_levyTerm hx h₂
  have hSsum := summable_levyTerm hx hgsum
  have heq : (fun n => levyTermBilinear g₁ g₂ n)
      = fun n => (levyTerm (fun w => g₁ w + g₂ w) n - levyTerm g₁ n - levyTerm g₂ n) / 2 := by
    funext n
    have h := levyTerm_polar hx h₁ h₂ n
    linarith
  rw [heq]
  exact ((hSsum.sub hS1).sub hS2).div_const 2

/-- **Polarization of `levyEnergy`.** -/
theorem levyEnergy_polar {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) :
    levyEnergy (fun w => g₁ w + g₂ w) = levyEnergy g₁ + 2 * levyEnergyBilinear g₁ g₂ + levyEnergy g₂ := by
  have hS1 := summable_levyTerm hx h₁
  have hS2 := summable_levyTerm hx h₂
  have hSB' : Summable (fun n => 2 * levyTermBilinear g₁ g₂ n) := (summable_levyTermBilinear hx h₁ h₂).mul_left 2
  have hS12 : Summable (fun n => levyTerm g₁ n + 2 * levyTermBilinear g₁ g₂ n) := hS1.add hSB'
  unfold levyEnergy levyEnergyBilinear
  rw [tsum_congr (levyTerm_polar hx h₁ h₂), hS12.tsum_add hS2, hS1.tsum_add hSB', tsum_mul_left]

/-! ## Part III — the bilinear archimedean identity -/

/-- **The bilinear Lévy identity** — polarization of `arch_eq_levy`. -/
theorem arch_bilinear_eq_levy {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
      = archKernel 0 * (∫ w, g₁ w * g₂ w) + levyEnergyBilinear g₁ g₂ := by
  have hgsum : IsWindow x (fun w => g₁ w + g₂ w) := by
    have h := isWindow_pencil h₁ h₂ 1; simpa using h
  have hleg := archLeg_pencil x hx h₁ h₂ 1
  simp only [one_mul, one_pow] at hleg
  have hA1 := arch_eq_levy x hx g₁ h₁
  have hA2 := arch_eq_levy x hx g₂ h₂
  have hAsum := arch_eq_levy x hx (fun w => g₁ w + g₂ w) hgsum
  have hL := levyEnergy_polar hx h₁ h₂
  have hI := integral_mul_eq_polar h₁ h₂
  linear_combination (-1 / (2 * Real.pi)) * hleg + (1 / 2) * hAsum - (1 / 2) * hA1 -
    (1 / 2) * hA2 + (1 / 2) * hL - archKernel 0 * hI

/-! ## Part IV — the polarized ground-state form -/

/-- The bilinear prime jump energy. -/
noncomputable def combEnergyBilinear (x : ℝ) (g₁ g₂ : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    2 * (Λ n / Real.sqrt (n : ℝ)) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ (Real.log (n : ℝ)))

/-- The polarized Weil-form bilinear expanded through the pencil at `t = 1`, before the
archimedean and comb rewrites (restated from `weilForm_pencil`'s internal `hB`, which is not
exposed as its own theorem). -/
theorem weilFormBilinear_pencil_eq {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) :
    PairGram.weilFormBilinear x g₁ g₂
      = 2 * poleMoment g₁ * poleMoment g₂
        + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g₁ τ * cosTransform g₂ τ * archKernel τ)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * crossCorr g₁ g₂ (Real.log (n : ℝ)) := by
  have hpm := poleMoment_pencil h₁ h₂ 1
  have harc := archLeg_pencil x hx h₁ h₂ 1
  have hpc := primeComb_pencil (x' := x) h₁ h₂ 1
  simp only [one_mul, one_pow] at hpm harc hpc
  unfold PairGram.weilFormBilinear weilForm
  rw [hpm, harc, hpc]
  ring

/-- **The polarized ground-state form.** -/
theorem weilFormBilinear_eq_ground_state {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) :
    PairGram.weilFormBilinear x g₁ g₂
      = 2 * poleMoment g₁ * poleMoment g₂ + levyEnergyBilinear g₁ g₂ + combEnergyBilinear x g₁ g₂
        + (archKernel 0 - 2 * combMass x) * (∫ w, g₁ w * g₂ w) := by
  have hkey : combEnergyBilinear x g₁ g₂
      = 2 * combMass x * (∫ w, g₁ w * g₂ w)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * crossCorr g₁ g₂ (Real.log (n : ℝ)) := by
    unfold combEnergyBilinear combMass
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hpencil := weilFormBilinear_pencil_eq hx h₁ h₂
  have harch := arch_bilinear_eq_levy hx h₁ h₂
  linear_combination hpencil + harch - hkey

/-! ## Part V — the disjoint case -/

/-- **The flank cross term in elementary coordinates.** For interior/flank pairs the L² overlap
vanishes. -/
theorem weilFormBilinear_of_disjoint {x : ℝ} (hx : 1 < x) {g₁ g₂ : ℝ → ℝ} (h₁ : IsWindow x g₁)
    (h₂ : IsWindow x g₂) (hdisj : ∀ w, g₁ w * g₂ w = 0) :
    PairGram.weilFormBilinear x g₁ g₂
      = 2 * poleMoment g₁ * poleMoment g₂
        - (∑' n : ℕ, ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * crossCorr g₁ g₂ u)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n / Real.sqrt (n : ℝ)) * crossCorr g₁ g₂ (Real.log (n : ℝ)) := by
  have hzero : (∫ w, g₁ w * g₂ w) = 0 := by
    rw [show (fun w => g₁ w * g₂ w) = fun _ : ℝ => (0 : ℝ) from funext hdisj]
    simp
  have hLB : levyEnergyBilinear g₁ g₂
      = -(∑' n : ℕ, ∫ u in Set.Ioi (0 : ℝ),
          2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * crossCorr g₁ g₂ u) := by
    unfold levyEnergyBilinear levyTermBilinear
    have hstep : ∀ n : ℕ, (∫ u in Set.Ioi (0 : ℝ),
        2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g₁ w * g₂ w) - crossCorr g₁ g₂ u))
        = -(∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * crossCorr g₁ g₂ u) := by
      intro n
      rw [← MeasureTheory.integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [hzero]; ring
    rw [tsum_congr hstep]
    exact tsum_neg
  have hCB : combEnergyBilinear x g₁ g₂
      = -2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n / Real.sqrt (n : ℝ)) * crossCorr g₁ g₂ (Real.log (n : ℝ)) := by
    unfold combEnergyBilinear
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hzero]; ring
  have hground := weilFormBilinear_eq_ground_state hx h₁ h₂
  rw [hLB, hCB, hzero, mul_zero, add_zero] at hground
  linarith [hground]

end RiemannHypothesis
