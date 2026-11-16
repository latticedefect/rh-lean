/-
`RH.Bootstrap` — hexagon:2611.00174v1, "The spinless modular bootstrap at large central charge", read against the
level-certificate route (the sealed `RH.Hammer.WeilCohnElkies`).  Intake, not built.  Notes: `NOTES.md` beside this file;
the paper written out: `paper/`.

The paper's own statements are in `Paper.lean` (Mathlib only).  Here, on sealed statements:
Part 1: the paper's class of functionals (its Definition 2.5: defined by what a functional does, not by how it is built)
for the level kernel: a far completion, its door, the certificates it contains, its half-mass condition and its
complementary slackness.
Part 2: pointwise budget bounds for a photon certificate.
-/
import Mathlib
import Theorems.Thm_RH_Hammer_WeilCohnElkies_Ex_zero
import Theorems.Thm_RH_Hammer_WeilCohnElkies_abs_photonK_le
import Theorems.Thm_RH_Hammer_WeilCohnElkies_poisson_denom_pos
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integral_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_Kx
import Theorems.Thm_RH_ArchEnclosure_continuous_archKernel
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four

namespace RH.Bootstrap

open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies

/-! ## Part 1 — the class: far completions of the level kernel -/

/-- **A far completion at level `x`** (the counterpart of the paper's class, Definition 2.5): a function `F` of the
frequency that every level-`x` window of zero pole moment integrates to zero against its spectral measure `ĝ² dτ` (the
sum rule), and that lifts the Euler-completed kernel to a nonnegative function.  Nothing is asked about how `F` is built. -/
structure FarCompletion (x : ℝ) where
  F : ℝ → ℝ
  int : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * F τ) (Set.Ioi 0)
  sumRule : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * F τ = 0
  lift : ∀ τ, 0 < τ → 0 ≤ Ex x τ + F τ

/-- On a window of zero pole moment the Weil form is `1/π` times the integral of `ĝ²` against the lifted kernel. -/
theorem weilForm_eq_lift {x : ℝ} (hx : 1 < x) (C : FarCompletion x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + C.F τ) := by
  have hE : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ) (Set.Ioi 0) := integrableOn_sq_Ex hg
  have hF := C.int g hg hM
  have hfun : (fun τ => cosTransform g τ ^ 2 * (Ex x τ + C.F τ))
      = fun τ => cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * C.F τ := by
    funext τ
    ring
  rw [weilForm_eq_Kx hg hM, ← integral_sq_Ex hx hg, hfun, integral_add hE hF, C.sumRule g hg hM, add_zero]

/-- **Certification for the whole class (the paper's Theorem 2 for the level kernel).** A far completion at level `x`
gives photon-free positivity at level `x`. -/
theorem pfLevel_of_far {x : ℝ} (hx : 1 < x) (C : FarCompletion x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  rw [weilForm_eq_lift hx C hg hM]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ))

/-- **The door of the class.** A far completion at every integer level `n ≥ 4` gives Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_far (H : ∀ n : ℕ, 4 ≤ n → Nonempty (FarCompletion (n : ℝ))) :
    _root_.RiemannHypothesis :=
  RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn =>
    pfLevel_of_far (by exact_mod_cast (by omega : 1 < n)) (H n hn).some

/-- The part of a photon certificate that a level-`x` window cannot see: the far cosines and the photon profile. -/
noncomputable def farPart {x : ℝ} (C : WeilMagicP x) (τ : ℝ) : ℝ :=
  ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * photonK (Real.log x) τ

theorem farPart_integrable {x : ℝ} (C : WeilMagicP x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * farPart C τ) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j)) (Set.Ioi 0) :=
    integrableOn_sq_cossum hg C.d C.s
  have h2 := (photon_reads_pole hg (le_refl (Real.log x))).1
  have h3 := Integrable.add h1 (Integrable.const_mul h2 C.c)
  refine h3.congr (ae_of_all _ fun τ => ?_)
  simp only [Pi.add_apply, farPart]
  ring

/-- **The sum rule of a photon certificate.** Against the spectral measure `ĝ² dτ` of a level-`x` window of zero pole
moment, the far part integrates to zero: the counterpart of `⟨𝔪, Ξ_β⟩ = 0` (paper, (8.1)). -/
theorem far_mean_zero {x : ℝ} (C : WeilMagicP x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * farPart C τ = 0 := by
  have h1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j)) (Set.Ioi 0) :=
    integrableOn_sq_cossum hg C.d C.s
  have e1 := spectral_cossum_far hg C.d C.s C.farS
  obtain ⟨h2, e2⟩ := photon_reads_pole hg (le_refl (Real.log x))
  have hfun : (fun τ => cosTransform g τ ^ 2 * farPart C τ)
      = fun τ => cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j)
          + C.c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ) := by
    funext τ
    simp only [farPart]
    ring
  rw [hfun, integral_add h1 (Integrable.const_mul h2 C.c), integral_const_mul, e1, e2, hM]
  ring

/-- **The class contains the photon certificates (the paper's Lemma 2.6).** -/
noncomputable def ofMagicP {x : ℝ} (C : WeilMagicP x) : FarCompletion x where
  F := farPart C
  int := fun _ hg _ => farPart_integrable C hg
  sumRule := fun _ hg hM => far_mean_zero C hg hM
  lift := fun τ hτ => by
    have := C.lift τ hτ
    unfold farPart
    linarith

/-- **The half-mass condition of the class (the paper's (2.16) for the level kernel).** For every far completion and every
level-`x` window of zero pole moment, the negative part of the Euler-completed kernel, weighted by `ĝ²`, is at most half
the weighted mass of the completion: the completion is half negative against every window, and its positive half has to
cover the kernel's negative part. -/
theorem far_half_mass {x : ℝ} (C : FarCompletion x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * max (-Ex x τ) 0
      ≤ (1 / 2) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * |C.F τ| := by
  have hF : IntegrableOn (fun τ => cosTransform g τ ^ 2 * C.F τ) (Set.Ioi 0) := C.int g hg hM
  have h0 := C.sumRule g hg hM
  have hE : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ) (Set.Ioi 0) := integrableOn_sq_Ex hg
  have habs : (fun τ => cosTransform g τ ^ 2 * |C.F τ|)
      = fun τ => |cosTransform g τ ^ 2 * C.F τ| := by
    funext τ
    rw [abs_mul, abs_of_nonneg (sq_nonneg (cosTransform g τ))]
  have hpos : (fun τ => max (cosTransform g τ ^ 2 * C.F τ) 0)
      = fun τ => (1 / 2) * |cosTransform g τ ^ 2 * C.F τ|
          + (1 / 2) * (cosTransform g τ ^ 2 * C.F τ) := by
    funext τ
    rcases le_total 0 (cosTransform g τ ^ 2 * C.F τ) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  have hRHS : (1 / 2) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * |C.F τ|
      = ∫ τ in Set.Ioi (0:ℝ), max (cosTransform g τ ^ 2 * C.F τ) 0 := by
    rw [hpos, integral_add (Integrable.const_mul (Integrable.abs hF) _) (Integrable.const_mul hF _),
      integral_const_mul, integral_const_mul, h0, habs]
    ring
  rw [hRHS]
  have hL : IntegrableOn (fun τ => cosTransform g τ ^ 2 * max (-Ex x τ) 0) (Set.Ioi 0) := by
    have h1 := (Integrable.neg hE).pos_part
    refine h1.congr (ae_of_all _ fun τ => ?_)
    show max (-(cosTransform g τ ^ 2 * Ex x τ)) 0 = cosTransform g τ ^ 2 * max (-Ex x τ) 0
    rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero, mul_neg]
  refine setIntegral_mono_on hL (Integrable.pos_part hF) measurableSet_Ioi (fun τ hτ => ?_)
  have hl : -Ex x τ ≤ C.F τ := by
    have := C.lift τ hτ
    linarith
  rw [mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  exact max_le_max (mul_le_mul_of_nonneg_left hl (sq_nonneg _)) le_rfl

/-- The half-mass condition of a photon certificate. -/
theorem cert_half_mass {x : ℝ} (C : WeilMagicP x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * max (-Ex x τ) 0
      ≤ (1 / 2) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * |farPart C τ| :=
  far_half_mass (ofMagicP C) hg hM

/-- **Complementary slackness (paper, section 2.2: a degeneracy is positive only where the functional vanishes).** If a
level-`x` window of zero pole moment has Weil form zero and a far completion exists at level `x`, then `ĝ²` times the
lifted kernel vanishes at almost every frequency: the window's transform vanishes wherever the lift is positive. -/
theorem slack {x : ℝ} (hx : 1 < x) (C : FarCompletion x) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) (h0 : weilForm x g = 0) :
    (fun τ => cosTransform g τ ^ 2 * (Ex x τ + C.F τ)) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
  have hE : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ) (Set.Ioi 0) := integrableOn_sq_Ex hg
  have hF := C.int g hg hM
  have hint : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Ex x τ + C.F τ)) (Set.Ioi 0) := by
    refine (Integrable.add hE hF).congr (ae_of_all _ fun τ => ?_)
    simp only [Pi.add_apply]
    ring
  have hI : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + C.F τ) = 0 := by
    have h := weilForm_eq_lift hx C hg hM
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] fun τ => cosTransform g τ ^ 2 * (Ex x τ + C.F τ) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ))
  exact (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).mp hI

/-! ## Part 2 — pointwise budget bounds for a photon certificate -/

/-- **The far cosines pay for the negative part, pointwise.** At every frequency the absolute sum of the far
coefficients is at least what the kernel and the photon profile leave negative. -/
theorem far_budget_ge {x : ℝ} (C : WeilMagicP x) {τ : ℝ} (hτ : 0 < τ) :
    -(Ex x τ + C.c * photonK (Real.log x) τ) ≤ ∑ j, |C.d j| := by
  have h1 : ∑ j, C.d j * Real.cos (τ * C.s j) ≤ ∑ j, |C.d j| := by
    apply Finset.sum_le_sum
    intro j _
    calc C.d j * Real.cos (τ * C.s j) ≤ |C.d j * Real.cos (τ * C.s j)| := le_abs_self _
      _ = |C.d j| * |Real.cos (τ * C.s j)| := abs_mul _ _
      _ ≤ |C.d j| * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ = |C.d j| := mul_one _
  have := C.lift τ hτ
  linarith

/-- The Euler-completed kernel is continuous in the frequency. -/
theorem continuous_Ex (x : ℝ) : Continuous (Ex x) := by
  show Continuous (fun τ => archKernel τ + ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p)))
  refine RH.ArchEnclosure.continuous_archKernel.add (continuous_finsetSum _ fun p hp => ?_)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  have hs : (1:ℝ) < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h0 : (0:ℝ) ≤ 1 / Real.sqrt p := by positivity
  have h1 : 1 / Real.sqrt p < 1 := by
    rw [div_lt_one (by linarith)]
    exact hs
  refine continuous_const.mul (continuous_const.sub ?_)
  show Continuous (fun τ => (1 - (1 / Real.sqrt p) ^ 2)
    / (1 - 2 * (1 / Real.sqrt p) * Real.cos (τ * Real.log p) + (1 / Real.sqrt p) ^ 2))
  exact continuous_const.div (by fun_prop) (fun τ => (poisson_denom_pos h0 h1 _).ne')

/-- The budget bound at frequency zero. -/
theorem neg_Ex_zero_le {x : ℝ} (hx : 1 ≤ x) (C : WeilMagicP x) :
    -Ex x 0 ≤ ∑ j, |C.d j| + |C.c| * (4 * Real.sinh (Real.log x / 2)) := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hc : Continuous (fun τ => -Ex x τ) := (continuous_Ex x).neg
  have ht : Filter.Tendsto (fun τ => -Ex x τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-Ex x 0)) :=
    hc.continuousWithinAt.tendsto
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have h1 := far_budget_ge C hτ
  have h2 : C.c * photonK (Real.log x) τ ≤ |C.c| * (4 * Real.sinh (Real.log x / 2)) := by
    calc C.c * photonK (Real.log x) τ ≤ |C.c * photonK (Real.log x) τ| := le_abs_self _
      _ = |C.c| * |photonK (Real.log x) τ| := abs_mul _ _
      _ ≤ |C.c| * (4 * Real.sinh (Real.log x / 2)) := by gcongr; exact abs_photonK_le hL τ
  linarith

/-- **The far cosines pay the Chebyshev remainder.** Whatever of the primes' coherent sum `Σ_{p ≤ x} 2 log p/(√p − 1)`
the archimedean value `k(0)` and the photon profile (at most `4|c| sinh(log x / 2)`) do not cover is a lower bound for
the absolute sum of the far coefficients of every photon certificate at level `x`. -/
theorem far_budget_chebyshev {x : ℝ} (hx : 1 ≤ x) (C : WeilMagicP x) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, 2 * Real.log p / (Real.sqrt p - 1))
        - archKernel 0 - |C.c| * (4 * Real.sinh (Real.log x / 2))
      ≤ ∑ j, |C.d j| := by
  have h := neg_Ex_zero_le hx C
  rw [Ex_zero] at h
  linarith

end RH.Bootstrap

#print axioms RH.Bootstrap.weilForm_eq_lift
#print axioms RH.Bootstrap.pfLevel_of_far
#print axioms RH.Bootstrap.riemannHypothesis_of_far
#print axioms RH.Bootstrap.farPart_integrable
#print axioms RH.Bootstrap.far_mean_zero
#print axioms RH.Bootstrap.far_half_mass
#print axioms RH.Bootstrap.cert_half_mass
#print axioms RH.Bootstrap.slack
#print axioms RH.Bootstrap.far_budget_ge
#print axioms RH.Bootstrap.continuous_Ex
#print axioms RH.Bootstrap.neg_Ex_zero_le
#print axioms RH.Bootstrap.far_budget_chebyshev
