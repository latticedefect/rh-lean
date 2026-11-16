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
import Vendor.Nov08.NullWindow
import Vendor.Whole.Nov10.WireConnes
import Vendor.Whole.Nov16.HawkingPage
import Definitions.Def_RH_PhotonRenorm_Ward
import Vendor.Whole.Nov10.WireKerr
import Theorems.Thm_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_critical_null_vector
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp
import Theorems.Thm_RH_Hammer_WeilCohnElkies_poissonK_le
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_LevelThree_Band_Wire_pfLevel_of_le_seven_halves
import Theorems.Thm_RH_Hammer_WeilCohnElkies_pfLevel_of_magicP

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

/-! ## Part 3 — the cosine transform of a function supported in a window is entire

The record already has the fact: the sealed `RH.ConnesVSQuad.Wire.differentiable_ftOn01` (the transform on `(0, 1]` of a
square-integrable function is differentiable on all of `ℂ`).  Here it is moved to a window `[−A, A]` by an affine change
of variable, and the identity theorem gives: a cosine transform that vanishes almost everywhere on a ray vanishes. -/

namespace RH.Bootstrap.NullWire

open MeasureTheory Set Filter Topology RH.Thesis RH.ConnesVS

/-- The pull-back of a function on `[−A, A]` to `(0, 1]`. -/
noncomputable def pull (A : ℝ) (gs : ℝ → ℝ) (t : ℝ) : ℂ := ((gs (2 * A * t + -A) : ℝ) : ℂ)

lemma memLp_pull {A : ℝ} (hA : 0 < A) {gs : ℝ → ℝ} (hgs : MemLp gs 2 volume) :
    MemLp (pull A gs) 2 (volume.restrict (Ioc 0 1)) := by
  have hc : (2 * A) ≠ 0 := by positivity
  have hq1 : Measure.QuasiMeasurePreserving (fun t : ℝ => 2 * A * t) volume volume :=
    ⟨measurable_const_mul _, by
      rw [Real.map_volume_mul_left hc]; exact Measure.smul_absolutelyContinuous⟩
  have hq2 : Measure.QuasiMeasurePreserving (fun t : ℝ => t + -A) volume volume :=
    (measurePreserving_add_right volume (-A)).quasiMeasurePreserving
  have hq : Measure.QuasiMeasurePreserving (fun t : ℝ => 2 * A * t + -A) volume volume := hq2.comp hq1
  have hm : AEStronglyMeasurable (fun t : ℝ => gs (2 * A * t + -A)) volume :=
    hgs.1.comp_quasiMeasurePreserving hq
  have hm' : AEStronglyMeasurable (pull A gs) (volume.restrict (Ioc 0 1)) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).restrict
  rw [memLp_two_iff_integrable_sq_norm hm']
  have hi : Integrable (fun w => gs w ^ 2) := hgs.integrable_sq
  have hi2 : Integrable (fun t : ℝ => gs (2 * A * t + -A) ^ 2) :=
    (hi.comp_add_right (-A)).comp_mul_left' hc
  refine hi2.integrableOn.congr (ae_of_all _ fun t => ?_)
  simp [pull, sq_abs]

/-- The exponential transform over `[−A, A]`, written through the sealed transform on `(0, 1]`. -/
noncomputable def expT (A : ℝ) (gs : ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 * A : ℂ) * (Complex.exp (Complex.I * z * A) * ftOn01 (pull A gs) (2 * A * z))

lemma differentiable_expT {A : ℝ} (hA : 0 < A) {gs : ℝ → ℝ} (hgs : MemLp gs 2 volume) :
    Differentiable ℂ (expT A gs) := by
  have h := RH.ConnesVSQuad.Wire.differentiable_ftOn01 (memLp_pull hA hgs)
  have h' : Differentiable ℂ (fun z : ℂ => ftOn01 (pull A gs) (2 * A * z)) :=
    h.comp (by fun_prop)
  have h2 : Differentiable ℂ (fun z : ℂ => Complex.exp (Complex.I * z * A)) := by fun_prop
  exact (differentiable_const _).mul (h2.mul h')

lemma expT_eq {A : ℝ} (hA : 0 < A) (gs : ℝ → ℝ) (z : ℂ) :
    expT A gs z = ∫ w in (-A)..A, ((gs w : ℝ) : ℂ) * Complex.exp (-(Complex.I * z * w)) := by
  have hc : (2 * A) ≠ 0 := by positivity
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have h := intervalIntegral.integral_comp_mul_add
    (fun w : ℝ => ((gs w : ℝ) : ℂ) * Complex.exp (-(Complex.I * z * w))) (a := 0) (b := 1) hc (-A)
  have e : ∀ t : ℝ, ((gs (2 * A * t + -A) : ℝ) : ℂ)
        * Complex.exp (-(Complex.I * z * ((2 * A * t + -A : ℝ) : ℂ)))
      = Complex.exp (Complex.I * z * A)
        * (pull A gs t * Complex.exp (-(Complex.I * (2 * A * z) * (t : ℂ)))) := by
    intro t
    have he : -(Complex.I * z * ((2 * A * t + -A : ℝ) : ℂ))
        = Complex.I * z * A + -(Complex.I * (2 * A * z) * (t : ℂ)) := by
      push_cast; ring
    rw [he, Complex.exp_add, pull]
    ring
  have h1 : ∫ t in (0:ℝ)..1, ((gs (2 * A * t + -A) : ℝ) : ℂ)
        * Complex.exp (-(Complex.I * z * ((2 * A * t + -A : ℝ) : ℂ)))
      = Complex.exp (Complex.I * z * A) * ftOn01 (pull A gs) (2 * A * z) := by
    unfold ftOn01
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => e t
  have hb1 : 2 * A * 0 + -A = -A := by ring
  have hb2 : 2 * A * 1 + -A = A := by ring
  rw [hb1, hb2] at h
  unfold expT
  rw [← h1, h, Complex.real_smul]
  push_cast
  field_simp

/-- The cosine transform of a square-integrable function supported in `[−A, A]` is the even part of the exponential
transform, on the real axis. -/
lemma cos_link {A : ℝ} (hA : 0 < A) {gs : ℝ → ℝ} (hgs : MemLp gs 2 volume)
    (hsupp : ∀ w, A < |w| → gs w = 0) (τ : ℝ) :
    (expT A gs τ + expT A gs (-τ)) / 2 = ((cosTransform gs τ : ℝ) : ℂ) := by
  rw [expT_eq hA, expT_eq hA]
  have hloc : IntervalIntegrable gs volume (-A) A :=
    (LocallyIntegrable.integrableOn_isCompact (hgs.locallyIntegrable one_le_two) isCompact_uIcc).intervalIntegrable
  have hlocC : IntervalIntegrable (fun w : ℝ => ((gs w : ℝ) : ℂ)) volume (-A) A :=
    ⟨hloc.1.ofReal, hloc.2.ofReal⟩
  have hint : ∀ z : ℂ, IntervalIntegrable
      (fun w : ℝ => ((gs w : ℝ) : ℂ) * Complex.exp (-(Complex.I * z * w))) volume (-A) A :=
    fun z => hlocC.mul_continuousOn (by fun_prop)
  rw [← intervalIntegral.integral_add (hint _) (hint _)]
  have hpt : ∀ w : ℝ, ((gs w : ℝ) : ℂ) * Complex.exp (-(Complex.I * (τ : ℂ) * w))
        + ((gs w : ℝ) : ℂ) * Complex.exp (-(Complex.I * (-(τ : ℂ)) * w))
      = ((2 * (gs w * Real.cos (τ * w)) : ℝ) : ℂ) := by
    intro w
    push_cast
    rw [Complex.cos]
    ring_nf
  rw [intervalIntegral.integral_congr (fun w _ => hpt w), intervalIntegral.integral_ofReal]
  have hcos : ∫ w in (-A)..A, 2 * (gs w * Real.cos (τ * w)) = 2 * cosTransform gs τ := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    unfold cosTransform
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      have hw' : A < |w| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hw
        rcases hw with h | h
        · rw [lt_abs]; right; linarith
        · rw [lt_abs]; left; exact h
      rw [hsupp w hw', zero_mul])
  rw [hcos]
  push_cast
  ring

/-- **A cosine transform that vanishes almost everywhere on a ray vanishes.** For a square-integrable `g` supported in
`[−A, A]`: if `ĝ(τ) = 0` for almost every `τ > T`, then `ĝ = 0` everywhere (the transform is entire). -/
theorem cosTransform_eq_zero_of_ae_ray {A : ℝ} (hA : 0 < A) {gs : ℝ → ℝ} (hgs : MemLp gs 2 volume)
    (hsupp : ∀ w, A < |w| → gs w = 0) {T : ℝ}
    (hray : ∀ᵐ τ ∂(volume.restrict (Ioi T)), cosTransform gs τ = 0) : ∀ τ, cosTransform gs τ = 0 := by
  set C : ℂ → ℂ := fun z => (expT A gs z + expT A gs (-z)) / 2 with hC
  have hE := differentiable_expT hA hgs
  have hCd : Differentiable ℂ C := (hE.add (hE.comp differentiable_neg)).div_const 2
  have hlink : ∀ τ : ℝ, C τ = ((cosTransform gs τ : ℝ) : ℂ) := fun τ => cos_link hA hgs hsupp τ
  have hcont : Continuous (cosTransform gs) := by
    have h1 : Continuous (fun τ : ℝ => (C τ).re) :=
      Complex.continuous_re.comp (hCd.continuous.comp Complex.continuous_ofReal)
    refine h1.congr fun τ => ?_
    rw [hlink]
    simp
  have hzero : ∀ τ, T < τ → cosTransform gs τ = 0 := by
    have h := Measure.eqOn_open_of_ae_eq (f := cosTransform gs) (g := fun _ => (0:ℝ)) hray isOpen_Ioi
      hcont.continuousOn continuousOn_const
    exact fun τ hτ => h hτ
  have hCa : AnalyticOnNhd ℂ C univ := hCd.differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ z in 𝓝[≠] ((T + 1 : ℝ) : ℂ), C z = 0 := by
    have hu : Tendsto (fun k : ℕ => (((T + 1 + 1 / ((k:ℝ) + 1) : ℝ)) : ℂ)) atTop
        (𝓝[≠] ((T + 1 : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have h1 : Tendsto (fun k : ℕ => T + 1 + 1 / ((k:ℝ) + 1)) atTop (𝓝 (T + 1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto _).comp h1
      · have hk : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        linarith
    refine hu.frequently (Frequently.of_forall fun k => ?_)
    have hk : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    rw [hlink, hzero _ (by linarith)]
    simp
  have hC0 := hCa.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _) hfreq
  intro τ
  have h := hC0 (mem_univ ((τ : ℝ) : ℂ))
  rw [hlink, Pi.zero_apply] at h
  exact_mod_cast h

end RH.Bootstrap.NullWire

/-! ## Part 4 — complementary slackness wired into the null-window door

The null-window route produces, from a failure of RH, a critical pair `(n, y*)` and a null vector: an `L²` limit `g*` of
windows `f_j` of level `y*` of zero pole moment with `∫ g*² = 1` and `W_n(f_j) → 0`.  A lift of `W_n` at level `y*` (a nonnegative
density representing the form, with a positive margin at large frequency) is incompatible with such a vector. -/

namespace RH.Bootstrap.NullWire

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

/-- **A lift of the fixed form `W_n` on windows of level `y`:** a measurable density `L` on the frequency axis,
nonnegative on `τ > 0`, at least a positive constant from some frequency on, and representing the form: for every
level-`y` window `g` of zero pole moment, `ĝ² L` is integrable on `(0, ∞)` and `W_n(g) = (1/π) ∫ ĝ² L`. -/
structure Lift (n y : ℝ) where
  L : ℝ → ℝ
  meas : Measurable L
  nonneg : ∀ τ, 0 < τ → 0 ≤ L τ
  far : ∃ T m : ℝ, 0 < m ∧ ∀ τ, T ≤ τ → m ≤ L τ
  rep : ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 →
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * L τ) (Ioi 0) ∧
      weilForm n g = (1 / Real.pi) * ∫ τ in Ioi (0:ℝ), cosTransform g τ ^ 2 * L τ

/-- `L²` convergence of windows to `g*` gives convergence of `∫ f_j²` to `∫ g*²`. -/
lemma tendsto_integral_sq_of_l2 {y : ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ j, IsWindow y (f j)) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ w, f j w ^ 2) atTop (𝓝 (∫ w, gs w ^ 2)) := by
  have hcross := tendsto_integral_mul_of_l2 (fun j => memLp_window (hf j)) hgs hgs hlim
  have hgg : ∫ w, gs w * gs w = ∫ w, gs w ^ 2 := by
    congr 1
    funext w
    ring
  rw [hgg] at hcross
  have i3 : Integrable (fun w => gs w ^ 2) := hgs.integrable_sq
  have key : ∀ j, ∫ w, f j w ^ 2
      = (∫ w, (f j w - gs w) ^ 2) + 2 * (∫ w, f j w * gs w) - ∫ w, gs w ^ 2 := by
    intro j
    have i1 : Integrable (fun w => (f j w - gs w) ^ 2) := ((memLp_window (hf j)).sub hgs).integrable_sq
    have i2 : Integrable (fun w => f j w * gs w) := integrable_mul_of_memLp (memLp_window (hf j)) hgs
    have e : (fun w => f j w ^ 2) = fun w => (f j w - gs w) ^ 2 + 2 * (f j w * gs w) - gs w ^ 2 := by
      funext w
      ring
    have i12 : Integrable (fun w => (f j w - gs w) ^ 2 + 2 * (f j w * gs w)) := i1.add (i2.const_mul 2)
    have s1 : ∫ w, ((f j w - gs w) ^ 2 + 2 * (f j w * gs w) - gs w ^ 2)
        = (∫ w, ((f j w - gs w) ^ 2 + 2 * (f j w * gs w))) - ∫ w, gs w ^ 2 := integral_sub i12 i3
    have s2 : ∫ w, ((f j w - gs w) ^ 2 + 2 * (f j w * gs w))
        = (∫ w, (f j w - gs w) ^ 2) + ∫ w, 2 * (f j w * gs w) := integral_add i1 (i2.const_mul 2)
    rw [e, s1, s2, integral_const_mul]
  have h := (hlim.add (hcross.const_mul 2)).sub_const (∫ w, gs w ^ 2)
  have e2 : (0:ℝ) + 2 * (∫ w, gs w ^ 2) - ∫ w, gs w ^ 2 = ∫ w, gs w ^ 2 := by ring
  rw [e2] at h
  exact h.congr fun j => (key j).symm

/-- **Complementary slackness in the limit.** If the forms `W_n(f_j)` of windows tend to `0` and their transforms
converge pointwise to `a`, then `a² L = 0` at almost every frequency `τ > 0`: the limit carries no spectral mass where
the lift is positive. -/
lemma limit_slack {n y : ℝ} (S : Lift n y) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j) ∧ poleMoment (f j) = 0) {a : ℝ → ℝ}
    (hpt : ∀ τ, Tendsto (fun j => cosTransform (f j) τ) atTop (𝓝 (a τ)))
    (hW : Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0)) :
    ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), a τ ^ 2 * S.L τ = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hF0 : ∀ i, ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ cosTransform (f i) τ ^ 2 * S.L τ := fun i =>
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (S.nonneg τ hτ))
  have hFm : ∀ i, Measurable (fun τ => cosTransform (f i) τ ^ 2 * S.L τ) := fun i =>
    ((cosTransform_decay' (hf i).1).1.measurable.pow_const 2).mul S.meas
  have hFi : ∀ i, Integrable (fun τ => cosTransform (f i) τ ^ 2 * S.L τ) (volume.restrict (Ioi (0:ℝ))) :=
    fun i => (S.rep _ (hf i).1 (hf i).2).1
  have hlimF : ∀ τ, Tendsto (fun i => cosTransform (f i) τ ^ 2 * S.L τ) atTop (𝓝 (a τ ^ 2 * S.L τ)) :=
    fun τ => ((hpt τ).pow 2).mul_const _
  have hIeq : ∀ i, ∫ τ in Ioi (0:ℝ), cosTransform (f i) τ ^ 2 * S.L τ = Real.pi * weilForm n (f i) := by
    intro i
    rw [(S.rep _ (hf i).1 (hf i).2).2]
    field_simp
  have hI0 : Tendsto (fun i => ∫ τ in Ioi (0:ℝ), cosTransform (f i) τ ^ 2 * S.L τ) atTop (𝓝 0) := by
    have h := hW.const_mul Real.pi
    rw [mul_zero] at h
    exact h.congr fun i => (hIeq i).symm
  have hG : ∀ ε : ℝ, 0 < ε →
      Integrable (fun τ => a τ ^ 2 * S.L τ) (volume.restrict (Ioi (0:ℝ))) ∧
        ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ ≤ ε := fun ε hε =>
    fatou_real hF0 hFm hFi hlimF (hI0.eventually (eventually_le_nhds hε))
  have hGint := (hG 1 one_pos).1
  have hGnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun τ => a τ ^ 2 * S.L τ :=
    (ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (S.nonneg τ hτ))
  have hGle : ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ ≤ 0 := by
    by_contra hc
    have hpos : 0 < ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ := not_le.mp hc
    have := (hG _ (half_pos hpos)).2
    linarith
  have hGzero : ∫ τ in Ioi (0:ℝ), a τ ^ 2 * S.L τ = 0 :=
    le_antisymm hGle (integral_nonneg_of_ae hGnn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hGnn hGint).mp hGzero
  filter_upwards [hae] with τ h1
  exact h1

/-- **Approximate lifts of the fixed form `W_n` on windows of level `y`:** for every `ε > 0` a measurable density `L ε`
on the frequency axis that represents the form (`W_n(g) = (1/π) ∫ ĝ² L ε` on pole-free windows of level `y`) and is at
least `−ε` on `τ > 0`, with one margin for all of them: `L ε τ ≥ m > 0` for `τ ≥ T`. -/
structure ApproxLift (n y : ℝ) where
  T : ℝ
  m : ℝ
  hm : 0 < m
  L : ℝ → ℝ → ℝ
  meas : ∀ ε, 0 < ε → Measurable (L ε)
  low : ∀ ε, 0 < ε → ∀ τ, 0 < τ → -ε ≤ L ε τ
  far : ∀ ε, 0 < ε → ∀ τ, T ≤ τ → m ≤ L ε τ
  rep : ∀ ε, 0 < ε → ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 →
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * L ε τ) (Ioi 0) ∧
      weilForm n g = (1 / Real.pi) * ∫ τ in Ioi (0:ℝ), cosTransform g τ ^ 2 * L ε τ

/-- **Approximate lifts exclude the null vector.** No function `g*` with `∫ g*² = 1` supported in the level-`y` window is
an `L²` limit of level-`y` windows of zero pole moment whose forms `W_n` tend to `0`, if `W_n` has approximate lifts at
level `y`.  The common margin keeps at least half of the windows' spectral mass `π` on a bounded range; slackness, for
every `ε`, bounds the limit transform's mass beyond the margin's frequency by `2επ/m`, so it vanishes there; being
entire, it vanishes everywhere. -/
theorem no_null_of_approxLift {n y : ℝ} (hy : 1 < y) (S : ApproxLift n y) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (h1 : ∫ w, gs w ^ 2 = 1) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j) ∧ poleMoment (f j) = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0))
    (hW : Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0)) : False := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm : 0 < S.m := S.hm
  have hm' : S.m ≠ 0 := hm.ne'
  have hfw : ∀ j, IsWindow y (f j) := fun j => (hf j).1
  have hpt : ∀ τ, Tendsto (fun j => cosTransform (f j) τ) atTop (𝓝 (cosTransform gs τ)) :=
    fun τ => tendsto_cosTransform_of_l2 hfw hgs hsupp hlim τ
  have hN : Tendsto (fun j => ∫ w, f j w ^ 2) atTop (𝓝 1) := by
    have h := tendsto_integral_sq_of_l2 hfw hgs hlim
    rwa [h1] at h
  set T0 : ℝ := max S.T 0 with hT0
  have hT0nn : (0:ℝ) ≤ T0 := le_max_right _ _
  have hTT0 : S.T ≤ T0 := le_max_left _ _
  have hsqint : ∀ j, IntegrableOn (fun τ => cosTransform (f j) τ ^ 2) (Ioi 0) := fun j => integrableOn_sq (hfw j)
  have hsub : Ioi T0 ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi hT0nn
  have hsubc : Ioc (0:ℝ) T0 ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have hsplit : ∀ F : ℝ → ℝ, IntegrableOn F (Ioi 0) →
      ∫ τ in Ioi (0:ℝ), F τ = (∫ τ in Ioc (0:ℝ) T0, F τ) + ∫ τ in Ioi T0, F τ := by
    intro F hF
    rw [← Ioc_union_Ioi_eq_Ioi hT0nn]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hF.mono_set hsubc) (hF.mono_set hsub)
  have htot : ∀ j, ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2 = Real.pi * ∫ w, f j w ^ 2 := by
    intro j
    have h := integral_sq_spectral (hfw j)
    rw [← h]
    field_simp
  have hcN : ∀ j, ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2 ≤ Real.pi * ∫ w, f j w ^ 2 := by
    intro j
    have h := hsplit _ (hsqint j)
    have hnn : 0 ≤ ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioi fun τ _ => sq_nonneg _
    rw [htot j] at h
    linarith
  have hrep : ∀ ε, 0 < ε → ∀ j, IntegrableOn (fun τ => cosTransform (f j) τ ^ 2 * S.L ε τ) (Ioi 0) ∧
      ∫ τ in Ioi (0:ℝ), cosTransform (f j) τ ^ 2 * S.L ε τ = Real.pi * weilForm n (f j) := by
    intro ε hε j
    obtain ⟨hi, he⟩ := S.rep ε hε _ (hf j).1 (hf j).2
    refine ⟨hi, ?_⟩
    rw [he]
    field_simp
  -- the windows' mass beyond `T0`
  have htail : ∀ ε, 0 < ε → ∀ j, S.m * ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2
      ≤ Real.pi * weilForm n (f j) + ε * (Real.pi * ∫ w, f j w ^ 2) := by
    intro ε hε j
    obtain ⟨hi, he⟩ := hrep ε hε j
    have hA : ∫ τ in Ioi T0, S.m * cosTransform (f j) τ ^ 2
        ≤ ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2 * S.L ε τ :=
      setIntegral_mono_on (((hsqint j).mono_set hsub).const_mul _) (hi.mono_set hsub) measurableSet_Ioi
        (fun τ hτ => by
          have hL := S.far ε hε τ (hTT0.trans (le_of_lt hτ))
          nlinarith [sq_nonneg (cosTransform (f j) τ)])
    have hB : ∫ τ in Ioc (0:ℝ) T0, (-ε) * cosTransform (f j) τ ^ 2
        ≤ ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2 * S.L ε τ :=
      setIntegral_mono_on (((hsqint j).mono_set hsubc).const_mul _) (hi.mono_set hsubc) measurableSet_Ioc
        (fun τ hτ => by
          have hL := S.low ε hε τ hτ.1
          nlinarith [sq_nonneg (cosTransform (f j) τ)])
    have hS := hsplit _ hi
    rw [integral_const_mul] at hA hB
    rw [he] at hS
    have hc := mul_le_mul_of_nonneg_left (hcN j) hε.le
    linarith
  -- dominated convergence on `(0, T0]`
  have hbound : ∀ᶠ j in atTop, ∀ τ, |cosTransform (f j) τ| ≤ (2 + Real.log y) / 2 := by
    have hev : ∀ᶠ j in atTop, ∫ w, f j w ^ 2 ≤ 2 := hN.eventually (eventually_le_nhds (by norm_num))
    filter_upwards [hev] with j hj τ
    calc |cosTransform (f j) τ| ≤ ∫ w, |f j w| := abs_cosTransform_window_le (hfw j) τ
      _ ≤ ((∫ w, f j w ^ 2) + Real.log y) / 2 := integral_abs_window_le (hfw j) hy
      _ ≤ (2 + Real.log y) / 2 := by linarith
  have hdct : Tendsto (fun j => ∫ τ in Ioc (0:ℝ) T0, cosTransform (f j) τ ^ 2) atTop
      (𝓝 (∫ τ in Ioc (0:ℝ) T0, cosTransform gs τ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ((2 + Real.log y) / 2) ^ 2)
      (Eventually.of_forall fun j =>
        ((cosTransform_decay' (hfw j)).1.pow 2).aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun τ => (hpt τ).pow 2)
    filter_upwards [hbound] with j hj
    refine ae_of_all _ fun τ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hj τ) 2
  -- at least half of the mass `π` stays on `(0, T0]` (take `ε = m/2`)
  have hmassge : Real.pi / 2 ≤ ∫ τ in Ioc (0:ℝ) T0, cosTransform gs τ ^ 2 := by
    have hε : 0 < S.m / 2 := half_pos hm
    have hlow : Tendsto (fun j => Real.pi * (∫ w, f j w ^ 2)
        - (Real.pi * weilForm n (f j) + S.m / 2 * (Real.pi * ∫ w, f j w ^ 2)) / S.m) atTop
        (𝓝 (Real.pi * 1 - (Real.pi * 0 + S.m / 2 * (Real.pi * 1)) / S.m)) :=
      (hN.const_mul _).sub (((hW.const_mul _).add ((hN.const_mul _).const_mul _)).div_const _)
    have hval : Real.pi * 1 - (Real.pi * 0 + S.m / 2 * (Real.pi * 1)) / S.m = Real.pi / 2 := by
      field_simp
      ring
    rw [hval] at hlow
    refine le_of_tendsto_of_tendsto' hlow hdct (fun j => ?_)
    have h1' := hsplit _ (hsqint j)
    rw [htot j] at h1'
    have h3' := htail _ hε j
    have h4 : ∫ τ in Ioi T0, cosTransform (f j) τ ^ 2
        ≤ (Real.pi * weilForm n (f j) + S.m / 2 * (Real.pi * ∫ w, f j w ^ 2)) / S.m := by
      rw [le_div_iff₀ hm]
      linarith
    linarith
  -- slackness for every `ε`: the limit transform's mass beyond `T0`
  have hmeasA : Measurable (cosTransform gs) :=
    measurable_of_tendsto_metrizable (fun j => (cosTransform_decay' (hfw j)).1.measurable)
      (tendsto_pi_nhds.mpr hpt)
  have hslack : ∀ ε, 0 < ε → IntegrableOn (fun τ => cosTransform gs τ ^ 2) (Ioi T0) ∧
      S.m * ∫ τ in Ioi T0, cosTransform gs τ ^ 2 ≤ 2 * ε * Real.pi := by
    intro ε hε
    have hF0 : ∀ i, ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ cosTransform (f i) τ ^ 2 * (S.L ε τ + ε) :=
      fun i => (ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (by linarith [S.low ε hε τ hτ]))
    have hFm : ∀ i, Measurable (fun τ => cosTransform (f i) τ ^ 2 * (S.L ε τ + ε)) := fun i =>
      ((cosTransform_decay' (hfw i)).1.measurable.pow_const 2).mul ((S.meas ε hε).add_const ε)
    have hFi : ∀ i, Integrable (fun τ => cosTransform (f i) τ ^ 2 * (S.L ε τ + ε))
        (volume.restrict (Ioi (0:ℝ))) := fun i => by
      have h := Integrable.add (hrep ε hε i).1 ((hsqint i).const_mul ε)
      refine h.congr (ae_of_all _ fun τ => ?_)
      simp only [Pi.add_apply]
      ring
    have hFint : ∀ i, ∫ τ in Ioi (0:ℝ), cosTransform (f i) τ ^ 2 * (S.L ε τ + ε)
        = Real.pi * weilForm n (f i) + ε * (Real.pi * ∫ w, f i w ^ 2) := by
      intro i
      have e : (fun τ => cosTransform (f i) τ ^ 2 * (S.L ε τ + ε))
          = fun τ => cosTransform (f i) τ ^ 2 * S.L ε τ + ε * cosTransform (f i) τ ^ 2 := by
        funext τ
        ring
      rw [e, integral_add (hrep ε hε i).1 ((hsqint i).const_mul ε), integral_const_mul,
        (hrep ε hε i).2, htot i]
    have hlimF : ∀ τ, Tendsto (fun i => cosTransform (f i) τ ^ 2 * (S.L ε τ + ε)) atTop
        (𝓝 (cosTransform gs τ ^ 2 * (S.L ε τ + ε))) := fun τ => ((hpt τ).pow 2).mul_const _
    have hev : ∀ᶠ i in atTop, ∫ τ in Ioi (0:ℝ), cosTransform (f i) τ ^ 2 * (S.L ε τ + ε)
        ≤ 2 * ε * Real.pi := by
      have ht : Tendsto (fun i => Real.pi * weilForm n (f i) + ε * (Real.pi * ∫ w, f i w ^ 2)) atTop
          (𝓝 (Real.pi * 0 + ε * (Real.pi * 1))) := (hW.const_mul _).add ((hN.const_mul _).const_mul _)
      have hlt : Real.pi * 0 + ε * (Real.pi * 1) < 2 * ε * Real.pi := by nlinarith
      filter_upwards [ht.eventually (eventually_le_nhds hlt)] with i hi
      rw [hFint i]
      exact hi
    obtain ⟨hGi, hGle⟩ := fatou_real hF0 hFm hFi hlimF hev
    have hGi' : IntegrableOn (fun τ => cosTransform gs τ ^ 2 * (S.L ε τ + ε)) (Ioi T0) :=
      IntegrableOn.mono_set hGi hsub
    have hpw : ∀ τ, τ ∈ Ioi T0 → cosTransform gs τ ^ 2 * S.m ≤ cosTransform gs τ ^ 2 * (S.L ε τ + ε) :=
      fun τ hτ => mul_le_mul_of_nonneg_left
        (by linarith [S.far ε hε τ (hTT0.trans (le_of_lt hτ))]) (sq_nonneg _)
    have hai : IntegrableOn (fun τ => cosTransform gs τ ^ 2) (Ioi T0) := by
      refine Integrable.mono' (hGi'.const_mul (1 / S.m)) (hmeasA.pow_const 2).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun τ hτ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc cosTransform gs τ ^ 2 = 1 / S.m * (cosTransform gs τ ^ 2 * S.m) := by field_simp
        _ ≤ 1 / S.m * (cosTransform gs τ ^ 2 * (S.L ε τ + ε)) :=
          mul_le_mul_of_nonneg_left (hpw τ hτ) (by positivity)
    refine ⟨hai, ?_⟩
    have hA : ∫ τ in Ioi T0, cosTransform gs τ ^ 2 * S.m
        ≤ ∫ τ in Ioi T0, cosTransform gs τ ^ 2 * (S.L ε τ + ε) :=
      setIntegral_mono_on (hai.mul_const _) hGi' measurableSet_Ioi hpw
    have hB : ∫ τ in Ioi T0, cosTransform gs τ ^ 2 * (S.L ε τ + ε)
        ≤ ∫ τ in Ioi (0:ℝ), cosTransform gs τ ^ 2 * (S.L ε τ + ε) :=
      setIntegral_mono_set hGi ((ae_restrict_iff' measurableSet_Ioi).mpr
        (ae_of_all _ fun τ hτ => mul_nonneg (sq_nonneg _) (by linarith [S.low ε hε τ hτ])))
        (Eventually.of_forall hsub)
    rw [integral_mul_const] at hA
    linarith
  -- so the limit transform vanishes almost everywhere beyond `T0`, hence everywhere
  have hray : ∀ᵐ τ ∂(volume.restrict (Ioi T0)), cosTransform gs τ = 0 := by
    have hai := (hslack 1 one_pos).1
    have hle : ∫ τ in Ioi T0, cosTransform gs τ ^ 2 ≤ 0 := by
      by_contra hc
      have hpos : 0 < ∫ τ in Ioi T0, cosTransform gs τ ^ 2 := not_le.mp hc
      have hε : 0 < S.m * (∫ τ in Ioi T0, cosTransform gs τ ^ 2) / (4 * Real.pi) :=
        div_pos (mul_pos hm hpos) (by positivity)
      have h := (hslack _ hε).2
      have e : 2 * (S.m * (∫ τ in Ioi T0, cosTransform gs τ ^ 2) / (4 * Real.pi)) * Real.pi
          = S.m * (∫ τ in Ioi T0, cosTransform gs τ ^ 2) / 2 := by
        field_simp
        ring
      rw [e] at h
      nlinarith [mul_pos hm hpos]
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi T0)] fun τ => cosTransform gs τ ^ 2 :=
      ae_of_all _ fun τ => sq_nonneg _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hai).mp
      (le_antisymm hle (integral_nonneg_of_ae hnn))
    filter_upwards [hz] with τ h
    exact (pow_eq_zero_iff two_ne_zero).mp h
  have hall := cosTransform_eq_zero_of_ae_ray (half_pos (Real.log_pos hy)) hgs hsupp hray
  have hzeroInt : ∫ τ in Ioc (0:ℝ) T0, cosTransform gs τ ^ 2 = 0 := by simp [hall]
  rw [hzeroInt] at hmassge
  linarith

/-- A lift is a family of approximate lifts. -/
noncomputable def Lift.toApprox {n y : ℝ} (S : Lift n y) : ApproxLift n y where
  T := S.far.choose
  m := S.far.choose_spec.choose
  hm := S.far.choose_spec.choose_spec.1
  L := fun _ => S.L
  meas := fun _ _ => S.meas
  low := fun ε hε τ hτ => by
    have := S.nonneg τ hτ
    linarith
  far := fun _ _ => S.far.choose_spec.choose_spec.2
  rep := fun _ _ => S.rep

/-- **A lift excludes the null vector.** -/
theorem no_null_of_lift {n y : ℝ} (hy : 1 < y) (S : Lift n y) {gs : ℝ → ℝ}
    (hgs : MemLp gs 2 volume) (hsupp : ∀ w, Real.log y / 2 < |w| → gs w = 0)
    (h1 : ∫ w, gs w ^ 2 = 1) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, IsWindow y (f j) ∧ poleMoment (f j) = 0)
    (hlim : Tendsto (fun j => ∫ w, (f j w - gs w) ^ 2) atTop (𝓝 0))
    (hW : Tendsto (fun j => weilForm n (f j)) atTop (𝓝 0)) : False :=
  no_null_of_approxLift hy S.toApprox hgs hsupp h1 hf hlim hW

/-- **The door from approximate lifts.** If at every critical pair `(n, y*)` the form `W_n` has approximate lifts at
level `y*`, then Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_approxLifts
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (ApproxLift (n : ℝ) ystar)) :
    _root_.RiemannHypothesis := by
  apply RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_critical_null_vector
  rintro ⟨n, hn, ystar, hle, hle', hpos, hneg, gs, hgs, -, hsupp, h1, -, -, -, f, hf, hlim, hW⟩
  obtain ⟨S⟩ := H n hn ystar hle hle' (hpos ystar hle le_rfl) hneg
  have hy : 1 < ystar := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact no_null_of_approxLift hy S hgs hsupp h1 hf hlim hW

/-- **The door.** If at every critical pair `(n, y*)` (`n ≥ 2`, `n ≤ y* ≤ n + 1`, the fixed form `W_n` nonnegative on
pole-free windows of level `y*` and not beyond) the form `W_n` has a lift at level `y*`, then Mathlib's
`RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_lifts
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (Lift (n : ℝ) ystar)) :
    _root_.RiemannHypothesis := by
  apply RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_critical_null_vector
  rintro ⟨n, hn, ystar, hle, hle', hpos, hneg, gs, hgs, -, hsupp, h1, -, -, -, f, hf, hlim, hW⟩
  obtain ⟨S⟩ := H n hn ystar hle hle' (hpos ystar hle le_rfl) hneg
  have hy : 1 < ystar := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact no_null_of_lift hy S hgs hsupp h1 hf hlim hW

end RH.Bootstrap.NullWire

/-! ## Part 5 — the bridge: a far completion is a lift

A far completion at level `y` whose far part is measurable and bounded below is a lift of `W_n` at level `y` whenever
`W_n = W_y` on level-`y` windows (`⌊y⌋ = n`, or `y = n + 1`).  The margin at large frequency is the growth of the
archimedean kernel. -/

namespace RH.Bootstrap.NullWire

open MeasureTheory Set Filter Topology RH.Thesis RH.Hammer.WeilCohnElkies

/-- What the primes `p ≤ x` can take away from the Euler-completed kernel, at most: `Σ log p · ((1 + r)/(1 − r) − 1)`,
`r = p^{−1/2}`. -/
noncomputable def primeBound (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    Real.log p * ((1 + 1 / Real.sqrt p) / (1 - 1 / Real.sqrt p) - 1)

/-- The Euler-completed kernel is at least the archimedean kernel minus a constant of the level. -/
theorem Ex_ge (x τ : ℝ) : archKernel τ - primeBound x ≤ Ex x τ := by
  have h : -primeBound x ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p)) := by
    unfold primeBound
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hs : (1:ℝ) < Real.sqrt p := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have h0 : (0:ℝ) ≤ 1 / Real.sqrt p := by positivity
    have h1 : 1 / Real.sqrt p < 1 := by
      rw [div_lt_one (by linarith)]
      exact hs
    have hP := poissonK_le h0 h1 (τ * Real.log p)
    have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hP hlog]
  unfold Ex
  linarith

/-- **The margin at large frequency.** For every level `x` and every `B` there is `T > 0` beyond which
`Ex x τ − B ≥ 1`: the archimedean kernel grows like `log τ`. -/
theorem exists_margin (x B : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ τ, T ≤ τ → 1 ≤ Ex x τ - B := by
  refine ⟨max 17 (2 * Real.pi * Real.exp (primeBound x + B + 2)), by positivity, fun τ hτ => ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h17 : (17:ℝ) ≤ τ := (le_max_left _ _).trans hτ
  have hE : 2 * Real.pi * Real.exp (primeBound x + B + 2) ≤ τ := (le_max_right _ _).trans hτ
  have hτpos : 0 < τ := by linarith
  have harch := RH.Plans.DigammaFix.ArchLogSharp.archKernel_ge_log_sharp (τ := τ) (by linarith)
  have hlog : primeBound x + B + 2 ≤ Real.log (τ / (2 * Real.pi)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc Real.exp (primeBound x + B + 2) * (2 * Real.pi)
        = 2 * Real.pi * Real.exp (primeBound x + B + 2) := by ring
      _ ≤ τ := hE
  have h17' : 17 / τ ≤ 1 := by
    rw [div_le_one hτpos]
    exact h17
  have hEx := Ex_ge x τ
  linarith

/-- Inside `[n, n + 1)` the form only sees `⌊y⌋`. -/
theorem weilForm_eq_of_floor {n : ℕ} {y : ℝ} (hfl : ⌊y⌋₊ = n) (g : ℝ → ℝ) :
    weilForm (n : ℝ) g = weilForm y g := by
  unfold weilForm primeComb
  rw [Nat.floor_natCast, hfl]

/-- **The bridge.** A far completion at level `y`, with `W_n = W_y` on level-`y` windows and a measurable far part
bounded below on `τ > 0`, is a lift of `W_n` at level `y`. -/
noncomputable def Lift.ofFar {n y : ℝ} (hy : 1 < y) (C : FarCompletion y)
    (hW : ∀ g : ℝ → ℝ, IsWindow y g → weilForm n g = weilForm y g)
    (hFm : Measurable C.F) {B : ℝ} (hB : ∀ τ, 0 < τ → -B ≤ C.F τ) : Lift n y where
  L := fun τ => Ex y τ + C.F τ
  meas := (continuous_Ex y).measurable.add hFm
  nonneg := C.lift
  far := by
    obtain ⟨T, hT0, hT⟩ := exists_margin y B
    refine ⟨T, 1, one_pos, fun τ hτ => ?_⟩
    have h1 := hT τ hτ
    have h2 := hB τ (lt_of_lt_of_le hT0 hτ)
    linarith
  rep := fun g hg hM => by
    refine ⟨?_, ?_⟩
    · refine (Integrable.add (integrableOn_sq_Ex hg) (C.int g hg hM)).congr (ae_of_all _ fun τ => ?_)
      simp only [Pi.add_apply]
      ring
    · rw [hW g hg]
      exact weilForm_eq_lift hy C hg hM

/-- **The door from far completions at the critical pairs.** If at every critical pair `(n, y*)` there is a far
completion at level `y*` with a measurable far part bounded below, then Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_far_at_critical
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 →
      RH.Connections.NullWindow.PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ RH.Connections.NullWindow.PosAt n y) →
      ∃ C : FarCompletion ystar, Measurable C.F ∧ ∃ B : ℝ, ∀ τ, 0 < τ → -B ≤ C.F τ) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_lifts fun n hn ystar hle hle' hpos hneg => ?_
  obtain ⟨C, hFm, B, hB⟩ := H n hn ystar hle hle' hpos hneg
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 < ystar := by linarith
  have hW : ∀ g : ℝ → ℝ, IsWindow ystar g → weilForm (n : ℝ) g = weilForm ystar g := by
    intro g hg
    rcases lt_or_eq_of_le hle' with hlt | heq
    · exact weilForm_eq_of_floor ((Nat.floor_eq_iff (by linarith)).mpr ⟨hle, hlt⟩) g
    · subst heq
      exact (RH.Stitch.TransferStep.weilForm_succ_eq hn hg).symm
  exact ⟨Lift.ofFar hy C hW hFm hB⟩

/-- The far part of a photon certificate is continuous in the frequency. -/
theorem continuous_farPart {x : ℝ} (C : WeilMagicP x) : Continuous (farPart C) := by
  have hph : Continuous (fun τ : ℝ => photonK (Real.log x) τ) := by
    show Continuous (fun τ : ℝ => ∫ t in Icc (-Real.log x) (Real.log x), Real.cosh (t / 2) * Real.cos (τ * t))
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  show Continuous (fun τ => ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * photonK (Real.log x) τ)
  exact (continuous_finsetSum _ fun j _ => by fun_prop).add (continuous_const.mul hph)

/-- The far part of a photon certificate is bounded below. -/
theorem farPart_ge {x : ℝ} (hx : 1 ≤ x) (C : WeilMagicP x) (τ : ℝ) :
    -(∑ j, |C.d j| + |C.c| * (4 * Real.sinh (Real.log x / 2))) ≤ farPart C τ := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : -(∑ j, |C.d j|) ≤ ∑ j, C.d j * Real.cos (τ * C.s j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := abs_mul (C.d j) (Real.cos (τ * C.s j))
    have h2 : |C.d j| * |Real.cos (τ * C.s j)| ≤ |C.d j| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    have h3 := neg_abs_le (C.d j * Real.cos (τ * C.s j))
    linarith
  have h2 : -(|C.c| * (4 * Real.sinh (Real.log x / 2))) ≤ C.c * photonK (Real.log x) τ := by
    have h := abs_mul C.c (photonK (Real.log x) τ)
    have h2 : |C.c| * |photonK (Real.log x) τ| ≤ |C.c| * (4 * Real.sinh (Real.log x / 2)) :=
      mul_le_mul_of_nonneg_left (abs_photonK_le hL τ) (abs_nonneg _)
    have h3 := neg_abs_le (C.c * photonK (Real.log x) τ)
    linarith
  unfold farPart
  linarith

/-- **The door from photon certificates at the critical pairs.** If at every critical pair `(n, y*)` there is a photon
certificate at level `y*`, then Mathlib's `RiemannHypothesis` holds: nonnegativity of the form at a critical pair
cannot come with a photon certificate unless RH holds. -/
theorem riemannHypothesis_of_magicP_at_critical
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 →
      RH.Connections.NullWindow.PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ RH.Connections.NullWindow.PosAt n y) →
      Nonempty (WeilMagicP ystar)) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_far_at_critical fun n hn ystar hle hle' hpos hneg => ?_
  obtain ⟨C⟩ := H n hn ystar hle hle' hpos hneg
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hy1 : 1 ≤ ystar := by linarith
  exact ⟨ofMagicP C, (continuous_farPart C).measurable, _, fun τ _ => farPart_ge hy1 C τ⟩

/-- **Approximate far completions at level `y`:** for every `ε > 0` a measurable far part `F ε` (integrable against
`ĝ²` and integrating to zero, for every level-`y` window of zero pole moment) that lifts the Euler-completed kernel to at
least `−ε` on `τ > 0`, with one lower bound `−B` for all the far parts. -/
structure ApproxFar (y : ℝ) where
  B : ℝ
  F : ℝ → ℝ → ℝ
  meas : ∀ ε, 0 < ε → Measurable (F ε)
  int : ∀ ε, 0 < ε → ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 →
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * F ε τ) (Ioi 0)
  sumRule : ∀ ε, 0 < ε → ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 →
    ∫ τ in Ioi (0:ℝ), cosTransform g τ ^ 2 * F ε τ = 0
  low : ∀ ε, 0 < ε → ∀ τ, 0 < τ → -ε ≤ Ex y τ + F ε τ
  bdd : ∀ ε, 0 < ε → ∀ τ, 0 < τ → -B ≤ F ε τ

/-- Approximate far completions give approximate lifts. -/
noncomputable def ApproxLift.ofFar {n y : ℝ} (hy : 1 < y) (C : ApproxFar y)
    (hW : ∀ g : ℝ → ℝ, IsWindow y g → weilForm n g = weilForm y g) : ApproxLift n y where
  T := (exists_margin y C.B).choose
  m := 1
  hm := one_pos
  L := fun ε τ => Ex y τ + C.F ε τ
  meas := fun ε hε => (continuous_Ex y).measurable.add (C.meas ε hε)
  low := C.low
  far := fun ε hε τ hτ => by
    obtain ⟨hT0, hT⟩ := (exists_margin y C.B).choose_spec
    have h1 := hT τ hτ
    have h2 := C.bdd ε hε τ (lt_of_lt_of_le hT0 hτ)
    linarith
  rep := fun ε hε g hg hM => by
    have hE : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex y τ) (Ioi 0) := integrableOn_sq_Ex hg
    have hF := C.int ε hε g hg hM
    have hfun : (fun τ => cosTransform g τ ^ 2 * (Ex y τ + C.F ε τ))
        = fun τ => cosTransform g τ ^ 2 * Ex y τ + cosTransform g τ ^ 2 * C.F ε τ := by
      funext τ
      ring
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact Integrable.add hE hF
    · rw [hW g hg, weilForm_eq_Kx hg hM, ← integral_sq_Ex hy hg, hfun, integral_add hE hF,
        C.sumRule ε hε g hg hM, add_zero]

/-- **The door from approximate far completions at the critical pairs.** If at every critical pair `(n, y*)` there are,
for every `ε > 0`, far parts lifting the kernel to at least `−ε`, measurable and bounded below by one constant, then
Mathlib's `RiemannHypothesis` holds: exact certificates are not needed, only certificates that miss by `ε` with far
parts that stay bounded below. -/
theorem riemannHypothesis_of_approx_far_at_critical
    (H : ∀ n : ℕ, 2 ≤ n → ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 →
      RH.Connections.NullWindow.PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ RH.Connections.NullWindow.PosAt n y) → Nonempty (ApproxFar ystar)) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_approxLifts fun n hn ystar hle hle' hpos hneg => ?_
  obtain ⟨C⟩ := H n hn ystar hle hle' hpos hneg
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 < ystar := by linarith
  have hW : ∀ g : ℝ → ℝ, IsWindow ystar g → weilForm (n : ℝ) g = weilForm ystar g := by
    intro g hg
    rcases lt_or_eq_of_le hle' with hlt | heq
    · exact weilForm_eq_of_floor ((Nat.floor_eq_iff (by linarith)).mpr ⟨hle, hlt⟩) g
    · subst heq
      exact (RH.Stitch.TransferStep.weilForm_succ_eq hn hg).symm
  exact ⟨ApproxLift.ofFar hy C hW⟩

end RH.Bootstrap.NullWire

/-! ## Part 6 — the record's duality is the fold of the paper's slits

The sealed `RH.HawkingPage.kw_duality` (`t ↦ (t + 1)/(t − 1)`, `sinh τ · sinh τ* = 1`) and `dualRung` are the fold
`z ↦ (z + 1)/(z − 1)` of the paper's uniformizing map (its Lemma 6.3), with `z = t = √(D − 1)`: a rung and its dual
are the two lips of one point of the slit, the position on the slit is the product of their Boltzmann variables, and
the self-dual rung `D = 4 + 2√2` is the tip, where `sinh τ = 1` and `e^{−2πx₁*} = 3 − 2√2`. -/

namespace RH.Bootstrap.Duality

open RH.HawkingPage

/-- **The position on the slit is the product of the Boltzmann variables of a rung and its dual.** With `t = √(D − 1)`,
`(t − 1)/(t(t + 1)) = y_D · y_{D*}` (the left side is `e^{2πb(t)}` of the paper's Lemma 6.3). -/
theorem unif_eq_yRung_mul {D : ℝ} (hD : 2 < D) :
    (Real.sqrt (D - 1) - 1) / (Real.sqrt (D - 1) * (Real.sqrt (D - 1) + 1))
      = yRung D * yRung (dualRung D) := by
  have ht : 1 < Real.sqrt (D - 1) := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have a1 : Real.sqrt (D - 1) - 1 ≠ 0 := by linarith
  have a2 : Real.sqrt (D - 1) + 1 ≠ 0 := by linarith
  have a3 : Real.sqrt (D - 1) ≠ 0 := by linarith
  have e1 : (Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) - 1) - 1 = 2 / (Real.sqrt (D - 1) - 1) := by
    field_simp; ring
  have e2 : (Real.sqrt (D - 1) + 1) / (Real.sqrt (D - 1) - 1) + 1
      = 2 * Real.sqrt (D - 1) / (Real.sqrt (D - 1) - 1) := by
    field_simp; ring
  unfold yRung
  rw [sqrt_dualRung hD, e1, e2]
  field_simp

/-- `√(3 + 2√2) = 1 + √2`. -/
theorem sqrt_three_add : Real.sqrt (3 + 2 * Real.sqrt 2) = 1 + Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [show 3 + 2 * Real.sqrt 2 = (1 + Real.sqrt 2) ^ 2 by linear_combination (-1 : ℝ) * hs]
  exact Real.sqrt_sq (by positivity)

/-- **The self-dual rung is `D = 4 + 2√2`.** -/
theorem dualRung_selfDual : dualRung (4 + 2 * Real.sqrt 2) = 4 + 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt (4 + 2 * Real.sqrt 2 - 1) = 1 + Real.sqrt 2 := by
    rw [show 4 + 2 * Real.sqrt 2 - 1 = 3 + 2 * Real.sqrt 2 by ring]
    exact sqrt_three_add
  have hs0 : Real.sqrt 2 ≠ 0 := hpos.ne'
  unfold dualRung
  rw [h3]
  have e : (1 + Real.sqrt 2 + 1) / (1 + Real.sqrt 2 - 1) = 1 + Real.sqrt 2 := by
    rw [div_eq_iff (by simp)]
    linear_combination (-1 : ℝ) * hs
  rw [e]
  linear_combination hs

/-- **At the self-dual rung `sinh τ = 1`**: with `t = e^τ = 1 + √2`, `(t − t⁻¹)/2 = 1`.  This is the paper's critical
point `sinh πb = 1`, `πx₁* = arcsinh 1 = log(1 + √2)`. -/
theorem sinh_selfDual : ((1 + Real.sqrt 2) - (1 + Real.sqrt 2)⁻¹) / 2 = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hs)
  rw [hinv]
  ring

/-- **The self-dual rung sits at the tip of the slit**: the product of its Boltzmann variable with itself is
`3 − 2√2 = e^{−2 arcsinh 1}`, the value of the paper's uniformizing map at the tip `x₁* = arcsinh(1)/π`. -/
theorem yRung_selfDual_sq :
    yRung (4 + 2 * Real.sqrt 2) * yRung (dualRung (4 + 2 * Real.sqrt 2))
      = Real.exp (-(2 * Real.arsinh 1)) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3 : Real.sqrt (4 + 2 * Real.sqrt 2 - 1) = 1 + Real.sqrt 2 := by
    rw [show 4 + 2 * Real.sqrt 2 - 1 = 3 + 2 * Real.sqrt 2 by ring]
    exact sqrt_three_add
  have hy : yRung (4 + 2 * Real.sqrt 2) = Real.sqrt 2 - 1 := by
    unfold yRung
    rw [h3, div_eq_iff (by positivity)]
    linear_combination (-1 : ℝ) * hs
  have hE : Real.exp (Real.arsinh 1) = 1 + Real.sqrt 2 := by
    rw [Real.exp_arsinh]
    norm_num
  have e : -(2 * Real.arsinh 1) = -Real.arsinh 1 + -Real.arsinh 1 := by ring
  rw [dualRung_selfDual, hy, e, Real.exp_add, Real.exp_neg, hE]
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hs)
  rw [hinv]

/-! ### The Frobenius swap at 2, the reflection, and the Euler factors of `Ex`

In `α = z − 1` the fold is `α ↦ 2/α`; with `α = 2^(D/4)` it is the reflection `D ↦ 4 − D`, which carries rung
definiteness (sealed `rungDefinite_reflect`), where the same fold read in `t = √(D − 1)` does not (sealed
`duality_preserving_refutes_rh`).  The term of each prime in the Euler-completed kernel `Ex` is a Poisson kernel
whose values run from the Boltzmann variable of rung `p + 1` to the dual of `√p`; at `p = 2` these are the paper's
two tips `e^{∓2πx₁*} = 3 ∓ 2√2`. -/

open RH.Hammer.WeilCohnElkies

/-- **In the Frobenius coordinate `z = 1 + 2^(D/4)` the fold is the reflection `D ↦ 4 − D`.** -/
theorem fold_frobenius (D : ℝ) :
    (1 + (2:ℝ) ^ (D / 4) + 1) / (1 + (2:ℝ) ^ (D / 4) - 1) = 1 + (2:ℝ) ^ ((4 - D) / 4) := by
  have hpos : 0 < (2:ℝ) ^ (D / 4) := Real.rpow_pos_of_pos (by norm_num) _
  rw [show (4 - D) / 4 = 1 - D / 4 by ring, Real.rpow_sub (by norm_num), Real.rpow_one, add_sub_cancel_left,
    div_eq_iff hpos.ne', add_mul, div_mul_cancel₀ _ hpos.ne']
  ring

/-- **The fold carries rung definiteness in the Frobenius coordinate**: if rung `D'` is the fold of rung `D` in
`z = 1 + 2^(D/4)`, the two rungs are definite together. -/
theorem rungDefinite_of_fold {D D' : ℝ}
    (h : (1 + (2:ℝ) ^ (D / 4) + 1) / (1 + (2:ℝ) ^ (D / 4) - 1) = 1 + (2:ℝ) ^ (D' / 4)) :
    RH.FoldOrbits.RungDefinite D' ↔ RH.FoldOrbits.RungDefinite D := by
  have h2 : (2:ℝ) ^ (D' / 4) = (2:ℝ) ^ ((4 - D) / 4) := by linarith [fold_frobenius D]
  have h3 : D' / 4 = (4 - D) / 4 :=
    le_antisymm ((Real.rpow_le_rpow_left_iff (by norm_num)).mp h2.le)
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mp h2.ge)
  have h4 : D' = 4 - D := by linarith
  rw [h4]
  exact rungDefinite_reflect D

/-- The Poisson kernel at radius `1/t`: `(t² − 1)/(t² − 2t cos θ + 1)`. -/
theorem poissonK_inv {t : ℝ} (ht : 1 < t) (θ : ℝ) :
    poissonK (1 / t) θ = (t ^ 2 - 1) / (t ^ 2 - 2 * t * Real.cos θ + 1) := by
  have ht0 : t ≠ 0 := by linarith
  have hd : 0 < t ^ 2 - 2 * t * Real.cos θ + 1 := by
    nlinarith [Real.cos_le_one θ, sq_nonneg (t - 1)]
  unfold poissonK
  rw [eq_div_iff hd.ne']
  have hden : 1 - 2 * (1 / t) * Real.cos θ + (1 / t) ^ 2 = (t ^ 2 - 2 * t * Real.cos θ + 1) / t ^ 2 := by
    field_simp
  have hnum : 1 - (1 / t) ^ 2 = (t ^ 2 - 1) / t ^ 2 := by
    field_simp
  rw [hden, hnum]
  field_simp
  exact mul_div_cancel_right₀ _
    (by have h : 0 < t * (t - 2 * Real.cos θ) + 1 := by nlinarith [hd]
        exact h.ne')

/-- **The term of a prime in `Ex` runs between the rung's Boltzmann variable and the dual of `√p`**: for `p > 1`,
`y_{p+1} ≤ poissonK(1/√p, θ) ≤ (√p + 1)/(√p − 1)`. -/
theorem poissonK_prime_range {p : ℝ} (hp : 1 < p) (θ : ℝ) :
    yRung (p + 1) ≤ poissonK (1 / Real.sqrt p) θ ∧
      poissonK (1 / Real.sqrt p) θ ≤ (Real.sqrt p + 1) / (Real.sqrt p - 1) := by
  have ht : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hd : 0 < Real.sqrt p ^ 2 - 2 * Real.sqrt p * Real.cos θ + 1 := by
    nlinarith [Real.cos_le_one θ, sq_nonneg (Real.sqrt p - 1)]
  have hc1 := Real.cos_le_one θ
  have hc2 := Real.neg_one_le_cos θ
  rw [poissonK_inv ht]
  unfold yRung
  rw [add_sub_cancel_right]
  constructor
  · rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.sqrt p - 1) (by nlinarith : (0:ℝ) ≤ 2 * Real.sqrt p * (1 + Real.cos θ))]
  · rw [div_le_div_iff₀ hd (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.sqrt p + 1) (by nlinarith : (0:ℝ) ≤ 2 * Real.sqrt p * (1 - Real.cos θ))]

/-- The lower end is attained at `θ = π`: `poissonK(1/√p, π) = y_{p+1}`. -/
theorem poissonK_prime_pi {p : ℝ} (hp : 1 < p) : poissonK (1 / Real.sqrt p) Real.pi = yRung (p + 1) := by
  have ht : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  rw [poissonK_inv ht, Real.cos_pi]
  unfold yRung
  rw [add_sub_cancel_right, div_eq_div_iff (by nlinarith [sq_nonneg (Real.sqrt p + 1)]) (by linarith)]
  ring

/-- The upper end is attained at `θ = 0`: `poissonK(1/√p, 0) = (√p + 1)/(√p − 1)`, the dual of `√p`. -/
theorem poissonK_prime_zero {p : ℝ} (hp : 1 < p) :
    poissonK (1 / Real.sqrt p) 0 = (Real.sqrt p + 1) / (Real.sqrt p - 1) := by
  have ht : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  rw [poissonK_inv ht, Real.cos_zero]
  rw [div_eq_div_iff (by nlinarith [sq_nonneg (Real.sqrt p - 1)]) (by linarith)]
  ring

/-- **The prime 2 in `Ex` is the paper's uniformizing variable**: `poissonK(1/√2, θ) = 1/(3 − 2√2 cos θ)`, the
inverse of `|1 − √2 e^{iθ}|²`. -/
theorem poissonK_two (θ : ℝ) :
    poissonK (1 / Real.sqrt 2) θ = (3 - 2 * Real.sqrt 2 * Real.cos θ)⁻¹ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [poissonK_inv ht, hs, show (2:ℝ) - 1 = 1 by norm_num, one_div,
    show 2 - 2 * Real.sqrt 2 * Real.cos θ + 1 = 3 - 2 * Real.sqrt 2 * Real.cos θ by ring]

/-- **The prime 2 in `Ex` sweeps the gap between the paper's tips**: `|log poissonK(1/√2, θ)| ≤ 2 arcsinh 1 = 2πx₁*`,
with the ends at `θ = 0` and `θ = π`. -/
theorem poissonK_two_gap (θ : ℝ) :
    |Real.log (poissonK (1 / Real.sqrt 2) θ)| ≤ 2 * Real.arsinh 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc1 := Real.cos_le_one θ
  have hc2 := Real.neg_one_le_cos θ
  have hE : Real.exp (Real.arsinh 1) = 1 + Real.sqrt 2 := by
    rw [Real.exp_arsinh]
    norm_num
  have hE2 : Real.exp (2 * Real.arsinh 1) = 3 + 2 * Real.sqrt 2 := by
    rw [show 2 * Real.arsinh 1 = Real.arsinh 1 + Real.arsinh 1 by ring, Real.exp_add, hE]
    linear_combination hs
  have hEm : Real.exp (-(2 * Real.arsinh 1)) = 3 - 2 * Real.sqrt 2 := by
    rw [Real.exp_neg, hE2]
    exact inv_eq_of_mul_eq_one_right (by linear_combination (-4 : ℝ) * hs)
  have hN : 0 < 3 - 2 * Real.sqrt 2 * Real.cos θ := by nlinarith
  rw [poissonK_two, Real.log_inv, abs_neg, abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le hN, hEm]
    nlinarith
  · rw [Real.log_le_iff_le_exp hN, hE2]
    nlinarith

/-! ### Each prime of `Ex` is an inverse Ward factor on the critical line

With the sealed `heckePoly a p s = 1 − a p^{−s} + p p^{−2s}`, `photonPoly p = heckePoly (p + 1) p` and
`ward a p = photonPoly p / heckePoly a p`: at `s = ½ + iτ` the term of the prime `p` in `Ex` is
`1 − poissonK(1/√p, τ log p) = 1/ward 2 p s`. -/

open RH.Thesis

/-- On the critical line `p^{−s} = e^{−iτ log p}/√p`. -/
theorem cpow_crit {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    (p : ℂ) ^ (-(1 / 2 + (τ : ℂ) * Complex.I))
      = Complex.exp (-((τ : ℂ) * (Real.log p : ℂ)) * Complex.I) / (Real.sqrt p : ℂ) := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsq : Real.exp (Real.log p / 2) = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [Complex.ofReal_log hpos.le, Complex.ofReal_natCast]
  rw [Complex.cpow_def_of_ne_zero hp0, hlog,
    show (Real.log p : ℂ) * -(1 / 2 + (τ : ℂ) * Complex.I)
      = -((τ : ℂ) * (Real.log p : ℂ)) * Complex.I + -((Real.log p / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, hsq, div_eq_mul_inv]

/-- The algebra of the Ward form: with `2c = E + E⁻¹`,
`1 − (t² − 1)/(t² − 2tc + 1)` is the ratio of the polynomials `1 − 2T + t²T²` and `1 − (t² + 1)T + t²T²` at `T = E/t`. -/
theorem ward_algebra {t c E : ℂ} (ht : t ≠ 0) (hE : E ≠ 0) (hc : c = (E + E⁻¹) / 2)
    (hd : t ^ 2 - 2 * t * c + 1 ≠ 0) :
    1 - (t ^ 2 - 1) / (t ^ 2 - 2 * t * c + 1)
      = (1 - 2 * (E / t) + t ^ 2 * (E / t) ^ 2) / (1 - (t ^ 2 + 1) * (E / t) + t ^ 2 * (E / t) ^ 2) := by
  have hph : 1 - (t ^ 2 + 1) * (E / t) + t ^ 2 * (E / t) ^ 2 = -(E / t) * (t ^ 2 - 2 * t * c + 1) := by
    rw [hc]; field_simp; ring
  have hB : 1 - 2 * (E / t) + t ^ 2 * (E / t) ^ 2 = -(E / t) * (2 - 2 * t * c) := by
    rw [hc]; field_simp; ring
  have hET : -(E / t) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hE ht)
  rw [hph, hB, mul_div_mul_left _ _ hET, eq_div_iff hd, sub_mul, one_mul, div_mul_cancel₀ _ hd]
  ring

/-- **The term of a prime in `Ex` is the inverse Ward factor of eigenvalue 2 on the critical line**:
`1 − poissonK(1/√p, τ log p) = 1/ward 2 p (½ + iτ)`. -/
theorem euler_term_ward {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    ((1 - poissonK (1 / Real.sqrt p) (τ * Real.log p) : ℝ) : ℂ)
      = (RH.PhotonRenorm.ward 2 p (1 / 2 + (τ : ℂ) * Complex.I))⁻¹ := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have ht : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have ht0 : ((Real.sqrt p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ht2 : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, Complex.ofReal_natCast]
  have hE0 : Complex.exp (-((τ : ℂ) * (Real.log p : ℂ)) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hEinv : (Complex.exp (-((τ : ℂ) * (Real.log p : ℂ)) * Complex.I))⁻¹
      = Complex.exp ((τ : ℂ) * (Real.log p : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hcos : Complex.cos ((τ : ℂ) * (Real.log p : ℂ))
      = (Complex.exp (-((τ : ℂ) * (Real.log p : ℂ)) * Complex.I)
          + (Complex.exp (-((τ : ℂ) * (Real.log p : ℂ)) * Complex.I))⁻¹) / 2 := by
    rw [hEinv, Complex.cos]
    ring
  have hd : 0 < Real.sqrt p ^ 2 - 2 * Real.sqrt p * Real.cos (τ * Real.log p) + 1 := by
    nlinarith [Real.cos_le_one (τ * Real.log p), sq_nonneg (Real.sqrt p - 1)]
  have hdC : ((Real.sqrt p : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt p : ℝ) : ℂ) * Complex.cos ((τ : ℂ) * (Real.log p : ℂ)) + 1 ≠ 0 := by
    have h := Complex.ofReal_ne_zero.mpr hd.ne'
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos] at h
    exact h
  rw [RH.PhotonRenorm.ward, inv_div]
  unfold RH.PhotonRenorm.photonPoly RH.PhotonRenorm.heckePoly
  rw [cpow_crit hp, poissonK_inv ht]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_natCast]
  rw [← ht2]
  exact ward_algebra ht0 hE0 hcos hdC

/-- **`Ex` in Ward form**: the Euler-completed kernel is the archimedean kernel plus, for each prime of the level,
`log p` times the real part of the inverse Ward factor of eigenvalue 2 on the critical line. -/
theorem Ex_eq_ward (x τ : ℝ) :
    Ex x τ = archKernel τ + ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      Real.log p * ((RH.PhotonRenorm.ward 2 p (1 / 2 + (τ : ℂ) * Complex.I))⁻¹).re := by
  unfold Ex
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← euler_term_ward (Finset.mem_filter.mp hp).2.two_le τ, Complex.ofReal_re]

end RH.Bootstrap.Duality

/-! ## Part 7 — every Euler factor of `Ex` is a Kerr black hole; the spectral curve is the duality

The sealed `RH.KerrComplexTime` makes rung `D` a Kerr black hole with `M = D/4`, `a = √(D − 1)/2`, horizons `r₋ = ½`,
`r₊ = (D − 1)/2`.  The Poisson kernel at radius `a/r₊` of any Kerr black hole is `√(M² − a²)/(M − a cos θ)`; at rung
`p + 1` the radius is `1/√p`, so the term of the prime `p` in the certificate kernel is
`(r₋ − a cos θ)/(M − a cos θ)`.  The paper's spectral curve `cosh 2πp + cosh 2πb = 2` is the sealed relation
`sinh τ · sinh τ* = 1` of `kw_duality`. -/

namespace RH.Bootstrap.Kerr

open RH.Hammer.WeilCohnElkies RH.Thesis RH.HawkingPage

/-- **The Poisson kernel of a Kerr black hole**: at radius `a/r₊`, `poissonK = √(M² − a²)/(M − a cos θ)`. -/
theorem kerr_poisson {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    poissonK (a / RH.KerrComplexTime.rp M a) θ = RH.KerrComplexTime.D M a / (M - a * Real.cos θ) := by
  have hR : 0 < RH.KerrComplexTime.rp M a :=
    lt_trans (RH.KerrComplexTime.rm_pos h ha) (RH.KerrComplexTime.rp_gt_rm h ha)
  have h1 := RH.KerrComplexTime.rp_sq_add h.le ha.le
  have hD : RH.KerrComplexTime.D M a = RH.KerrComplexTime.rp M a - M := by
    unfold RH.KerrComplexTime.rp; ring
  have hc := Real.cos_le_one θ
  have hden : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  generalize RH.KerrComplexTime.rp M a = R at *
  have hd1 : 0 < R ^ 2 - 2 * a * R * Real.cos θ + a ^ 2 := by nlinarith [mul_pos hR hden]
  have e : poissonK (a / R) θ = (R ^ 2 - a ^ 2) / (R ^ 2 - 2 * a * R * Real.cos θ + a ^ 2) := by
    unfold poissonK
    have hnum : 1 - (a / R) ^ 2 = (R ^ 2 - a ^ 2) / R ^ 2 := by field_simp
    have hdn : 1 - 2 * (a / R) * Real.cos θ + (a / R) ^ 2 = (R ^ 2 - 2 * a * R * Real.cos θ + a ^ 2) / R ^ 2 := by
      field_simp
    rw [hnum, hdn, div_div_div_cancel_right₀ (pow_ne_zero 2 hR.ne')]
  rw [e, hD, div_eq_div_iff hd1.ne' hden.ne']
  linear_combination (-(R - a * Real.cos θ)) * h1

/-- **One minus the Poisson kernel of a Kerr black hole**: `(r₋ − a cos θ)/(M − a cos θ)`. -/
theorem kerr_one_sub_poisson {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    1 - poissonK (a / RH.KerrComplexTime.rp M a) θ
      = (RH.KerrComplexTime.rm M a - a * Real.cos θ) / (M - a * Real.cos θ) := by
  have hc := Real.cos_le_one θ
  have hden : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  rw [kerr_poisson h ha, eq_div_iff hden.ne', sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
  unfold RH.KerrComplexTime.rm
  ring

/-- **The term is negative exactly inside the inner horizon's circle**: `1 − poissonK < 0 ↔ r₋ < a cos θ`. -/
theorem kerr_term_neg_iff {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    1 - poissonK (a / RH.KerrComplexTime.rp M a) θ < 0 ↔ RH.KerrComplexTime.rm M a < a * Real.cos θ := by
  have hc := Real.cos_le_one θ
  have hden : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  rw [kerr_one_sub_poisson h ha, div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro h1
    exact Or.inr ⟨by linarith, hden⟩

/-- **The Poisson kernel in surface gravity and angular velocity**: `poissonK = κ₊/(1/(2r₊) − Ω₊ cos θ)`, where
`1/(2r₊)` is the modulus of the complex surface gravity `κ₊ + iΩ₊` (sealed `kappa_sq_add_omega_sq`). -/
theorem kerr_poisson_kappa {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    poissonK (a / RH.KerrComplexTime.rp M a) θ
      = RH.KerrComplexTime.kp M a
          / (1 / (2 * RH.KerrComplexTime.rp M a) - RH.KerrComplexTime.omp M a * Real.cos θ) := by
  have hR : 0 < RH.KerrComplexTime.rp M a :=
    lt_trans (RH.KerrComplexTime.rm_pos h ha) (RH.KerrComplexTime.rp_gt_rm h ha)
  have hM : 0 < M := lt_trans ha h
  have h1 := RH.KerrComplexTime.rp_sq_add h.le ha.le
  have hc := Real.cos_le_one θ
  have hden : 0 < M - a * Real.cos θ := by nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  have hk : RH.KerrComplexTime.kp M a = RH.KerrComplexTime.D M a / (2 * M * RH.KerrComplexTime.rp M a) := by
    unfold RH.KerrComplexTime.kp
    rw [h1]
    unfold RH.KerrComplexTime.rp RH.KerrComplexTime.rm
    have : 0 < M + RH.KerrComplexTime.D M a := hR
    field_simp
    ring
  have ho : RH.KerrComplexTime.omp M a = a / (2 * M * RH.KerrComplexTime.rp M a) := by
    unfold RH.KerrComplexTime.omp
    rw [h1]
  rw [kerr_poisson h ha, hk, ho]
  have e : 1 / (2 * RH.KerrComplexTime.rp M a) - a / (2 * M * RH.KerrComplexTime.rp M a) * Real.cos θ
      = (M - a * Real.cos θ) / (2 * M * RH.KerrComplexTime.rp M a) := by
    field_simp
  rw [e, div_div_div_cancel_right₀ (by positivity)]

/-- The Kerr black hole of rung `p + 1`: `M = (p + 1)/4`, `a = √p/2`, with `√(M² − a²) = (p − 1)/4`. -/
theorem rung_D {p : ℝ} (hp : 1 < p) :
    RH.KerrComplexTime.D ((p + 1) / 4) (Real.sqrt p / 2) = (p - 1) / 4 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  unfold RH.KerrComplexTime.D
  rw [show ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 = ((p - 1) / 4) ^ 2 by
    simp only [div_pow, hs]; ring]
  exact Real.sqrt_sq (by linarith)

/-- Its horizons: `r₊ = p/2`, `r₋ = ½`. -/
theorem rung_horizons {p : ℝ} (hp : 1 < p) :
    RH.KerrComplexTime.rp ((p + 1) / 4) (Real.sqrt p / 2) = p / 2 ∧
      RH.KerrComplexTime.rm ((p + 1) / 4) (Real.sqrt p / 2) = 1 / 2 := by
  unfold RH.KerrComplexTime.rp RH.KerrComplexTime.rm
  rw [rung_D hp]
  constructor <;> ring

/-- The rung is below extremality: `a < M`, that is `2√p < p + 1`. -/
theorem rung_subextremal {p : ℝ} (hp : 1 < p) : Real.sqrt p / 2 < (p + 1) / 4 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h1 : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  nlinarith [sq_nonneg (Real.sqrt p - 1), mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]

/-- **The term of a prime in `Ex` is the Kerr black hole of rung `p + 1`**:
`1 − poissonK(1/√p, θ) = (r₋ − a cos θ)/(M − a cos θ)` with `M = (p + 1)/4`, `a = √p/2`. -/
theorem euler_term_kerr {p : ℝ} (hp : 1 < p) (θ : ℝ) :
    1 - poissonK (1 / Real.sqrt p) θ
      = (RH.KerrComplexTime.rm ((p + 1) / 4) (Real.sqrt p / 2) - Real.sqrt p / 2 * Real.cos θ)
          / ((p + 1) / 4 - Real.sqrt p / 2 * Real.cos θ) := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hr : Real.sqrt p / 2 / RH.KerrComplexTime.rp ((p + 1) / 4) (Real.sqrt p / 2) = 1 / Real.sqrt p := by
    rw [(rung_horizons hp).1, div_div_div_cancel_right₀ (by norm_num), div_eq_div_iff (by linarith) hpos.ne']
    linarith [hs]
  rw [← hr]
  exact kerr_one_sub_poisson (rung_subextremal hp) (by linarith) θ

/-- **In the eigenvalue `2√p cos θ`**: the term is `(2 − e)/(p + 1 − e)`: zero at the eigenvalue `2 = 4r₋`, a pole at
the photon's `p + 1 = 4M`, and `e` runs over `|e| ≤ 2√p = 4a`. -/
theorem euler_term_eigen {p : ℝ} (hp : 1 < p) (θ : ℝ) :
    1 - poissonK (1 / Real.sqrt p) θ
      = (2 - 2 * Real.sqrt p * Real.cos θ) / (p + 1 - 2 * Real.sqrt p * Real.cos θ) := by
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hc := Real.cos_le_one θ
  have hsub := rung_subextremal hp
  have hden : 0 < (p + 1) / 4 - Real.sqrt p / 2 * Real.cos θ := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0:ℝ) ≤ Real.sqrt p / 2)]
  rw [euler_term_kerr hp, (rung_horizons hp).2, div_eq_div_iff hden.ne' (by linarith)]
  ring

/-- **`Ex` in Kerr form**: the Euler-completed kernel is the archimedean kernel plus, for each prime of the level,
`log p · (r₋ − a cos θ)/(M − a cos θ)` at `θ = τ log p`, for the Kerr black hole of rung `p + 1`. -/
theorem Ex_eq_kerr (x τ : ℝ) :
    Ex x τ = archKernel τ + ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      Real.log p * ((RH.KerrComplexTime.rm (((p : ℝ) + 1) / 4) (Real.sqrt p / 2)
          - Real.sqrt p / 2 * Real.cos (τ * Real.log p))
        / (((p : ℝ) + 1) / 4 - Real.sqrt p / 2 * Real.cos (τ * Real.log p))) := by
  unfold Ex
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : (1:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  rw [euler_term_kerr hp1]

/-- **The prime 2 changes sign at the BTZ threshold**: `poissonK(1/√2, π/4) = 1`, the paper's `b = 0`
(`α = 1 + i`, the prime above 2). -/
theorem poissonK_two_btz : poissonK (1 / Real.sqrt 2) (Real.pi / 4) = 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [RH.Bootstrap.Duality.poissonK_two, Real.cos_pi_div_four,
    show 3 - 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 by linear_combination (-1 : ℝ) * hs]
  norm_num

/-- **The paper's spectral curve is the record's duality.** For `t > 1` with dual `t* = (t + 1)/(t − 1)`, put
`u = e^{2πb} = (t − 1)/(t(t + 1)) = 1/(t t*)` and `v = e^{2πp} = −(t + 1)/(t(t − 1)) = −t*/t`.  Then
`(u + 1/u)/2 + (v + 1/v)/2 = 2 · sinh τ · sinh τ*`, which is `2` by the sealed `kw_duality`: the curve (4.13),
`cosh 2πp + cosh 2πb = 2`. -/
theorem spectral_curve_kw (t : ℝ) (ht : 1 < t) :
    ((t - 1) / (t * (t + 1)) + ((t - 1) / (t * (t + 1)))⁻¹) / 2
        + (-((t + 1) / (t * (t - 1))) + (-((t + 1) / (t * (t - 1))))⁻¹) / 2 = 2 := by
  have a1 : t - 1 ≠ 0 := by linarith
  have a2 : t + 1 ≠ 0 := by linarith
  have a3 : t ≠ 0 := by linarith
  have hkw := (kw_duality t ht).2.2
  have e : ((t - 1) / (t * (t + 1)) + ((t - 1) / (t * (t + 1)))⁻¹) / 2
        + (-((t + 1) / (t * (t - 1))) + (-((t + 1) / (t * (t - 1))))⁻¹) / 2
      = 2 * ((t - t⁻¹) / 2 * (((t + 1) / (t - 1) - ((t + 1) / (t - 1))⁻¹) / 2)) := by
    rw [inv_div, inv_neg, inv_div, inv_div]
    field_simp
    ring
  rw [e, hkw]
  norm_num

/-! ### The door: every zero in the gap between the slits

The sealed `RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound` at `ℓ = 2`, in the paper's coordinate: at a point `ρ`
the uniformizing variable of the place 2 is `e^{−2πb} = 3 − (2^ρ + 2^{1−ρ})`; the gap between the tips is
`e^{−2πx₁*} ≤ e^{−2πb} ≤ e^{2πx₁*}` on the real axis, `2πx₁* = 2 arcsinh 1`. -/

/-- `e^{2 arcsinh 1} = 3 + 2√2` and `e^{−2 arcsinh 1} = 3 − 2√2`. -/
theorem exp_two_arsinh :
    Real.exp (2 * Real.arsinh 1) = 3 + 2 * Real.sqrt 2 ∧
      Real.exp (-(2 * Real.arsinh 1)) = 3 - 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hE : Real.exp (Real.arsinh 1) = 1 + Real.sqrt 2 := by
    rw [Real.exp_arsinh]
    norm_num
  have hE2 : Real.exp (2 * Real.arsinh 1) = 3 + 2 * Real.sqrt 2 := by
    rw [show 2 * Real.arsinh 1 = Real.arsinh 1 + Real.arsinh 1 by ring, Real.exp_add, hE]
    linear_combination hs
  refine ⟨hE2, ?_⟩
  rw [Real.exp_neg, hE2]
  exact inv_eq_of_mul_eq_one_right (by linear_combination (-4 : ℝ) * hs)

/-- The paper's uniformizing variable of the place 2 at a point `ρ`: `e^{−2πb} = 3 − (2^ρ + 2^{1−ρ})`, the
Hawking–Page temperature minus the Hecke value at 2. -/
noncomputable def slitVar (ρ : ℂ) : ℂ := 3 - (((2:ℝ) : ℂ) ^ ρ + ((2:ℝ) : ℂ) ^ (1 - ρ))

/-- **Every zero in the gap gives RH.** If at every nontrivial zero `ρ` of `ζ` the variable `e^{−2πb}` of the place 2
is real and lies between `e^{−2πx₁*}` and `e^{2πx₁*}` (the zero sits on the real axis of the strip between the two
tips, not on a slit), then the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_zeros_in_gap
    (h : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → (slitVar ρ).im = 0 ∧
      Real.exp (-(2 * Real.arsinh 1)) ≤ (slitVar ρ).re ∧ (slitVar ρ).re ≤ Real.exp (2 * Real.arsinh 1)) :
    _root_.RiemannHypothesis := by
  refine RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound fun ρ hρ => ⟨2, by norm_num, ?_, ?_⟩
  · obtain ⟨him, _, _⟩ := h ρ hρ
    have e : ((2:ℝ) : ℂ) ^ ρ + ((2:ℝ) : ℂ) ^ (1 - ρ) = 3 - slitVar ρ := by unfold slitVar; ring
    rw [e, Complex.sub_im, him]
    norm_num
  · obtain ⟨_, hlo, hhi⟩ := h ρ hρ
    rw [exp_two_arsinh.2] at hlo
    rw [exp_two_arsinh.1] at hhi
    have e : ((2:ℝ) : ℂ) ^ ρ + ((2:ℝ) : ℂ) ^ (1 - ρ) = 3 - slitVar ρ := by unfold slitVar; ring
    have e3 : (3 : ℂ).re = 3 := by norm_num
    rw [e, Complex.sub_re, e3, abs_le]
    constructor <;> linarith

/-- **RH iff every zero is in the gap between the slits.** -/
theorem rh_iff_zeros_in_gap :
    _root_.RiemannHypothesis ↔ ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → (slitVar ρ).im = 0 ∧
      Real.exp (-(2 * Real.arsinh 1)) ≤ (slitVar ρ).re ∧ (slitVar ρ).re ≤ Real.exp (2 * Real.arsinh 1) := by
  refine ⟨fun hRH ρ hρ => ?_, riemannHypothesis_of_zeros_in_gap⟩
  have hre := RH.Counting.D.rh_iff_strip.mp hRH ρ hρ
  have hω := (RH.KerrModeMap.omega_real_iff ρ).mpr hre
  have hcos := RH.KerrModeMap.hecke_eq_cos (ℓ := 2) (by norm_num) ρ
  have hωr : RH.KerrModeMap.omega ρ = (((RH.KerrModeMap.omega ρ).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hω]
  have e : slitVar ρ
      = ((3 - 2 * Real.sqrt 2 * Real.cos ((RH.KerrModeMap.omega ρ).re * Real.log 2) : ℝ) : ℂ) := by
    unfold slitVar
    rw [hcos, hωr, ← Complex.ofReal_mul, ← Complex.ofReal_cos]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_re]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc1 := Real.cos_le_one ((RH.KerrModeMap.omega ρ).re * Real.log 2)
  have hc2 := Real.neg_one_le_cos ((RH.KerrModeMap.omega ρ).re * Real.log 2)
  rw [e, exp_two_arsinh.1, exp_two_arsinh.2]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re]; nlinarith
  · rw [Complex.ofReal_re]; nlinarith

/-! ### Where a certificate has to act, and the door at every prime -/

/-- **`Ex` is negative only inside some prime's inner horizon.** If the archimedean kernel is nonnegative at `τ` and
`Ex x τ < 0`, then some prime `p ≤ x` has `1/√p < cos(τ log p)`, that is `r₋ < a cos θ` for the Kerr black hole of rung
`p + 1` (`kerr_term_neg_iff`).  A far part of a certificate at level `x` is needed only at such frequencies. -/
theorem Ex_neg_inside_horizon {x τ : ℝ} (harch : 0 ≤ archKernel τ) (hneg : Ex x τ < 0) :
    ∃ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, 1 / Real.sqrt p < Real.cos (τ * Real.log p) := by
  by_contra hno
  have hsum : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
      Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p)) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp1 : (1:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
    have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
    have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
    have hc : Real.cos (τ * Real.log p) ≤ 1 / Real.sqrt p := not_lt.mp fun h => hno ⟨p, hp, h⟩
    have hc' : Real.sqrt p * Real.cos (τ * Real.log p) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hc hpos.le
      rwa [mul_one_div_cancel hpos.ne'] at this
    have hc1 := Real.cos_le_one (τ * Real.log p)
    rw [euler_term_eigen hp1]
    refine mul_nonneg (Real.log_nonneg hp1.le) (div_nonneg (by linarith) ?_)
    nlinarith [sq_nonneg (Real.sqrt p - 1), mul_le_mul_of_nonneg_left hc1 hpos.le]
  unfold Ex at hneg
  linarith

/-- **The door at any prime, in Kerr variables.** If at every nontrivial zero `ρ` there is some `ℓ > 1` at which
`ℓ + 1 − (ℓ^ρ + ℓ^{1−ρ})` (four times `M − a cos θ` for the Kerr black hole of rung `ℓ + 1`) is real and lies between
`(√ℓ − 1)² = 4(M − a)` and `(√ℓ + 1)² = 4(M + a)`, the Riemann hypothesis holds. -/
theorem riemannHypothesis_of_zeros_in_kerr_range
    (h : ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ → ∃ ℓ : ℝ, 1 < ℓ ∧
      (((ℓ : ℂ) + 1) - ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ))).im = 0 ∧
      (Real.sqrt ℓ - 1) ^ 2 ≤ (((ℓ : ℂ) + 1) - ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ))).re ∧
      (((ℓ : ℂ) + 1) - ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ))).re ≤ (Real.sqrt ℓ + 1) ^ 2) :
    _root_.RiemannHypothesis := by
  refine RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound fun ρ hρ => ?_
  obtain ⟨ℓ, hℓ, him, hlo, hhi⟩ := h ρ hρ
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have e1 : (((ℓ : ℂ) + 1) - ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ))).im
      = -((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ)).im := by
    rw [Complex.sub_im]; simp
  have e2 : (((ℓ : ℂ) + 1) - ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ))).re
      = ℓ + 1 - ((ℓ : ℂ) ^ ρ + (ℓ : ℂ) ^ (1 - ρ)).re := by
    rw [Complex.sub_re]; simp
  rw [e1] at him
  rw [e2] at hlo hhi
  refine ⟨ℓ, hℓ, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith

end RH.Bootstrap.Kerr

/-! ## Part 8 — the held certificates applied: one step at a time, from level 3

The record holds photon-free positivity on the whole band `(1, 7/2]` (sealed `pfLevel_of_le_seven_halves`) and the
step `PFLevel n → PFLevel (n + 1)` is what is open from `n = 3` (sealed `widen_core_iff`).  Here the critical-pair
certificates are one more way to take a step: at a step `n` where `PFLevel n` holds, either the next level is had by
any other means, or the step's critical pairs carry approximate far completions.  With the band certificate a
critical pair of any step `n ≥ 3` has `y* ≥ 7/2`. -/

namespace RH.Bootstrap.NullWire

open MeasureTheory Set Filter Topology RH.Thesis RH.Hammer.WeilCohnElkies RH.Connections.NullWindow

/-- **One step from approximate lifts at its critical pairs.** For `n ≥ 2` with `PFLevel n`: if every critical level
`y* ∈ [n, n + 1]` of the fixed form `W_n` carries an approximate lift, then `PFLevel (n + 1)`. -/
theorem pfLevel_succ_of_critical_approxLifts {n : ℕ} (hn : 2 ≤ n) (hPF : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (H : ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
      (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (ApproxLift (n : ℝ) ystar)) :
    RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
  refine (RH.Stitch.TransferStep.widen_core_iff hn).mp fun g hg hgM => ?_
  by_contra hneg
  obtain ⟨ystar, h1, h2, h3, h4, gs, hnull, f, hf, hlim, hW⟩ :=
    null_vector_of_failure_vendored hn hPF hg hgM (not_le.mp hneg)
  obtain ⟨S⟩ := H ystar h1 h2 (h3 ystar h1 le_rfl) h4
  have hy : 1 < ystar := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact no_null_of_approxLift hy S hnull.1 hnull.2.2.1 hnull.2.2.2.1 hf hlim hW

/-- **With the band certificate, a critical pair of a step `n ≥ 3` has `y* ≥ 7/2`.** -/
theorem critical_ge_seven_halves {n : ℕ} (hn : 3 ≤ n) {ystar : ℝ} (hle : (n : ℝ) ≤ ystar)
    (hneg : ∀ y : ℝ, ystar < y → ¬ PosAt n y) : 7 / 2 ≤ ystar := by
  by_contra hlt
  have hlt' : ystar < 7 / 2 := not_le.mp hlt
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (n:ℝ) < 4 := by linarith
  have hn4' : n < 4 := by exact_mod_cast hn4
  have hn_eq : n = 3 := by omega
  subst hn_eq
  refine hneg (7 / 2) hlt' fun g hg hgM => ?_
  have hfl : ⌊(7 / 2 : ℝ)⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    constructor <;> norm_num
  rw [weilForm_eq_of_floor hfl g]
  exact RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves (by norm_num) le_rfl g hg hgM

/-- **The door, one step at a time.** Suppose that for every `n ≥ 3` with `PFLevel n` either `PFLevel (n + 1)` holds
(by any of the record's step certificates), or every critical level `y* ∈ [n, n + 1]` of `W_n`, necessarily
`y* ≥ 7/2`, carries approximate far completions.  Then the Riemann hypothesis holds.  The levels up to `7/2` are the
sealed band certificate. -/
theorem riemannHypothesis_of_steps_or_critical
    (H : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) ∨
      (∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → 7 / 2 ≤ ystar → PosAt n ystar →
        (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (ApproxFar ystar))) :
    _root_.RiemannHypothesis := by
  have all : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h := RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves (y := 3) (by norm_num) (by norm_num)
      exact_mod_cast h
    | succ n hn ih =>
      have hn2 : 2 ≤ n := by omega
      have hstep : RH.Thesis.Transfer.PFLevel ((n : ℝ) + 1) := by
        rcases H n hn ih with h | h
        · exact h
        · refine pfLevel_succ_of_critical_approxLifts hn2 ih fun ystar hle hle' hpos hneg => ?_
          obtain ⟨C⟩ := h ystar hle hle' (critical_ge_seven_halves hn hle hneg) hpos hneg
          have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
          have hy : 1 < ystar := by linarith
          have hW : ∀ g : ℝ → ℝ, IsWindow ystar g → weilForm (n : ℝ) g = weilForm ystar g := by
            intro g hg
            rcases lt_or_eq_of_le hle' with hlt | heq
            · exact weilForm_eq_of_floor ((Nat.floor_eq_iff (by linarith)).mpr ⟨hle, hlt⟩) g
            · subst heq
              exact (RH.Stitch.TransferStep.weilForm_succ_eq hn2 hg).symm
          exact ⟨ApproxLift.ofFar hy C hW⟩
      exact_mod_cast hstep
  exact RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn => all n (by omega)

/-- **The same door with the record's photon certificates as the other option**: at each step `n ≥ 3` with
`PFLevel n`, either a photon certificate `WeilMagicP (n + 1)` at the next level, or approximate far completions at the
step's critical pairs (`y* ≥ 7/2`). -/
theorem riemannHypothesis_of_magicP_or_critical
    (H : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      Nonempty (WeilMagicP ((n : ℝ) + 1)) ∨
      (∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → 7 / 2 ≤ ystar → PosAt n ystar →
        (∀ y : ℝ, ystar < y → ¬ PosAt n y) → Nonempty (ApproxFar ystar))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_steps_or_critical fun n hn hPF => ?_
  rcases H n hn hPF with ⟨⟨C⟩⟩ | h
  · have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact Or.inl (pfLevel_of_magicP (by linarith) C)
  · exact Or.inr h

end RH.Bootstrap.NullWire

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
#print axioms RH.Bootstrap.NullWire.memLp_pull
#print axioms RH.Bootstrap.NullWire.differentiable_expT
#print axioms RH.Bootstrap.NullWire.expT_eq
#print axioms RH.Bootstrap.NullWire.cos_link
#print axioms RH.Bootstrap.NullWire.cosTransform_eq_zero_of_ae_ray
#print axioms RH.Bootstrap.NullWire.tendsto_integral_sq_of_l2
#print axioms RH.Bootstrap.NullWire.limit_slack
#print axioms RH.Bootstrap.NullWire.no_null_of_approxLift
#print axioms RH.Bootstrap.NullWire.no_null_of_lift
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_approxLifts
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_lifts
#print axioms RH.Bootstrap.NullWire.Ex_ge
#print axioms RH.Bootstrap.NullWire.exists_margin
#print axioms RH.Bootstrap.NullWire.weilForm_eq_of_floor
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_far_at_critical
#print axioms RH.Bootstrap.NullWire.continuous_farPart
#print axioms RH.Bootstrap.NullWire.farPart_ge
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_magicP_at_critical
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_approx_far_at_critical
#print axioms RH.Bootstrap.Duality.unif_eq_yRung_mul
#print axioms RH.Bootstrap.Duality.sqrt_three_add
#print axioms RH.Bootstrap.Duality.dualRung_selfDual
#print axioms RH.Bootstrap.Duality.sinh_selfDual
#print axioms RH.Bootstrap.Duality.yRung_selfDual_sq
#print axioms RH.Bootstrap.Duality.fold_frobenius
#print axioms RH.Bootstrap.Duality.rungDefinite_of_fold
#print axioms RH.Bootstrap.Duality.poissonK_inv
#print axioms RH.Bootstrap.Duality.poissonK_prime_range
#print axioms RH.Bootstrap.Duality.poissonK_prime_pi
#print axioms RH.Bootstrap.Duality.poissonK_prime_zero
#print axioms RH.Bootstrap.Duality.poissonK_two
#print axioms RH.Bootstrap.Duality.poissonK_two_gap
#print axioms RH.Bootstrap.Duality.cpow_crit
#print axioms RH.Bootstrap.Duality.ward_algebra
#print axioms RH.Bootstrap.Duality.euler_term_ward
#print axioms RH.Bootstrap.Duality.Ex_eq_ward
#print axioms RH.Bootstrap.Kerr.kerr_poisson
#print axioms RH.Bootstrap.Kerr.kerr_one_sub_poisson
#print axioms RH.Bootstrap.Kerr.kerr_term_neg_iff
#print axioms RH.Bootstrap.Kerr.kerr_poisson_kappa
#print axioms RH.Bootstrap.Kerr.rung_D
#print axioms RH.Bootstrap.Kerr.rung_horizons
#print axioms RH.Bootstrap.Kerr.rung_subextremal
#print axioms RH.Bootstrap.Kerr.euler_term_kerr
#print axioms RH.Bootstrap.Kerr.euler_term_eigen
#print axioms RH.Bootstrap.Kerr.Ex_eq_kerr
#print axioms RH.Bootstrap.Kerr.poissonK_two_btz
#print axioms RH.Bootstrap.Kerr.spectral_curve_kw
#print axioms RH.Bootstrap.Kerr.exp_two_arsinh
#print axioms RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_gap
#print axioms RH.Bootstrap.Kerr.rh_iff_zeros_in_gap
#print axioms RH.Bootstrap.Kerr.Ex_neg_inside_horizon
#print axioms RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_kerr_range
#print axioms RH.Bootstrap.NullWire.pfLevel_succ_of_critical_approxLifts
#print axioms RH.Bootstrap.NullWire.critical_ge_seven_halves
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_steps_or_critical
#print axioms RH.Bootstrap.NullWire.riemannHypothesis_of_magicP_or_critical
