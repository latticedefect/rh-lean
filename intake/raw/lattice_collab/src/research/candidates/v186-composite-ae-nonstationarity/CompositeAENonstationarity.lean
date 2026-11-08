import CompositeSphereSublevel
import CompositePhaseRegularity

/-! Original-sphere nullness of the actual off-profile composite cross-gradient,
and its almost-everywhere nonzero ambient phase differential. Profile positivity
for all triples is existing measure-preserving transport. No manifold derivative
or oscillatory estimate is asserted. -/
noncomputable section
namespace DesertOctavian.V186
open MeasureTheory Filter Set
open scoped Topology

theorem measurableSet_compositeCrossGradient_zero (b i j : VecR) :
    MeasurableSet {y : ClockSphere | V181.compositeCrossGradientVector b i j y.val = 0} :=
  (isClosed_eq ((V184.continuous_compositeCrossGradientVector b i j).comp
    continuous_subtype_val) continuous_const).measurableSet

/-- The exact positive-exponent limit retains the fixed V184 shell factors. -/
theorem composite_sublevel_bound_tendsto_zero (K : ℝ) (n m : ℕ) :
    Tendsto (fun ε : ℝ => K * ((m:ℝ)^8 * (n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hexp : 0 < (1 / 3840 : ℝ) := by norm_num
  have hcont : Continuous (fun ε : ℝ =>
      K * ((m:ℝ)^8 * (n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ)) :=
    continuous_const.mul ((Real.continuous_rpow_const hexp.le).comp
      (continuous_const.mul continuous_id))
  have h := (hcont.tendsto 0).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  simpa only [mul_zero, Real.zero_rpow hexp.ne'] using h

/-- Nullness is for actual positive shells outside the independent whole-sphere
profile relation; it follows from the bound for every positive epsilon. -/
theorem actual_compositeCrossGradient_zero_measure (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    sphereMeasure {y : ClockSphere | V181.compositeCrossGradientVector
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val = 0} = 0 := by
  let Z : Set ClockSphere := {y | V181.compositeCrossGradientVector
    (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val = 0}
  have hfinite : sphereMeasure Z ≠ ⊤ := measure_ne_top _ _
  obtain ⟨K, _, hK⟩ := V184.actual_composite_sphere_small_gradient
  have hbound : ∀ ε : ℝ, 0 < ε →
      sphereMeasure.real Z ≤ K * ((m:ℝ)^8 * (n:ℝ)^8 * ε) ^ (1 / 3840 : ℝ) := by
    intro ε hε
    have hsub : Z ⊆ {y : ClockSphere | ‖V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val‖ ≤ ε} := by
      intro y hy
      change V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val = 0 at hy
      simpa only [mem_setOf_eq, hy, norm_zero] using hε.le
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hK n hn m hm b i j h ε hε)
  have hle : sphereMeasure.real Z ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      (composite_sublevel_bound_tendsto_zero K n m)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hbound ε hε
  exact (measureReal_eq_zero_iff hfinite).mp (le_antisymm hle (measureReal_nonneg))

theorem actual_compositeCrossGradient_ae_ne_zero (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    ∀ᵐ y : ClockSphere ∂sphereMeasure, V181.compositeCrossGradientVector
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val ≠ 0 := by
  rw [ae_iff]
  simpa only [not_ne_iff] using actual_compositeCrossGradient_zero_measure n hn m hm b i j h

theorem shellMap_symm_measurePreserving (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    MeasurePreserving (V158.shellMap m hm b).symm sphereMeasure sphereMeasure := by
  rw [← V158.shellMap_inverse]
  exact V177.shellMap_measurePreserving m hm (shellConjEquiv m b)

theorem unitISphere_measurePreserving :
    MeasurePreserving unitISphere sphereMeasure sphereMeasure :=
  sphereRotation_measurePreserving _

theorem outerMap_measurePreserving (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    MeasurePreserving (V158.outerMap m hm b) sphereMeasure sphereMeasure := by
  have hfun : (V158.outerMap m hm b : ClockSphere → ClockSphere) =
      (V158.shellMap m hm b) ∘ unitISphere ∘ (V158.shellMap m hm b).symm :=
    funext (fun y => V158.outerMap_apply m hm b y)
  rw [hfun]
  exact (V177.shellMap_measurePreserving m hm b).comp
    (unitISphere_measurePreserving.comp (shellMap_symm_measurePreserving m hm b))

theorem returnMap_measurePreserving (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n) :
    MeasurePreserving (V158.returnMap n hn i j) sphereMeasure sphereMeasure := by
  exact (V177.shellMap_measurePreserving n hn j).comp
    (V177.shellMap_measurePreserving n hn i)

/-- Literal R_j after R_i after R_b after H after R_b inverse preserves the
original sphere measure. This is transport of existing rotation suppliers. -/
theorem compositeMap_measurePreserving (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    MeasurePreserving (fun y => V158.returnMap n hn i j (V158.outerMap m hm b y))
      sphereMeasure sphereMeasure :=
  (returnMap_measurePreserving n hn i j).comp (outerMap_measurePreserving m hm b)

/-- Existing AE positivity, transported for every actual triple without nonmatch. -/
theorem compositeProfiles_ae_pos (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    ∀ᵐ y : ClockSphere ∂sphereMeasure,
      0 < sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ∧
        0 < sphereFieldNorm y := by
  exact ((compositeMap_measurePreserving n hn m hm b i j).quasiMeasurePreserving.ae
    sphereFieldNorm_ae_pos).and sphereFieldNorm_ae_pos

/-- The exact real Euclidean vector representing V181's ambient differential. -/
def actualCompositePhaseVector (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) (y : ClockSphere) : ClockEuclidean :=
  (8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
    sphereFieldNorm y)⁻¹ • V181.compositeCrossGradientVector
      (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val

/-- AE nonstationarity for the exact ambient extension whose sphere restriction
is V179.compositePhase by V181.physicalCompositePhase_restrict_sphere.
C nonzero suffices; no converse characterization of differentiability is claimed. -/
theorem actual_compositePhase_ae_nonstationary (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    ∀ᵐ y : ClockSphere ∂sphereMeasure,
      V181.compositeCrossGradientVector
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) y.val ≠ 0 ∧
      0 < sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) ∧
      0 < sphereFieldNorm y ∧
      actualCompositePhaseVector n hn m hm b i j y ≠ 0 ∧
      innerSL ℝ (actualCompositePhaseVector n hn m hm b i j y) ≠ 0 ∧
      HasFDerivAt (fun w : ClockEuclidean => V179.physicalCompositePhase
        (physicalVec b.1) (physicalVec i.1) (physicalVec j.1) (unweigh w))
        (innerSL ℝ (actualCompositePhaseVector n hn m hm b i j y)) y.val ∧
      inner ℝ y.val (actualCompositePhaseVector n hn m hm b i j y) = 0 := by
  filter_upwards [actual_compositeCrossGradient_ae_ne_zero n hn m hm b i j h,
    compositeProfiles_ae_pos n hn m hm b i j] with y hC hPQ
  have hden : 8 * sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) *
      sphereFieldNorm y ≠ 0 := ne_of_gt (mul_pos (mul_pos (by norm_num) hPQ.1) hPQ.2)
  have hG : actualCompositePhaseVector n hn m hm b i j y ≠ 0 :=
    smul_ne_zero (inv_ne_zero hden) hC
  have hcov : innerSL ℝ (actualCompositePhaseVector n hn m hm b i j y) ≠ 0 := by
    intro hz
    apply hG
    apply (innerSL_inj (𝕜 := ℝ)).mp
    simpa only [map_zero] using hz
  refine ⟨hC, hPQ.1, hPQ.2, hG, hcov, ?_, ?_⟩
  · simpa only [actualCompositePhaseVector, map_smul, RingHom.id_apply] using
      V185.physicalCompositePhase_hasFDerivAt_sphere_of_crossGradient_ne_zero
        n hn m hm b i j y hC
  · exact V185.physicalCompositePhase_vector_inner_radial_sphere n hn m hm b i j y

end DesertOctavian.V186
