import ActualStereographic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Hausdorff

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace DesertOctavian

def chartCoordinateBox : Set (Fin 7 → ℝ) := Icc (fun _ => -1) (fun _ => 1)
def coneCoordinateBox : Set (Fin 8 → ℝ) := Icc (fun _ => -1) (fun _ => 1)

def chartConeCoordinates (s : ℝ) (v : Fin 8 → ℝ) : Fin 8 → ℝ :=
  fun i => v 0 * stereoCoordinates s (fun j => v j.succ) i

theorem contDiff_stereoCoordinates (s : ℝ) :
    ContDiff ℝ 1 (stereoCoordinates s) := by
  have hD : ContDiff ℝ 1 stereoDenominator := by
    unfold stereoDenominator stereoRadiusSq
    fun_prop
  have hR : ContDiff ℝ 1 stereoRadiusSq := by
    unfold stereoRadiusSq
    fun_prop
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ContDiff ℝ 1 (fun w => s * (1 - stereoRadiusSq w) / stereoDenominator w)
    exact ((contDiff_const.mul (contDiff_const.sub hR)).div hD
      (fun w => ne_of_gt (stereoDenominator_pos w)))
  · change ContDiff ℝ 1 (fun w => 2 * s * w j / stereoDenominator w)
    exact ((contDiff_const.mul (by fun_prop : ContDiff ℝ 1 (fun w : Fin 7 → ℝ => w j))).div hD
      (fun w => ne_of_gt (stereoDenominator_pos w)))

theorem contDiff_chartConeCoordinates (s : ℝ) :
    ContDiff ℝ 1 (chartConeCoordinates s) := by
  have ht : ContDiff ℝ 1 (fun v : Fin 8 → ℝ => fun j : Fin 7 => v j.succ) := by
    fun_prop
  apply contDiff_pi.mpr
  intro i
  exact (by fun_prop : ContDiff ℝ 1 (fun v : Fin 8 → ℝ => v 0)).mul
    ((by fun_prop : ContDiff ℝ 1 (fun v : Fin 8 → ℝ => v i)).comp ((contDiff_stereoCoordinates s).comp ht))

theorem chartConeCoordinates_lipschitz (s : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (chartConeCoordinates s) coneCoordinateBox := by
  exact (contDiff_chartConeCoordinates s).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc _ _) isCompact_Icc

theorem chartConeCoordinates_volume_image_le (s : ℝ) :
    ∃ K : ℝ≥0, ∀ E : Set (Fin 8 → ℝ), E ⊆ coneCoordinateBox →
      volume (chartConeCoordinates s '' E) ≤ (K : ℝ≥0∞)^8 * volume E := by
  obtain ⟨K, hK⟩ := chartConeCoordinates_lipschitz s
  refine ⟨K, fun E hE => ?_⟩
  have h := (hK.mono hE).hausdorffMeasure_image_le (d := (8:ℝ)) (by norm_num)
  have hv : (MeasureTheory.Measure.hausdorffMeasure (8:ℝ) : Measure (Fin 8 → ℝ)) = volume := by
    simpa using (hausdorffMeasure_pi_real (ι := Fin 8))
  rw [hv] at h
  have hp : (K : ℝ≥0∞)^(8:ℝ) = (K : ℝ≥0∞)^8 := ENNReal.rpow_natCast _ _
  rw [hp] at h
  exact h

def chartConeDomain (E : Set (Fin 7 → ℝ)) : Set (Fin 8 → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 8 => ℝ) 0) ⁻¹' (Ioo 0 1 ×ˢ E)

theorem chartConeDomain_volume {E : Set (Fin 7 → ℝ)} (hE : MeasurableSet E) :
    volume (chartConeDomain E) = volume E := by
  rw [chartConeDomain,
    (volume_preserving_piFinSuccAbove (fun _ : Fin 8 => ℝ) 0).measure_preimage
      (measurableSet_Ioo.prod hE).nullMeasurableSet]
  change (volume.prod volume) (Ioo (0:ℝ) 1 ×ˢ E) = volume E
  rw [Measure.prod_prod]
  norm_num [Real.volume_Ioo]

theorem chartConeDomain_mem {E : Set (Fin 7 → ℝ)} {v : Fin 8 → ℝ} :
    v ∈ chartConeDomain E ↔ 0 < v 0 ∧ v 0 < 1 ∧ (fun j : Fin 7 => v j.succ) ∈ E := by
  change ((0 < v 0 ∧ v 0 < 1) ∧ Fin.tail v ∈ E) ↔ _
  have ht : Fin.tail v = fun j : Fin 7 => v j.succ := rfl
  rw [ht]
  exact and_assoc


theorem chartConeDomain_subset_box {E : Set (Fin 7 → ℝ)}
    (hE : E ⊆ chartCoordinateBox) : chartConeDomain E ⊆ coneCoordinateBox := by
  intro v hv
  obtain ⟨h0, h1, ht⟩ := chartConeDomain_mem.mp hv
  have htail := hE ht
  constructor
  · intro i
    refine Fin.cases (by linarith) (fun j => ?_) i
    exact htail.1 j
  · intro i
    refine Fin.cases h1.le (fun j => ?_) i
    exact htail.2 j

theorem volume_toLp_image (E : Set (Fin 8 → ℝ)) :
    volume (WithLp.toLp 2 '' E) = volume E := by
  rw [← (PiLp.volume_preserving_toLp (Fin 8)).map_eq]
  change (Measure.map (MeasurableEquiv.toLp 2 (Fin 8 → ℝ)) volume)
    ((MeasurableEquiv.toLp 2 (Fin 8 → ℝ)) '' E) = volume E
  rw [(MeasurableEquiv.toLp 2 (Fin 8 → ℝ)).measurableEmbedding.map_apply]
  congr 1
  exact (MeasurableEquiv.toLp 2 (Fin 8 → ℝ)).injective.preimage_image E


def sphereHemisphere (s : ℝ) : Set ClockSphere :=
  {y | 0 ≤ s * y.val 0}

def chartSpherePreimage (s : ℝ) (hs : s^2 = 1) (A : Set ClockSphere) :
    Set (Fin 7 → ℝ) := chartCoordinateBox ∩ (stereoSpherePoint s hs) ⁻¹' A

theorem continuous_stereoPoint (s : ℝ) : Continuous (stereoPoint s) := by
  have hc := (contDiff_stereoCoordinates s).continuous
  unfold stereoPoint
  fun_prop

theorem continuous_stereoSpherePoint (s : ℝ) (hs : s^2 = 1) :
    Continuous (stereoSpherePoint s hs) :=
  (continuous_stereoPoint s).subtype_mk _

theorem measurableSet_sphereHemisphere (s : ℝ) : MeasurableSet (sphereHemisphere s) := by
  have hc : Continuous (fun y : ClockSphere => s * y.val 0) := by fun_prop
  exact measurableSet_le measurable_const hc.measurable


theorem measurableSet_chartSpherePreimage (s : ℝ) (hs : s^2 = 1)
    {A : Set ClockSphere} (hA : MeasurableSet A) :
    MeasurableSet (chartSpherePreimage s hs A) :=
  measurableSet_Icc.inter ((continuous_stereoSpherePoint s hs).measurable hA)

theorem hemisphere_cone_subset (s : ℝ) (hs : s^2 = 1) (A : Set ClockSphere) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (A ∩ sphereHemisphere s)) ⊆
      WithLp.toLp 2 '' (chartConeCoordinates s '' chartConeDomain (chartSpherePreimage s hs A)) := by
  rintro z ⟨r, hr, u, ⟨y, hy, rfl⟩, rfl⟩
  let w := stereoInverse s y
  have hbox : w ∈ chartCoordinateBox := by
    constructor
    · intro j
      exact (abs_le.mp (stereoInverse_coordinate_le_one s hs y hy.2 j)).1
    · intro j
      exact (abs_le.mp (stereoInverse_coordinate_le_one s hs y hy.2 j)).2
  have hpoint : stereoPoint s w = y.val := stereoPoint_inverse s hs y hy.2
  have hsphere : stereoSpherePoint s hs w = y := Subtype.ext hpoint
  have hw : w ∈ chartSpherePreimage s hs A := ⟨hbox, by simpa [hsphere] using hy.1⟩
  let v : Fin 8 → ℝ := Fin.cons r w
  have hv : v ∈ chartConeDomain (chartSpherePreimage s hs A) := by
    rw [chartConeDomain_mem]
    exact ⟨hr.1, hr.2, hw⟩
  refine ⟨chartConeCoordinates s v, ⟨v, hv, rfl⟩, ?_⟩
  rw [← hpoint]
  ext i
  rfl

theorem sphereRawMeasure_hemisphere_le (s : ℝ) (hs : s^2 = 1) :
    ∃ C : ℝ≥0, ∀ A : Set ClockSphere, MeasurableSet A →
      sphereRawMeasure (A ∩ sphereHemisphere s) ≤
        (C : ℝ≥0∞) * volume (chartSpherePreimage s hs A) := by
  obtain ⟨K, hK⟩ := chartConeCoordinates_volume_image_le s
  refine ⟨8 * K^8, fun A hA => ?_⟩
  rw [sphereRawMeasure, Measure.toSphere_apply' _
    (hA.inter (measurableSet_sphereHemisphere s))]
  have hdim : Module.finrank ℝ ClockEuclidean = 8 := by simp [ClockEuclidean]
  rw [hdim]
  have hcone := measure_mono (μ := (volume : Measure ClockEuclidean)) (hemisphere_cone_subset s hs A)
  rw [volume_toLp_image] at hcone
  have himg := hK (chartConeDomain (chartSpherePreimage s hs A))
    (chartConeDomain_subset_box inter_subset_left)
  rw [chartConeDomain_volume (measurableSet_chartSpherePreimage s hs hA)] at himg
  calc
    (8 : ℝ≥0∞) * volume (Ioo (0:ℝ) 1 • (Subtype.val '' (A ∩ sphereHemisphere s))) ≤
        8 * ((K : ℝ≥0∞)^8 * volume (chartSpherePreimage s hs A)) :=
      mul_le_mul_right (hcone.trans himg) 8
    _ = _ := by simp only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_pow]; ring

def sphereNormalization : ℝ≥0 := (sphereRawMeasure univ).toNNReal⁻¹

theorem sphereNormalization_coe :
    (sphereNormalization : ℝ≥0∞) = (sphereRawMeasure univ)⁻¹ := by
  have hm : (sphereRawMeasure univ).toNNReal ≠ 0 := by
    intro hz
    have hm0 : sphereRawMeasure univ = 0 := by
      rw [← ENNReal.coe_toNNReal (measure_ne_top sphereRawMeasure univ), hz, ENNReal.coe_zero]
    exact sphereRawMeasure_ne_zero (Measure.measure_univ_eq_zero.mp hm0)
  unfold sphereNormalization
  rw [ENNReal.coe_inv hm, ENNReal.coe_toNNReal (measure_ne_top _ _)]

theorem sphereMeasure_hemisphere_le (s : ℝ) (hs : s^2 = 1) :
    ∃ C : ℝ≥0, ∀ A : Set ClockSphere, MeasurableSet A →
      sphereMeasure (A ∩ sphereHemisphere s) ≤
        (C : ℝ≥0∞) * volume (chartSpherePreimage s hs A) := by
  obtain ⟨C, hC⟩ := sphereRawMeasure_hemisphere_le s hs
  refine ⟨sphereNormalization * C, fun A hA => ?_⟩
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.coe_mul,
    sphereNormalization_coe, mul_assoc]
  exact mul_le_mul_right (hC A hA) _

theorem sphereMeasure_chart_comparison :
    ∃ C : ℝ≥0, ∀ A : Set ClockSphere, MeasurableSet A →
      sphereMeasure A ≤ (C : ℝ≥0∞) *
        (volume (chartSpherePreimage 1 (by norm_num) A) +
         volume (chartSpherePreimage (-1) (by norm_num) A)) := by
  obtain ⟨Cp, hp⟩ := sphereMeasure_hemisphere_le 1 (by norm_num)
  obtain ⟨Cm, hm⟩ := sphereMeasure_hemisphere_le (-1) (by norm_num)
  refine ⟨Cp + Cm, fun A hA => ?_⟩
  have hcover : A = (A ∩ sphereHemisphere 1) ∪ (A ∩ sphereHemisphere (-1)) := by
    ext y
    simp only [mem_union, mem_inter_iff, sphereHemisphere, mem_setOf_eq, one_mul, neg_one_mul]
    constructor
    · intro hy
      rcases le_total 0 (y.val 0) with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, neg_nonneg.mpr h⟩
    · rintro (h | h) <;> exact h.1
  calc
    sphereMeasure A ≤ sphereMeasure (A ∩ sphereHemisphere 1) +
        sphereMeasure (A ∩ sphereHemisphere (-1)) := by
      conv_lhs => rw [hcover]
      exact measure_union_le _ _
    _ ≤ (Cp : ℝ≥0∞) * volume (chartSpherePreimage 1 (by norm_num) A) +
        (Cm : ℝ≥0∞) * volume (chartSpherePreimage (-1) (by norm_num) A) :=
      add_le_add (hp A hA) (hm A hA)
    _ ≤ ((Cp : ℝ≥0∞) + Cm) * volume (chartSpherePreimage 1 (by norm_num) A) +
        ((Cp : ℝ≥0∞) + Cm) * volume (chartSpherePreimage (-1) (by norm_num) A) := by
      apply add_le_add
      · exact mul_le_mul_left (le_add_right le_rfl) _
      · exact mul_le_mul_left (le_add_left le_rfl) _
    _ = _ := by rw [ENNReal.coe_add, mul_add]

end DesertOctavian
