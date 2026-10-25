/-
# WindowL2 — the window as an element of L²(I); the pole moment, the cosine transform and
# the head form as inner products and a quadratic form on L²(I)

2026-09-02 (`proof.md` 2026-09-01t, brick (B) of the band reduction). A level-`x` window
lives on the box `I = [−a, a]`, `a = (log x)/2`. This file puts it into `L²(I)` and
rewrites the three ingredients of `StabilityBand.headForm` as inner products there:

    M₀(g) = ⟪g, cosh(·/2)⟫,   ĝ(τ) = ⟪g, cos(τ·)⟫,   ‖g‖²_{L²(ℝ)} = ‖g‖²_{L²(I)},

so that the head form is the quadratic form

    Q(v) = 2⟪v, cosh(·/2)⟫² + μ‖v‖² + (1/π)∫₀^T ⟪v, cos(τ·)⟫² (m_x(τ) − μ) dτ,   v ∈ L²(I),

evaluated at the window (`headForm_eq_quadForm`). `Q` is defined on ALL of `L²(I)` (not just
on windows), its integrand is continuous in `τ` for every `v` (`continuous_inner_cosLp`),
and it polarizes (`quadForm_add`). Brick (C) projects the window onto the even polynomials
and runs the Schur complement on `Q`; the tail bounds come from `TaylorTails.lean`.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run (terms shown).** Mathlib (all used): `MeasureTheory.L2.inner_def`,
`MemLp.of_bound`, `MemLp.toLp`, `MemLp.coeFn_toLp`, `Lp.memLp`, `MemLp.integrable`,
`continuous_of_dominated`, `integral_neg_eq_self`,
`setIntegral_eq_integral_of_forall_compl_eq_zero`, `Continuous.integrableOn_Icc`,
`real_inner_self_eq_norm_sq`, `norm_add_sq_real`, `Real.cosh_le_cosh`,
`Real.volume_real_Icc_of_le`. Corpus (terms `Lp ℝ 2`, `→₂[`, `L2.inner_def`,
`starProjection`, `orthogonalProjection`, `MemLp.toLp`): the only hits are
`SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24Proj.lean`
and `.../ZonalKernelPSD.lean` (harmonic projections on `S²³`, a different object);
`ClassicalRH/`, `PrimeNumberTheoremAnd/`, `RiemannHypothesis/` contain no `L²(I)`
window construction. In-house inputs: `WeilForm.lean` (`IsWindow`, `poleMoment`,
`cosTransform`), `StabilityBand.lean` (`headForm`, `farFloor`), `Collapse.lean`
(`collapsedMultiplier`, and its use of `integral_neg_eq_self` on Lebesgue measure),
`ArchKernel.lean` (`archKernel_continuous`).

## What is proved (pure trio)

* `inner_eq_integral`, `norm_sq_eq_integral`, `inner_toLp`, `norm_toLp_sq` — the dictionary.
* `memLp_of_continuous`, `memLp_cosh`, `memLp_cos`, `window_memLp` — membership in `L²(I)`.
* `inner_windowLp_coshLp` (`= poleMoment g`, via the evenness of the window),
  `inner_windowLp_cosLp` (`= cosTransform g τ`), `norm_windowLp_sq` (`= ∫ g²`).
* `headForm_eq_quadForm` — `headForm x T g = Q(windowLp g)`.
* `continuous_inner_cosLp`, `collapsedMultiplier_continuous`, `integrableOn_quadIntegrand`,
  `integrableOn_crossIntegrand` — the integrand of `Q` is continuous in `τ` for every `v`.
* `norm_cosLp_sq_le` (`≤ 2a`), `norm_coshLp_sq_le` (`≤ 2a·cosh(a/2)²`).
* `quadForm_add` — `Q(v + w) = Q(v) + 2B(v, w) + Q(w)`.
-/
import RiemannHypothesis.StabilityBand
import Mathlib.MeasureTheory.Function.L2Space

namespace RiemannHypothesis.WindowL2

open MeasureTheory
open scoped RealInnerProductSpace

/-! ## The box and `L²(I)` -/

/-- The half-width `a = (log x)/2` of a level-`x` window. -/
noncomputable abbrev halfWidth (x : ℝ) : ℝ := Real.log x / 2

/-- The box `I = [−a, a]`. -/
abbrev box (a : ℝ) : Set ℝ := Set.Icc (-a) a

/-- Lebesgue measure on the box. -/
noncomputable abbrev boxMeasure (a : ℝ) : Measure ℝ := volume.restrict (box a)

instance boxMeasure_isFiniteMeasure (a : ℝ) : IsFiniteMeasure (boxMeasure a) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩

/-- `L²(I)`. -/
noncomputable abbrev L2Box (a : ℝ) := Lp ℝ 2 (boxMeasure a)

theorem measurableSet_box (a : ℝ) : MeasurableSet (box a) := measurableSet_Icc

theorem mem_box_iff {a w : ℝ} : w ∈ box a ↔ |w| ≤ a := Set.mem_Icc.trans abs_le.symm

theorem abs_le_of_mem_box {a w : ℝ} (hw : w ∈ box a) : |w| ≤ a := mem_box_iff.mp hw

theorem nonneg_of_mem_box {a w : ℝ} (hw : w ∈ box a) : 0 ≤ a :=
  le_trans (abs_nonneg w) (abs_le_of_mem_box hw)

/-! ## The dictionary: inner products are integrals over the box -/

theorem inner_eq_integral {a : ℝ} (f h : L2Box a) :
    ⟪f, h⟫ = ∫ w in box a, f w * h w := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp [RCLike.inner_apply, mul_comm]

theorem norm_sq_eq_integral {a : ℝ} (f : L2Box a) : ‖f‖ ^ 2 = ∫ w in box a, f w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => (sq _).symm)

/-- A continuous function bounded on the box is in `L²(I)`. -/
theorem memLp_of_continuous {a : ℝ} {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ w ∈ box a, |f w| ≤ C) : MemLp f 2 (boxMeasure a) :=
  MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem (measurableSet_box a) fun w hw => by
      rw [Real.norm_eq_abs]; exact hC w hw)

theorem inner_toLp {a : ℝ} {f h : ℝ → ℝ} (hf : MemLp f 2 (boxMeasure a))
    (hh : MemLp h 2 (boxMeasure a)) :
    ⟪hf.toLp f, hh.toLp h⟫ = ∫ w in box a, f w * h w := by
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with w h1 h2
  rw [h1, h2]

theorem norm_toLp_sq {a : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (boxMeasure a)) :
    ‖hf.toLp f‖ ^ 2 = ∫ w in box a, f w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp hf hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => (sq _).symm)

theorem integral_box_const {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : ∫ _ in box a, c = 2 * a * c := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

/-! ## The two kernels `cosh(w/2)` and `cos(τw)` -/

theorem cosh_half_le {a w : ℝ} (hw : w ∈ box a) : Real.cosh (w / 2) ≤ Real.cosh (a / 2) := by
  apply Real.cosh_le_cosh.mpr
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  rw [abs_div, abs_div, h2, abs_of_nonneg (nonneg_of_mem_box hw)]
  exact div_le_div_of_nonneg_right (abs_le_of_mem_box hw) (by norm_num)

theorem memLp_cosh (a : ℝ) : MemLp (fun w => Real.cosh (w / 2)) 2 (boxMeasure a) :=
  memLp_of_continuous (Real.continuous_cosh.comp (continuous_id.div_const 2))
    (C := Real.cosh (a / 2)) fun w hw => by
      rw [abs_of_pos (Real.cosh_pos _)]
      exact cosh_half_le hw

theorem memLp_cos (a τ : ℝ) : MemLp (fun w => Real.cos (τ * w)) 2 (boxMeasure a) :=
  memLp_of_continuous (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    (C := 1) fun _ _ => Real.abs_cos_le_one _

/-- `cosh(·/2)` as an element of `L²(I)`. -/
noncomputable def coshLp (a : ℝ) : L2Box a := (memLp_cosh a).toLp _

/-- `cos(τ·)` as an element of `L²(I)`. -/
noncomputable def cosLp (a τ : ℝ) : L2Box a := (memLp_cos a τ).toLp _

theorem norm_cosLp_sq_le {a : ℝ} (ha : 0 ≤ a) (τ : ℝ) : ‖cosLp a τ‖ ^ 2 ≤ 2 * a := by
  unfold cosLp
  rw [norm_toLp_sq]
  calc (∫ w in box a, Real.cos (τ * w) ^ 2) ≤ ∫ _ in box a, (1 : ℝ) := by
        refine setIntegral_mono_on ?_ ?_ (measurableSet_box a) fun _ _ => ?_
        · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc
        · exact continuous_const.integrableOn_Icc
        · exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one _)
    _ = 2 * a := by rw [integral_box_const ha]; ring

theorem norm_coshLp_sq_le {a : ℝ} (ha : 0 ≤ a) :
    ‖coshLp a‖ ^ 2 ≤ 2 * a * Real.cosh (a / 2) ^ 2 := by
  unfold coshLp
  rw [norm_toLp_sq]
  calc (∫ w in box a, Real.cosh (w / 2) ^ 2) ≤ ∫ _ in box a, Real.cosh (a / 2) ^ 2 := by
        refine setIntegral_mono_on ?_ ?_ (measurableSet_box a) fun w hw => ?_
        · exact ((Real.continuous_cosh.comp (continuous_id.div_const 2)).pow 2).integrableOn_Icc
        · exact continuous_const.integrableOn_Icc
        · exact pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_half_le hw) 2
    _ = 2 * a * Real.cosh (a / 2) ^ 2 := integral_box_const ha _

/-! ## The window as an element of `L²(I)` -/

variable {x : ℝ} {g : ℝ → ℝ}

theorem window_eq_zero_of_not_mem (hg : IsWindow x g) {w : ℝ}
    (hw : w ∉ box (halfWidth x)) : g w = 0 :=
  hg.support w (lt_of_not_ge fun h => hw (mem_box_iff.mpr h))

theorem window_hasCompactSupport (hg : IsWindow x g) : HasCompactSupport g :=
  HasCompactSupport.intro isCompact_Icc fun _ hw => window_eq_zero_of_not_mem hg hw

theorem window_memLp (hg : IsWindow x g) : MemLp g 2 (boxMeasure (halfWidth x)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := box (halfWidth x)) hg.smooth.continuous.continuousOn
  exact memLp_of_continuous hg.smooth.continuous (C := C) fun w hw => by
    rw [← Real.norm_eq_abs]; exact hC w hw

/-- The window as an element of `L²(I)`, `I = [−(log x)/2, (log x)/2]`. -/
noncomputable def windowLp (hg : IsWindow x g) : L2Box (halfWidth x) :=
  (window_memLp hg).toLp g

theorem setIntegral_box_window (hg : IsWindow x g) (h : ℝ → ℝ) :
    ∫ w in box (halfWidth x), g w * h w = ∫ w, g w * h w :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
    rw [window_eq_zero_of_not_mem hg hw, zero_mul]

/-- `ĝ(τ) = ⟪g, cos(τ·)⟫`. -/
theorem inner_windowLp_cosLp (hg : IsWindow x g) (τ : ℝ) :
    ⟪windowLp hg, cosLp (halfWidth x) τ⟫ = cosTransform g τ := by
  unfold windowLp cosLp cosTransform
  rw [inner_toLp, setIntegral_box_window hg]

/-- `‖g‖²_{L²(ℝ)} = ‖g‖²_{L²(I)}`. -/
theorem norm_windowLp_sq (hg : IsWindow x g) : ‖windowLp hg‖ ^ 2 = ∫ w, g w ^ 2 := by
  unfold windowLp
  rw [norm_toLp_sq]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
  rw [window_eq_zero_of_not_mem hg hw]
  ring

/-- For an even window, `∫ g e^{−w/2} = ∫ g cosh(w/2)`. -/
theorem poleMoment_eq_integral_cosh (hg : IsWindow x g) :
    poleMoment g = ∫ w, g w * Real.cosh (w / 2) := by
  have hcont : Continuous g := hg.smooth.continuous
  have hsupp := window_hasCompactSupport hg
  have hint₁ : Integrable (fun w => g w * Real.exp (w / 2)) :=
    (hcont.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hint₂ : Integrable (fun w => g w * Real.exp (-w / 2)) :=
    (hcont.mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hrefl : (∫ w, g w * Real.exp (-w / 2)) = ∫ w, g w * Real.exp (w / 2) := by
    have := integral_neg_eq_self (fun w => g w * Real.exp (w / 2)) volume
    simp only [hg.even] at this
    exact this
  have hcosh : (fun w => g w * Real.cosh (w / 2))
      = fun w => (g w * Real.exp (w / 2) + g w * Real.exp (-w / 2)) / 2 := by
    funext w
    rw [Real.cosh_eq]
    ring
  unfold poleMoment
  rw [hcosh, integral_div, integral_add hint₁ hint₂, ← hrefl]
  ring

/-- `M₀(g) = ⟪g, cosh(·/2)⟫`. -/
theorem inner_windowLp_coshLp (hg : IsWindow x g) :
    ⟪windowLp hg, coshLp (halfWidth x)⟫ = poleMoment g := by
  unfold windowLp coshLp
  rw [inner_toLp, setIntegral_box_window hg, poleMoment_eq_integral_cosh hg]

/-! ## The head form as a quadratic form on `L²(I)` -/

/-- **The quadratic form**
`Q(v) = 2⟪v, cosh(·/2)⟫² + μ‖v‖² + (1/π)∫₀^T ⟪v, cos(τ·)⟫² (m_x(τ) − μ) dτ`, `μ = farFloor x T`. -/
noncomputable def quadForm (x T a : ℝ) (v : L2Box a) : ℝ :=
  2 * ⟪v, coshLp a⟫ ^ 2 + StabilityBand.farFloor x T * ‖v‖ ^ 2
    + (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T,
        ⟪v, cosLp a τ⟫ ^ 2 * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)

/-- **The polarization** `B(v, w)` of `Q`: `Q(v + w) = Q(v) + 2B(v, w) + Q(w)`. -/
noncomputable def crossForm (x T a : ℝ) (v w : L2Box a) : ℝ :=
  2 * ⟪v, coshLp a⟫ * ⟪w, coshLp a⟫ + StabilityBand.farFloor x T * ⟪v, w⟫
    + (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T,
        ⟪v, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)

/-- **The head form is `Q` at the window.** -/
theorem headForm_eq_quadForm (hg : IsWindow x g) (T : ℝ) :
    StabilityBand.headForm x T g = quadForm x T (halfWidth x) (windowLp hg) := by
  unfold StabilityBand.headForm quadForm
  simp only [inner_windowLp_coshLp hg, norm_windowLp_sq hg, inner_windowLp_cosLp hg]

/-! ## Continuity in `τ`, for every `v ∈ L²(I)` -/

theorem inner_cosLp_eq_integral {a : ℝ} (v : L2Box a) (τ : ℝ) :
    ⟪v, cosLp a τ⟫ = ∫ w in box a, v w * Real.cos (τ * w) := by
  unfold cosLp
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cos a τ).coeFn_toLp] with w hw
  rw [hw]

theorem continuous_inner_cosLp {a : ℝ} (v : L2Box a) :
    Continuous fun τ => ⟪v, cosLp a τ⟫ := by
  simp_rw [inner_cosLp_eq_integral]
  have hv : Integrable v (boxMeasure a) := (Lp.memLp v).integrable one_le_two
  refine continuous_of_dominated (bound := fun w => |v w|) (fun τ => ?_) (fun τ => ?_) hv.abs
    (Filter.Eventually.of_forall fun w => ?_)
  · exact (Lp.aestronglyMeasurable v).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))

theorem dirichletKernel_continuous (x : ℝ) : Continuous (Collapse.dirichletKernel x) := by
  unfold Collapse.dirichletKernel
  refine continuous_finset_sum _ fun n _ => ?_
  split_ifs
  · exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  · exact continuous_const

theorem collapsedMultiplier_continuous (x : ℝ) :
    Continuous (Collapse.collapsedMultiplier x) := by
  unfold Collapse.collapsedMultiplier
  exact ArchKernel.archKernel_continuous.sub (continuous_const.mul (dirichletKernel_continuous x))

theorem integrableOn_quadIntegrand (x T a : ℝ) (v : L2Box a) :
    IntegrableOn (fun τ => ⟪v, cosLp a τ⟫ ^ 2
      * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)) (Set.Ioc 0 T) :=
  (((continuous_inner_cosLp v).pow 2).mul
    ((collapsedMultiplier_continuous x).sub continuous_const)).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

theorem integrableOn_crossIntegrand (x T a : ℝ) (v w : L2Box a) :
    IntegrableOn (fun τ => ⟪v, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
      * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)) (Set.Ioc 0 T) :=
  (((continuous_inner_cosLp v).mul (continuous_inner_cosLp w)).mul
    ((collapsedMultiplier_continuous x).sub continuous_const)).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self

/-! ## Polarization -/

theorem quadForm_add (x T a : ℝ) (v w : L2Box a) :
    quadForm x T a (v + w) = quadForm x T a v + 2 * crossForm x T a v w + quadForm x T a w := by
  unfold quadForm crossForm
  simp only [inner_add_left]
  rw [norm_add_sq_real]
  have hv := integrableOn_quadIntegrand x T a v
  have hw := integrableOn_quadIntegrand x T a w
  have hvw := integrableOn_crossIntegrand x T a v w
  have h2 : IntegrableOn (fun τ => 2 * (⟪v, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
      * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))) (Set.Ioc 0 T) :=
    hvw.const_mul 2
  have h12 : IntegrableOn (fun τ => ⟪v, cosLp a τ⟫ ^ 2
      * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)
      + 2 * (⟪v, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
      * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))) (Set.Ioc 0 T) :=
    hv.add h2
  have h1 : (∫ τ in Set.Ioc (0 : ℝ) T, (⟪v, cosLp a τ⟫ + ⟪w, cosLp a τ⟫) ^ 2
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))
      = ∫ τ in Set.Ioc (0 : ℝ) T, (⟪v, cosLp a τ⟫ ^ 2
            * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)
          + 2 * (⟪v, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
            * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)))
          + ⟪w, cosLp a τ⟫ ^ 2
            * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) :=
    setIntegral_congr_fun measurableSet_Ioc fun τ _ => by ring
  rw [h1, integral_add h12 hw, integral_add hv h2, integral_const_mul]
  ring

end RiemannHypothesis.WindowL2
