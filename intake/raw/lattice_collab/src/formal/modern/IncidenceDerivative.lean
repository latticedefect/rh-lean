import IncidenceCore

namespace DesertOctavian.V167
open V133

/-! The maps below use the original finite coordinate spaces with their existing
norms. Automatic continuity is used only for actual finite-dimensional linear
maps; the strict derivatives are proved by the bilinear and chain rules. -/

noncomputable def starBilinear : VecR →L[ℝ] VecR →L[ℝ] VecR :=
  let B : VecR →ₗ[ℝ] VecR →ₗ[ℝ] VecR :=
    { toFun := leftLinear
      map_add' := by
        intro x y; apply LinearMap.ext; intro z; exact star_add_left x y z
      map_smul' := by
        intro r x; apply LinearMap.ext; intro z; exact star_smul_left r x z }
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

@[simp] theorem starBilinear_apply (x y : VecR) : starBilinear x y = star x y := rfl

noncomputable def fieldBilinear : VecR →L[ℝ] VecR →L[ℝ] VecR :=
  let B : VecR →ₗ[ℝ] VecR →ₗ[ℝ] VecR :=
      { toFun := V165.fieldMulLinear
        map_add' := by
          intro x y; apply LinearMap.ext; intro z
          change fieldMul (x + y) z = fieldMul x z + fieldMul y z
          rw [V165.fieldMul_comm_real, V164.fieldMul_add_right]
          rw [V165.fieldMul_comm_real z x, V165.fieldMul_comm_real z y]
        map_smul' := by
          intro r x; apply LinearMap.ext; intro z
          change fieldMul (r • x) z = r • fieldMul x z
          rw [V165.fieldMul_comm_real, V164.fieldMul_smul_right,
            V165.fieldMul_comm_real z x] }
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

@[simp] theorem fieldBilinear_apply (x y : VecR) : fieldBilinear x y = fieldMul x y := rfl

noncomputable def octConjLinear : VecR →L[ℝ] VecR :=
  LinearMap.toContinuousLinearMap
    { toFun := octConj
      map_add' := by
        intro x y; funext j; fin_cases j <;> simp [octConj] <;> ring
      map_smul' := by
        intro r x; funext j; fin_cases j <;> simp [octConj] }

@[simp] theorem octConjLinear_apply (x : VecR) : octConjLinear x = octConj x := rfl

noncomputable def weightedInnerBilinear : VecR →L[ℝ] VecR →L[ℝ] ℝ :=
  let B : VecR →ₗ[ℝ] VecR →ₗ[ℝ] ℝ :=
      { toFun := fun x =>
          { toFun := weightedInner x
            map_add' := weightedInner_add_right x
            map_smul' := by intro r y; exact weightedInner_smul_right r x y }
        map_add' := by
          intro x y; apply LinearMap.ext; intro z
          change weightedInner (x + y) z = weightedInner x z + weightedInner y z
          rw [weightedInner_comm, weightedInner_add_right]
          rw [weightedInner_comm z x, weightedInner_comm z y]
        map_smul' := by intro r x; apply LinearMap.ext; intro z; exact weightedInner_smul_left r x z }
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

@[simp] theorem weightedInnerBilinear_apply (x y : VecR) :
    weightedInnerBilinear x y = weightedInner x y := rfl

private noncomputable def bilinearVariation
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : VecR →L[ℝ] E →L[ℝ] G) (x : VecR) (dx : V164.PairR →L[ℝ] VecR)
    (y : E) (dy : V164.PairR →L[ℝ] E) : V164.PairR →L[ℝ] G :=
  (B.flip y).comp dx + (B x).comp dy

private theorem bilinear_strict
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : VecR →L[ℝ] E →L[ℝ] G)
    {f : V164.PairR → VecR} {g : V164.PairR → E}
    {df : V164.PairR →L[ℝ] VecR} {dg : V164.PairR →L[ℝ] E} {p : V164.PairR}
    (hf : HasStrictFDerivAt f df p) (hg : HasStrictFDerivAt g dg p) :
    HasStrictFDerivAt (fun q => B (f q) (g q))
      (bilinearVariation B (f p) df (g p) dg) p := by
  have h := B.hasStrictFDerivAt_of_bilinear hf hg
  have heq : bilinearVariation B (f p) df (g p) dg =
      B.precompR V164.PairR (f p) dg + B.precompL V164.PairR df (g p) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [bilinearVariation, add_comm]
  rw [heq]
  exact h

private noncomputable abbrev fstC : V164.PairR →L[ℝ] VecR :=
  ContinuousLinearMap.fst ℝ VecR VecR
private noncomputable abbrev sndC : V164.PairR →L[ℝ] VecR :=
  ContinuousLinearMap.snd ℝ VecR VecR

/-- The literal first variation of the forced multiplier as a continuous map. -/
noncomputable def multiplierVariationLinear (b : VecR) (p : V164.PairR) :
    V164.PairR →L[ℝ] VecR :=
  let c := V151.normalizedOuterLinear b (coordinateBasis 0)
  bilinearVariation starBilinear p.2 sndC (star p.1 c)
    ((starBilinear.flip c).comp fstC)

@[simp] theorem multiplierVariationLinear_apply (b : VecR) (p h : V164.PairR) :
    multiplierVariationLinear b p h = multiplierVariation b p h := rfl

theorem forcedMultiplier_hasStrictFDerivAt (b : VecR) (p : V164.PairR) :
    HasStrictFDerivAt (V164.forcedMultiplier b) (multiplierVariationLinear b p) p := by
  have h := bilinear_strict starBilinear (sndC.hasStrictFDerivAt (x := p))
    (((starBilinear.flip (V151.normalizedOuterLinear b (coordinateBasis 0))).hasStrictFDerivAt
      (x := p.1)).comp p (fstC.hasStrictFDerivAt (x := p)))
  have hfun : V164.forcedMultiplier b = fun q : V164.PairR =>
      star q.2 (star q.1 (V151.normalizedOuterLinear b (coordinateBasis 0))) := by
    funext q
    exact V164.pairCollisionLinear_apply b q (coordinateBasis 0)
  rw [hfun]
  exact h

private theorem normSq_strict {f : V164.PairR → VecR}
    {df : V164.PairR →L[ℝ] VecR} {p : V164.PairR}
    (hf : HasStrictFDerivAt f df p) :
    HasStrictFDerivAt (fun q => normSq (f q))
      ((2 : ℝ) • (weightedInnerBilinear (f p)).comp df) p := by
  have h := bilinear_strict weightedInnerBilinear hf hf
  have heq : bilinearVariation weightedInnerBilinear (f p) df (f p) df =
      (2 : ℝ) • (weightedInnerBilinear (f p)).comp df := by
    apply ContinuousLinearMap.ext
    intro v
    simp [bilinearVariation, weightedInner_comm (df v) (f p), two_mul]
  rw [heq] at h
  simpa only [weightedInnerBilinear_apply, weightedInner_self] using h

private noncomputable def actionDerivative (F : VecR →ₗ[ℝ] VecR)
    (a : VecR) (da : V164.PairR →L[ℝ] VecR)
    (u : VecR) (du : V164.PairR →L[ℝ] VecR) : V164.PairR →L[ℝ] VecR :=
  bilinearVariation fieldBilinear a da (F u) (F.toContinuousLinearMap.comp du)

private theorem actionDerivative_apply (F : VecR →ₗ[ℝ] VecR)
    (a : VecR) (da : V164.PairR →L[ℝ] VecR)
    (u : VecR) (du : V164.PairR →L[ℝ] VecR) (h : V164.PairR) :
    actionDerivative F a da u du h =
      incidenceAction F (da h) u + incidenceAction F a (du h) := rfl

private theorem action_strict (F : VecR →ₗ[ℝ] VecR)
    {f g : V164.PairR → VecR} {df dg : V164.PairR →L[ℝ] VecR} {p : V164.PairR}
    (hf : HasStrictFDerivAt f df p) (hg : HasStrictFDerivAt g dg p) :
    HasStrictFDerivAt (fun q => incidenceAction F (f q) (g q))
      (actionDerivative F (f p) df (g p) dg) p :=
  bilinear_strict fieldBilinear hf ((F.toContinuousLinearMap.hasStrictFDerivAt (x := g p)).comp p hg)

private noncomputable def factorDerivative (F : VecR →ₗ[ℝ] VecR)
    (a : VecR) (da : V164.PairR →L[ℝ] VecR)
    (u : VecR) (du : V164.PairR →L[ℝ] VecR) (x : VecR) : V164.PairR →L[ℝ] VecR :=
  actionDerivative F a da (star (octConj u) x)
    ((starBilinear.flip x).comp (octConjLinear.comp du)) -
  (starBilinear.flip x).comp
    (actionDerivative F a da (octConj u) (octConjLinear.comp du))

private theorem factorDerivative_apply (F : VecR →ₗ[ℝ] VecR)
    (a : VecR) (da : V164.PairR →L[ℝ] VecR)
    (u : VecR) (du : V164.PairR →L[ℝ] VecR) (x : VecR) (h : V164.PairR) :
    factorDerivative F a da u du x h =
      incidenceFactorDefect F (da h) u x + incidenceFactorDefect F a (du h) x := by
  simp only [factorDerivative, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    actionDerivative_apply, ContinuousLinearMap.flip_apply, starBilinear_apply,
    octConjLinear_apply, incidenceFactorDefect, star_add_left]
  abel

private theorem factor_strict (F : VecR →ₗ[ℝ] VecR)
    {f g : V164.PairR → VecR} {df dg : V164.PairR →L[ℝ] VecR} {p : V164.PairR}
    (hf : HasStrictFDerivAt f df p) (hg : HasStrictFDerivAt g dg p) (x : VecR) :
    HasStrictFDerivAt (fun q => incidenceFactorDefect F (f q) (g q) x)
      (factorDerivative F (f p) df (g p) dg x) p := by
  have hc := (octConjLinear.hasStrictFDerivAt (x := g p)).comp p hg
  have hs := ((starBilinear.flip x).hasStrictFDerivAt (x := octConj (g p))).comp p hc
  exact (action_strict F hf hs).sub
    (((starBilinear.flip x).hasStrictFDerivAt (x := incidenceAction F (f p) (octConj (g p)))).comp
      p (action_strict F hf hc))

/-- The actual strict derivative in the original sixteen pair coordinates. -/
noncomputable def incidenceDerivative (b : VecR) (F R : VecR →ₗ[ℝ] VecR)
    (p : V164.PairR) : V164.PairR →L[ℝ] IncidenceSpace :=
  let a := V164.forcedMultiplier b p
  let da := multiplierVariationLinear b p
  (R.toContinuousLinearMap.comp da).prod
    (((2 : ℝ) • (weightedInnerBilinear a).comp da).prod
      (((2 : ℝ) • (weightedInnerBilinear p.1).comp fstC).prod
        ((sndC - actionDerivative F a da (octConj p.1) (octConjLinear.comp fstC)).prod
          (ContinuousLinearMap.pi fun r => factorDerivative F a da p.1 fstC (coordinateBasis r)))))

@[simp] theorem incidenceDerivative_apply (b : VecR) (F R : VecR →ₗ[ℝ] VecR)
    (p h : V164.PairR) :
    incidenceDerivative b F R p h = incidenceVariation b F R p h := by
  simp [incidenceDerivative, incidenceVariation, actionDerivative_apply, factorDerivative_apply,
    sub_add_eq_sub_sub]

theorem incidence_hasStrictFDerivAt (b : VecR) (F R : VecR →ₗ[ℝ] VecR)
    (p : V164.PairR) :
    HasStrictFDerivAt (incidenceResidual b F R) (incidenceDerivative b F R p) p := by
  have ha := forcedMultiplier_hasStrictFDerivAt b p
  have hu := fstC.hasStrictFDerivAt (x := p)
  have hv := sndC.hasStrictFDerivAt (x := p)
  have hc := (octConjLinear.hasStrictFDerivAt (x := p.1)).comp p hu
  exact ((R.toContinuousLinearMap.hasStrictFDerivAt (x := V164.forcedMultiplier b p)).comp p ha).prodMk
    (((normSq_strict ha).sub_const 1).prodMk (((normSq_strict hu).sub_const 1).prodMk
      ((hv.sub (action_strict F ha hc)).prodMk
        (hasStrictFDerivAt_pi.mpr fun r => factor_strict F ha hu (coordinateBasis r)))))

theorem incidence_hasFDerivAt (b : VecR) (F R : VecR →ₗ[ℝ] VecR)
    (p : V164.PairR) :
    HasFDerivAt (incidenceResidual b F R) (incidenceDerivative b F R p) p :=
  (incidence_hasStrictFDerivAt b F R p).hasFDerivAt

end DesertOctavian.V167
