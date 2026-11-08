import EnvelopeCore

namespace DesertOctavian.V164

theorem continuous_star_pair : Continuous (fun p : PairR => star p.1 p.2) := by
  apply continuous_pi
  intro r
  fin_cases r <;> simp only [star, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceFinMk] <;> fun_prop

theorem continuous_fieldMul_pair : Continuous (fun p : PairR => fieldMul p.1 p.2) := by
  apply continuous_pi
  intro r
  fin_cases r <;> simp only [fieldMul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceFinMk] <;> fun_prop

theorem continuous_fieldConj : Continuous (fieldConj : VecR → VecR) := by
  apply continuous_pi
  intro r
  fin_cases r <;> simp only [fieldConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceFinMk] <;> fun_prop

theorem continuous_octConj : Continuous (octConj : VecR → VecR) := by
  apply continuous_pi
  intro r
  fin_cases r <;> simp only [octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.reduceFinMk] <;> fun_prop

theorem continuous_pairCollisionLinear (b x : VecR) :
    Continuous (fun p : PairR => pairCollisionLinear b p x) := by
  simp_rw [pairCollisionLinear_apply]
  exact continuous_star_pair.comp (continuous_snd.prodMk
    (continuous_star_pair.comp (continuous_fst.prodMk continuous_const)))

theorem continuous_forcedMultiplier (b : VecR) : Continuous (forcedMultiplier b) :=
  continuous_pairCollisionLinear b (V133.coordinateBasis 0)

theorem continuous_fieldGaloisLinear (x : VecR) (e d k : Bool) :
    Continuous (fun a : VecR => fieldGaloisLinear a e d k x) := by
  change Continuous (fun a : VecR => fieldMul a (V146.galoisMap e d k x))
  exact continuous_fieldMul_pair.comp
    (show Continuous (fun a : VecR => (a, V146.galoisMap e d k x)) from
      continuous_id.prodMk continuous_const)

theorem isClosed_fieldUnit : IsClosed {a : VecR | V138.FieldUnit a} := by
  exact isClosed_eq
    (continuous_fieldMul_pair.comp (continuous_id.prodMk continuous_fieldConj))
    continuous_const

/-- Closedness retains the explicit preservation equation for every real input. -/
theorem isClosed_branchEnvelope (b : VecR) (e d k : Bool) :
    IsClosed (branchEnvelope b e d k) := by
  have hu : IsClosed {p : PairR | normSq p.1 = 1} :=
    isClosed_eq (V149.continuous_normSq.comp continuous_fst) continuous_const
  have hv : IsClosed {p : PairR | normSq p.2 = 1} :=
    isClosed_eq (V149.continuous_normSq.comp continuous_snd) continuous_const
  have ha : IsClosed {p : PairR | V138.FieldUnit (forcedMultiplier b p)} :=
    isClosed_fieldUnit.preimage (continuous_forcedMultiplier b)
  have hc : IsClosed {p : PairR | ∀ r : Fin 8,
      pairCollisionLinear b p (V133.coordinateBasis r) =
        fieldGaloisLinear (forcedMultiplier b p) e d k (V133.coordinateBasis r)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun r => isClosed_eq
      (continuous_pairCollisionLinear b (V133.coordinateBasis r))
      ((continuous_fieldGaloisLinear (V133.coordinateBasis r) e d k).comp
        (continuous_forcedMultiplier b))
  have hQ : IsClosed {p : PairR | ∀ x : VecR,
      fieldNormPoly (pairCollisionLinear b p x) = fieldNormPoly x} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun x => isClosed_eq
      (continuous_fieldNormPoly.comp (continuous_pairCollisionLinear b x)) continuous_const
  exact hu.and (hv.and (ha.and (hc.and hQ)))

/-- The original positive weighted quadratic form bounds every original coordinate. -/
theorem unit_coordinate_bounds (u : VecR) (hu : normSq u = 1) (r : Fin 8) :
    -1 ≤ u r ∧ u r ≤ 1 := by
  have hs : (u r) ^ 2 ≤ 1 := by
    unfold normSq at hu
    fin_cases r <;> simp only [Fin.reduceFinMk] <;>
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
        sq_nonneg (u 4), sq_nonneg (u 5), sq_nonneg (u 6), sq_nonneg (u 7)]
  constructor <;> nlinarith [sq_nonneg (u r + 1), sq_nonneg (u r - 1)]

/-- Compactness of the actual weighted unit sphere in its original coordinates. -/
theorem isCompact_weightedUnit : IsCompact {u : VecR | normSq u = 1} := by
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin 8 => (-1 : ℝ))
    (fun _ : Fin 8 => (1 : ℝ)))).of_isClosed_subset
  · exact isClosed_eq V149.continuous_normSq continuous_const
  · intro u hu
    exact ⟨fun r => (unit_coordinate_bounds u hu r).1,
      fun r => (unit_coordinate_bounds u hu r).2⟩

theorem isCompact_unitPair :
    IsCompact {p : PairR | normSq p.1 = 1 ∧ normSq p.2 = 1} :=
  isCompact_weightedUnit.prod isCompact_weightedUnit

theorem isCompact_branchEnvelope (b : VecR) (e d k : Bool) :
    IsCompact (branchEnvelope b e d k) := by
  apply isCompact_unitPair.of_isClosed_subset (isClosed_branchEnvelope b e d k)
  intro p hp
  exact ⟨hp.1, hp.2.1⟩

theorem isClosed_collisionEnvelope (b : VecR) : IsClosed (collisionEnvelope b) :=
  isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun d =>
    isClosed_iUnion_of_finite fun k => isClosed_branchEnvelope b e d k

theorem isCompact_collisionEnvelope (b : VecR) : IsCompact (collisionEnvelope b) :=
  isCompact_iUnion fun e => isCompact_iUnion fun d =>
    isCompact_iUnion fun k => isCompact_branchEnvelope b e d k

theorem continuous_pairGram :
    Continuous (fun p : PairR => V133.gram2 p.2 (octConj p.1)) := by
  have hn : Continuous (fun p : PairR => normSq (octConj p.1)) :=
    V149.continuous_normSq.comp (continuous_octConj.comp continuous_fst)
  have hi : Continuous (fun p : PairR => V133.weightedInner p.2 (octConj p.1)) := by
    unfold V133.weightedInner octConj
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  exact ((V149.continuous_normSq.comp continuous_snd).mul hn).sub (hi.pow 2)

theorem collisionEnvelope_gram_pos (b : VecR)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x)
    (p : PairR) (hp : p ∈ collisionEnvelope b) :
    0 < V133.gram2 p.2 (octConj p.1) := by
  obtain ⟨e, d, k, hp⟩ := (mem_collisionEnvelope_iff b p).mp hp
  apply V163.unit_collision_gram_pos b p.1 p.2 hp.1 hp.2.1 _ houter
  intro x
  simpa only [pairCollisionLinear_apply] using hp.2.2.2.2 x

/-- A positive margin for each fixed nonpreserving outer, including the empty
envelope case. This asserts no common margin as the outer varies. -/
theorem collisionEnvelope_uniform_gram_pos (b : VecR)
    (houter : ¬ ∀ x : VecR,
      fieldNormPoly (V151.normalizedOuterLinear b x) = fieldNormPoly x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ collisionEnvelope b,
      δ ≤ V133.gram2 p.2 (octConj p.1) := by
  exact (isCompact_collisionEnvelope b).exists_forall_le'
    continuous_pairGram.continuousOn (collisionEnvelope_gram_pos b houter)

end DesertOctavian.V164
