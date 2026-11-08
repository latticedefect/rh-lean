import PolynomialSublevelFibers

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace DesertPolynomialSublevel

noncomputable def intervalMeasure : Measure ℝ := volume.restrict (Icc (-1) 1)
noncomputable def cubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => intervalMeasure)

instance intervalMeasure_finite : IsFiniteMeasure intervalMeasure := by
  unfold intervalMeasure
  infer_instance

instance cubeMeasure_finite (n : ℕ) : IsFiniteMeasure (cubeMeasure n) := by
  unfold cubeMeasure
  infer_instance

@[simp] theorem intervalMeasure_univ : intervalMeasure univ = 2 := by
  norm_num [intervalMeasure, Real.volume_Icc]

@[simp] theorem cubeMeasure_univ (n : ℕ) : cubeMeasure n univ = 2 ^ n := by
  simp [cubeMeasure, Measure.pi_univ]

noncomputable def slicePolynomial {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) : Polynomial ℝ :=
  Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv ℝ n P)

@[simp] theorem slicePolynomial_eval {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) (x : ℝ) :
    (slicePolynomial P y).eval x = MvPolynomial.eval (Fin.cons x y) P := by
  exact (MvPolynomial.eval_eq_eval_mv_eval' y x P).symm

@[simp] theorem slicePolynomial_coeff {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) (k : ℕ) :
    (slicePolynomial P y).coeff k =
      MvPolynomial.eval y ((MvPolynomial.finSuccEquiv ℝ n P).coeff k) := by
  simp [slicePolynomial]

theorem slicePolynomial_degree {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (y : Fin n → ℝ) (d : ℕ) (hP : P.totalDegree ≤ d) :
    (slicePolynomial P y).natDegree ≤ d := by
  apply Polynomial.natDegree_map_le.trans
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_contra hne
  have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k hne
  omega

theorem sliceCoefficient_degree {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (d k : ℕ) (hP : P.totalDegree ≤ d) :
    ((MvPolynomial.finSuccEquiv ℝ n P).coeff k).totalDegree ≤ d := by
  by_cases hz : (MvPolynomial.finSuccEquiv ℝ n P).coeff k = 0
  · simp [hz]
  · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P k hz
    omega

theorem cube_sublevel_eq_fiber {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ) (ε : ℝ) :
    cubeMeasure (n + 1) {y | |MvPolynomial.eval y P| ≤ ε} =
      ((cubeMeasure n).prod volume) {z : (Fin n → ℝ) × ℝ |
        z.2 ∈ Icc (-1) 1 ∧ |(slicePolynomial P z.1).eval z.2| ≤ ε} := by
  have hp : MeasurePreserving
      (fun z : ℝ × (Fin n → ℝ) => Fin.cons z.1 z.2)
      (intervalMeasure.prod (cubeMeasure n)) (cubeMeasure (n + 1)) := by
    simpa only [cubeMeasure, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => intervalMeasure) 0).symm
  have hp' := hp.comp (Measure.measurePreserving_swap (μ := cubeMeasure n) (ν := intervalMeasure))
  have hmeas : MeasurableSet {y : Fin (n + 1) → ℝ | |MvPolynomial.eval y P| ≤ ε} :=
    isClosed_le (MvPolynomial.continuous_eval P).abs continuous_const |>.measurableSet
  have heq := hp'.measure_preimage hmeas.nullMeasurableSet
  have hprod : (cubeMeasure n).prod intervalMeasure =
      ((cubeMeasure n).prod volume).restrict (univ ×ˢ Icc (-1) 1) := by
    simpa only [Measure.restrict_univ, intervalMeasure] using
      (Measure.prod_restrict (μ := cubeMeasure n) (ν := (volume : Measure ℝ))
        univ (Icc (-1) 1))
  rw [hprod, Measure.restrict_apply (hmeas.preimage hp'.measurable)] at heq
  rw [← heq]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Prod.swap,
    Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and, slicePolynomial_eval]
  exact and_comm

/-- Exact quantitative dimension-reduction inequality for the actual box measure. -/
theorem cube_sublevel_split {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (d : ℕ) (hd : 0 < d) (hP : P.totalDegree ≤ d)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (k : ℕ) :
    cubeMeasure (n + 1) {y | |MvPolynomial.eval y P| ≤ ε} ≤
      2 * cubeMeasure n {y | |MvPolynomial.eval y ((MvPolynomial.finSuccEquiv ℝ n P).coeff k)| < η} +
      ENNReal.ofReal ((sublevelConstant d * ε / η) ^ ((d : ℝ)⁻¹)) * 2 ^ n := by
  rw [cube_sublevel_eq_fiber]
  have hcont : Continuous (fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_snd : Continuous (fun z : (Fin n → ℝ) × ℝ => z.2))
    · simpa only [Fin.cons_succ] using (continuous_apply j).comp
        (continuous_fst : Continuous (fun z : (Fin n → ℝ) × ℝ => z.1))
  have hS : MeasurableSet {z : (Fin n → ℝ) × ℝ |
      z.2 ∈ Icc (-1) 1 ∧ |(slicePolynomial P z.1).eval z.2| ≤ ε} := by
    simp only [slicePolynomial_eval]
    exact (isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le ((MvPolynomial.continuous_eval P).comp hcont).abs continuous_const)
      |>.measurableSet
  have hE : MeasurableSet {y : Fin n → ℝ | |(slicePolynomial P y).coeff k| < η} := by
    simp only [slicePolynomial_coeff]
    exact (isOpen_lt (MvPolynomial.continuous_eval _).abs continuous_const).measurableSet
  simpa only [slicePolynomial_coeff, cubeMeasure_univ] using
    polynomial_fiber_sublevel_bound (cubeMeasure n) (slicePolynomial P) d hd
      (fun y => slicePolynomial_degree P y d hP) ε η hε hη k hS hE

/-- The chosen coefficient lower bound passes exactly to one coefficient slice. -/
theorem sliceCoefficient_has_large_coeff {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ)
    (δ : ℝ) (h : ∃ m, δ ≤ |MvPolynomial.coeff m P|) :
    ∃ k m, δ ≤ |MvPolynomial.coeff m ((MvPolynomial.finSuccEquiv ℝ n P).coeff k)| := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m 0, m.tail, ?_⟩
  simpa only [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail] using hm

#print axioms cube_sublevel_split
#print axioms sliceCoefficient_has_large_coeff

end DesertPolynomialSublevel
