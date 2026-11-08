import UnitCompensation

/-! Trace-sign adaptive insertion over the actual complete physical shells.
The first factor acts first. Trace zero chooses the original history.
The identities do not assert a sign, a bound, or a calibration to G/H. -/
noncomputable section
namespace DesertOctavian
open scoped BigOperators

/-- The antipodal permutation of the literal complete shell. -/
def traceShellNeg (n : ℕ) : Equiv.Perm (ShellIndex n) where
  toFun x := ⟨-x.1, (neg_mem_shell n x.1).mpr x.2⟩
  invFun x := ⟨-x.1, (neg_mem_shell n x.1).mpr x.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)

theorem trace_physicalVec_neg (x : VecZ) : physicalVec (-x) = -physicalVec x := by
  simp only [physicalVec, castZ_neg, smul_neg]

theorem trace_star_neg_left (x z : VecR) : star (-x) z = -star x z := by
  simpa only [neg_one_smul] using star_smul_left (-1 : ℝ) x z

theorem trace_star_neg_right (x z : VecR) : star x (-z) = -star x z := by
  simpa only [neg_one_smul] using star_smul_right (-1 : ℝ) x z

theorem trace_leftRotate_neg_left (x z : VecR) : leftRotate (-x) z = -leftRotate x z := by
  have hn : normSq (-x) = normSq x := by
    simpa only [neg_one_smul, neg_one_sq, one_mul] using normSq_smul (-1 : ℝ) x
  simp only [leftRotate, hn, trace_star_neg_left, smul_neg]

theorem trace_leftRotate_neg_right (x z : VecR) : leftRotate x (-z) = -leftRotate x z := by
  simpa only [neg_one_smul] using leftRotate_smul x (-1 : ℝ) z

/-- Scalar coordinate zero of the actual octavian product, not an embedding part. -/
def shellPairTrace {m n : ℕ} (x : ShellIndex m) (z : ShellIndex n) : ℝ :=
  star (physicalVec x.1) (physicalVec z.1) 0

theorem shellPairTrace_neg_first {m n : ℕ} (x : ShellIndex m) (z : ShellIndex n) :
    shellPairTrace (traceShellNeg m x) z = -shellPairTrace x z := by
  change star (physicalVec (-x.1)) (physicalVec z.1) 0 = _
  rw [trace_physicalVec_neg, trace_star_neg_left]
  rfl

/-- Original ordered history: first x, then z. -/
def traceOriginal (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) : ℂ :=
  sphereClock t (sphereRotation (shellRotation n hn z)
    (sphereRotation (shellRotation m hm x) y))

/-- Same history, retaining an internal fixed physical i operation. -/
def traceInserted (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) : ℂ :=
  sphereClock t (sphereRotation (shellRotation n hn z)
    (unitISphere (sphereRotation (shellRotation m hm x) y)))

theorem traceOriginal_neg_first (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) :
    traceOriginal m n hm hn t y (traceShellNeg m x) z =
      traceOriginal m n hm hn t y x z := by
  unfold traceOriginal sphereClock phaseClock sphereFieldNorm
  simp only [unweigh_shellRotation]
  change Complex.exp (Complex.I * ↑(-(t/8) * Real.log
    (fieldNormPoly (leftRotate (physicalVec z.1)
      (leftRotate (physicalVec (-x.1)) (unweigh y)))))) = _
  rw [trace_physicalVec_neg, trace_leftRotate_neg_left, trace_leftRotate_neg_right,
    fieldNormPoly_neg]

theorem traceInserted_neg_first (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) :
    traceInserted m n hm hn t y (traceShellNeg m x) z =
      traceInserted m n hm hn t y x z := by
  unfold traceInserted sphereClock phaseClock sphereFieldNorm
  simp only [unweigh_shellRotation, unweigh_unitISphere]
  change Complex.exp (Complex.I * ↑(-(t/8) * Real.log
    (fieldNormPoly (leftRotate (physicalVec z.1)
      (star unitI (leftRotate (physicalVec (-x.1)) (unweigh y))))))) = _
  rw [trace_physicalVec_neg, trace_leftRotate_neg_left, trace_star_neg_right,
    trace_leftRotate_neg_right, fieldNormPoly_neg]

/-- The tie convention is explicit: zero trace uses the original history. -/
def traceAdaptive (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) : ℂ :=
  if shellPairTrace x z < 0 then traceInserted m n hm hn t y x z
  else traceOriginal m n hm hn t y x z

theorem traceAdaptive_zero (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n)
    (h : shellPairTrace x z = 0) :
    traceAdaptive m n hm hn t y x z = traceOriginal m n hm hn t y x z := by
  simp only [traceAdaptive, h, lt_self_iff_false, if_false]

def traceZeroDefect (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) : ℂ :=
  if shellPairTrace x z = 0 then
    traceInserted m n hm hn t y x z - traceOriginal m n hm hn t y x z else 0

/-- Finite antipodal partition: the negative half has half the off-boundary mass. -/
theorem trace_negative_half {ι : Type*} [Fintype ι] (e : Equiv.Perm ι)
    (τ : ι → ℝ) (D : ι → ℂ) (hτ : ∀ i, τ (e i) = -τ i)
    (hD : ∀ i, D (e i) = D i) :
    (∑ i, if τ i < 0 then D i else 0) =
      (1 / 2 : ℂ) * ((∑ i, D i) - ∑ i, if τ i = 0 then D i else 0) := by
  classical
  have he : (∑ i, if τ i < 0 then D i else 0) =
      ∑ i, if 0 < τ i then D i else 0 := by
    have h := Equiv.sum_comp e (fun i => if τ i < 0 then D i else 0)
    simpa only [hτ, hD, neg_lt_zero] using h.symm
  have hp : (∑ i, if τ i < 0 then D i else 0) +
      (∑ i, if 0 < τ i then D i else 0) +
      (∑ i, if τ i = 0 then D i else 0) = ∑ i, D i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (τ i) 0 with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge (le_of_lt h)]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_ge (le_of_lt h)]
  rw [← he] at hp
  linear_combination (1 / 2 : ℂ) * hp

theorem trace_full_insertion_sum (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceInserted m n hm hn t y x z) =
      ∑ x : ShellIndex m, ∑ z : ShellIndex n, traceOriginal m n hm hn t y x z := by
  apply Finset.sum_congr rfl
  intro x _
  exact shellRotationSum_unitI n hn (sphereClock t) (unitISphere_clock t)
    (sphereRotation (shellRotation m hm x) y)

/-- Universal actual-shell identity, with no enumeration or profile-zero premise. -/
theorem trace_adaptive_boundary (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceAdaptive m n hm hn t y x z) -
      (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceOriginal m n hm hn t y x z) =
      -(1 / 2 : ℂ) * ∑ x : ShellIndex m, ∑ z : ShellIndex n,
        traceZeroDefect m n hm hn t y x z := by
  classical
  let D : ShellIndex m × ShellIndex n → ℂ := fun p =>
    traceInserted m n hm hn t y p.1 p.2 - traceOriginal m n hm hn t y p.1 p.2
  have hh := trace_negative_half ((traceShellNeg m).prodCongr (Equiv.refl (ShellIndex n)))
    (fun p => shellPairTrace p.1 p.2) D
    (fun p => shellPairTrace_neg_first p.1 p.2)
    (fun p => by
      change traceInserted m n hm hn t y (traceShellNeg m p.1) p.2 -
        traceOriginal m n hm hn t y (traceShellNeg m p.1) p.2 = _
      rw [traceInserted_neg_first, traceOriginal_neg_first])
  have hz : ∑ p, D p = 0 := by
    simp only [D, Fintype.sum_prod_type, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (trace_full_insertion_sum m n hm hn t y)
  rw [hz] at hh
  have hfinal : (∑ x : ShellIndex m, ∑ z : ShellIndex n,
      if shellPairTrace x z < 0 then
        traceInserted m n hm hn t y x z - traceOriginal m n hm hn t y x z else 0) =
      -(1 / 2 : ℂ) * ∑ x : ShellIndex m, ∑ z : ShellIndex n,
        traceZeroDefect m n hm hn t y x z := by
    simpa only [Fintype.sum_prod_type, D, traceZeroDefect, zero_sub, mul_neg, neg_mul] using hh
  rw [← hfinal, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : shellPairTrace x z < 0 <;> simp [traceAdaptive, h]

/-- Probability normalization over both literal complete shells. -/
def tracePairAverage (m n : ℕ) (F : ShellIndex m → ShellIndex n → ℂ) : ℂ :=
  ((shell m).card : ℂ)⁻¹ * ((shell n).card : ℂ)⁻¹ * ∑ x, ∑ z, F x z

/-- The original average is exactly the pre-existing probability shell composition. -/
theorem tracePairAverage_original (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    tracePairAverage m n (traceOriginal m n hm hn t y) =
      probabilityShellSum m hm (probabilityShellSum n hn (sphereClock t)) y := by
  simp only [tracePairAverage, probabilityShellSum, rotationSum, traceOriginal,
    ← Finset.mul_sum, mul_assoc]

theorem trace_probability_boundary (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    tracePairAverage m n (traceAdaptive m n hm hn t y) -
      tracePairAverage m n (traceOriginal m n hm hn t y) =
      -(1 / 2 : ℂ) * tracePairAverage m n (traceZeroDefect m n hm hn t y) := by
  unfold tracePairAverage
  rw [← mul_sub, trace_adaptive_boundary]
  ring

/-- Both literal source orders with forward-minus-reverse signs. -/
theorem trace_commutator_boundary (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    ((∑ x : ShellIndex m, ∑ z : ShellIndex n, traceAdaptive m n hm hn t y x z) -
      (∑ z : ShellIndex n, ∑ x : ShellIndex m, traceAdaptive n m hn hm t y z x)) -
    ((∑ x : ShellIndex m, ∑ z : ShellIndex n, traceOriginal m n hm hn t y x z) -
      (∑ z : ShellIndex n, ∑ x : ShellIndex m, traceOriginal n m hn hm t y z x)) =
      -(1 / 2 : ℂ) *
        ((∑ x : ShellIndex m, ∑ z : ShellIndex n, traceZeroDefect m n hm hn t y x z) -
          (∑ z : ShellIndex n, ∑ x : ShellIndex m, traceZeroDefect n m hn hm t y z x)) := by
  linear_combination trace_adaptive_boundary m n hm hn t y -
    trace_adaptive_boundary n m hn hm t y

theorem trace_probability_commutator_boundary (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (tracePairAverage m n (traceAdaptive m n hm hn t y) -
      tracePairAverage n m (traceAdaptive n m hn hm t y)) -
    (tracePairAverage m n (traceOriginal m n hm hn t y) -
      tracePairAverage n m (traceOriginal n m hn hm t y)) =
      -(1 / 2 : ℂ) *
        (tracePairAverage m n (traceZeroDefect m n hm hn t y) -
          tracePairAverage n m (traceZeroDefect n m hn hm t y)) := by
  linear_combination trace_probability_boundary m n hm hn t y -
    trace_probability_boundary n m hn hm t y

/-- External finite weights attach to complete shell-pair indices, never to individual
paths. They may be arbitrary complex values, and heights/inputs may also vary with
the external index. Hence no Mangoldt term, taper, prime power or cutoff is changed. -/
theorem trace_weighted_probability_boundary {ι : Type*} (s : Finset ι)
    (w : ι → ℂ) (m n : ι → ℕ) (hm : ∀ a, 1 ≤ m a) (hn : ∀ a, 1 ≤ n a)
    (t : ι → ℝ) (y : ι → ClockSphere) :
    (∑ a ∈ s, w a * tracePairAverage (m a) (n a)
      (traceAdaptive (m a) (n a) (hm a) (hn a) (t a) (y a))) -
    (∑ a ∈ s, w a * tracePairAverage (m a) (n a)
      (traceOriginal (m a) (n a) (hm a) (hn a) (t a) (y a))) =
      -(1 / 2 : ℂ) * ∑ a ∈ s, w a * tracePairAverage (m a) (n a)
        (traceZeroDefect (m a) (n a) (hm a) (hn a) (t a) (y a)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, trace_probability_boundary]
  ring

/-- The complete signed source obeys the same identity with every external weight. -/
theorem trace_weighted_probability_commutator_boundary {ι : Type*} (s : Finset ι)
    (w : ι → ℂ) (m n : ι → ℕ) (hm : ∀ a, 1 ≤ m a) (hn : ∀ a, 1 ≤ n a)
    (t : ι → ℝ) (y : ι → ClockSphere) :
    (∑ a ∈ s, w a *
      (tracePairAverage (m a) (n a) (traceAdaptive (m a) (n a) (hm a) (hn a) (t a) (y a)) -
        tracePairAverage (n a) (m a) (traceAdaptive (n a) (m a) (hn a) (hm a) (t a) (y a)))) -
    (∑ a ∈ s, w a *
      (tracePairAverage (m a) (n a) (traceOriginal (m a) (n a) (hm a) (hn a) (t a) (y a)) -
        tracePairAverage (n a) (m a) (traceOriginal (n a) (m a) (hn a) (hm a) (t a) (y a)))) =
      -(1 / 2 : ℂ) * ∑ a ∈ s, w a *
        (tracePairAverage (m a) (n a) (traceZeroDefect (m a) (n a) (hm a) (hn a) (t a) (y a)) -
          tracePairAverage (n a) (m a) (traceZeroDefect (n a) (m a) (hn a) (hm a) (t a) (y a))) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, trace_probability_commutator_boundary]
  ring

/-- A linear readout of the two retained values at zero trace. The complex parameter
is a readout coefficient, not a physical path or a quantum-mechanical assumption. -/
def traceAdaptiveTie (θ : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) : ℂ :=
  if shellPairTrace x z = 0 then
    (1 - θ) * traceOriginal m n hm hn t y x z + θ * traceInserted m n hm hn t y x z
  else traceAdaptive m n hm hn t y x z

theorem traceAdaptiveTie_sub (θ : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) (x : ShellIndex m) (z : ShellIndex n) :
    traceAdaptiveTie θ m n hm hn t y x z - traceAdaptive m n hm hn t y x z =
      θ * traceZeroDefect m n hm hn t y x z := by
  by_cases h : shellPairTrace x z = 0
  · simp only [traceAdaptiveTie, traceZeroDefect, h, if_true, traceAdaptive_zero _ _ _ _ _ _ _ _ h]
    ring
  · simp only [traceAdaptiveTie, traceZeroDefect, h, if_false, sub_self, mul_zero]

theorem trace_tie_shift (θ : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceAdaptiveTie θ m n hm hn t y x z) -
      (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceAdaptive m n hm hn t y x z) =
      θ * ∑ x : ShellIndex m, ∑ z : ShellIndex n, traceZeroDefect m n hm hn t y x z := by
  simp only [← Finset.sum_sub_distrib, traceAdaptiveTie_sub, Finset.mul_sum]

/-- Every tie coefficient has an exact complete-shell response. -/
theorem trace_tie_boundary (θ : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceAdaptiveTie θ m n hm hn t y x z) -
      (∑ x : ShellIndex m, ∑ z : ShellIndex n, traceOriginal m n hm hn t y x z) =
      (θ - 1 / 2) * ∑ x : ShellIndex m, ∑ z : ShellIndex n,
        traceZeroDefect m n hm hn t y x z := by
  linear_combination trace_tie_shift θ m n hm hn t y + trace_adaptive_boundary m n hm hn t y

theorem trace_probability_tie_boundary (θ : ℂ) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (t : ℝ) (y : ClockSphere) :
    tracePairAverage m n (traceAdaptiveTie θ m n hm hn t y) -
      tracePairAverage m n (traceOriginal m n hm hn t y) =
      (θ - 1 / 2) * tracePairAverage m n (traceZeroDefect m n hm hn t y) := by
  unfold tracePairAverage
  rw [← mul_sub, trace_tie_boundary]
  ring

theorem trace_probability_tie_commutator_boundary (θ : ℂ) (m n : ℕ)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) (y : ClockSphere) :
    (tracePairAverage m n (traceAdaptiveTie θ m n hm hn t y) -
      tracePairAverage n m (traceAdaptiveTie θ n m hn hm t y)) -
    (tracePairAverage m n (traceOriginal m n hm hn t y) -
      tracePairAverage n m (traceOriginal n m hn hm t y)) =
      (θ - 1 / 2) *
        (tracePairAverage m n (traceZeroDefect m n hm hn t y) -
          tracePairAverage n m (traceZeroDefect n m hn hm t y)) := by
  linear_combination trace_probability_tie_boundary θ m n hm hn t y -
    trace_probability_tie_boundary θ n m hn hm t y

/-- Parameterized readout with every finite external complete-shell-pair weight. -/
theorem trace_weighted_probability_tie_boundary {ι : Type*} (s : Finset ι)
    (θ : ℂ) (w : ι → ℂ) (m n : ι → ℕ) (hm : ∀ a, 1 ≤ m a) (hn : ∀ a, 1 ≤ n a)
    (t : ι → ℝ) (y : ι → ClockSphere) :
    (∑ a ∈ s, w a * tracePairAverage (m a) (n a)
      (traceAdaptiveTie θ (m a) (n a) (hm a) (hn a) (t a) (y a))) -
    (∑ a ∈ s, w a * tracePairAverage (m a) (n a)
      (traceOriginal (m a) (n a) (hm a) (hn a) (t a) (y a))) =
      (θ - 1 / 2) * ∑ a ∈ s, w a * tracePairAverage (m a) (n a)
        (traceZeroDefect (m a) (n a) (hm a) (hn a) (t a) (y a)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, trace_probability_tie_boundary]
  ring

/-- The parameterized signed source preserves every finite external weight. -/
theorem trace_weighted_probability_tie_commutator_boundary {ι : Type*} (s : Finset ι)
    (θ : ℂ) (w : ι → ℂ) (m n : ι → ℕ) (hm : ∀ a, 1 ≤ m a) (hn : ∀ a, 1 ≤ n a)
    (t : ι → ℝ) (y : ι → ClockSphere) :
    (∑ a ∈ s, w a *
      (tracePairAverage (m a) (n a) (traceAdaptiveTie θ (m a) (n a) (hm a) (hn a) (t a) (y a)) -
        tracePairAverage (n a) (m a) (traceAdaptiveTie θ (n a) (m a) (hn a) (hm a) (t a) (y a)))) -
    (∑ a ∈ s, w a *
      (tracePairAverage (m a) (n a) (traceOriginal (m a) (n a) (hm a) (hn a) (t a) (y a)) -
        tracePairAverage (n a) (m a) (traceOriginal (n a) (m a) (hn a) (hm a) (t a) (y a)))) =
      (θ - 1 / 2) * ∑ a ∈ s, w a *
        (tracePairAverage (m a) (n a) (traceZeroDefect (m a) (n a) (hm a) (hn a) (t a) (y a)) -
          tracePairAverage (n a) (m a) (traceZeroDefect (n a) (m a) (hn a) (hm a) (t a) (y a))) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, trace_probability_tie_commutator_boundary]
  ring

end DesertOctavian
