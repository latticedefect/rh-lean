import ActualGate
import CompanionMixture

/-!
The original Mangoldt/taper cosine coefficients do not preserve an unsigned
variance order. This is an actual-weight theorem at cutoff X=3 and arbitrarily
large heights. It is not a counterexample to the RH gate or a theorem identifying
a finite harmonic model with the actual height-dependent return amplitude.
-/
namespace DesertSignedCompression
open scoped BigOperators
noncomputable section

def weightedCorrection (X t : ℝ) (correction : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    DesertTransfer.gateWeight X n * correction n * Real.cos (t*Real.log n)

theorem gateWeight_endpoint_three : DesertTransfer.gateWeight 3 3=0 := by
  have h : Real.log (3:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [DesertTransfer.gateWeight,h]

theorem gateWeight_three_two_pos : 0<DesertTransfer.gateWeight 3 2 := by
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h3 : 0<Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have h23 : Real.log (2:ℝ)<Real.log (3:ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
  have ht : 0<1-Real.log (2:ℝ)/Real.log (3:ℝ) := by
    have := (div_lt_one h3).2 h23
    linarith
  unfold DesertTransfer.gateWeight
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  exact mul_pos (mul_pos h2 (Real.rpow_pos_of_pos (by norm_num) _)) ht

theorem weightedCorrection_three (t : ℝ) (correction : ℕ → ℝ) :
    weightedCorrection 3 t correction =
      DesertTransfer.gateWeight 3 2 * correction 2 * Real.cos (t*Real.log 2) := by
  have hs : Finset.Icc (2:ℕ) 3={2,3} := by decide
  simp [weightedCorrection,hs,gateWeight_endpoint_three]

def positiveHeight (k : ℕ) : ℝ := (k:ℝ)*(2*Real.pi)/Real.log 2

def negativeHeight (k : ℕ) : ℝ := ((k:ℝ)*(2*Real.pi)+Real.pi)/Real.log 2

theorem cos_positiveHeight (k : ℕ) :
    Real.cos (positiveHeight k*Real.log 2)=1 := by
  have h : Real.log (2:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : positiveHeight k*Real.log 2=(k:ℝ)*(2*Real.pi) := by
    unfold positiveHeight
    field_simp
  rw [he]
  exact Real.cos_nat_mul_two_pi k

theorem cos_negativeHeight (k : ℕ) :
    Real.cos (negativeHeight k*Real.log 2)= -1 := by
  have h : Real.log (2:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : negativeHeight k*Real.log 2=(k:ℝ)*(2*Real.pi)+Real.pi := by
    unfold negativeHeight
    field_simp
  rw [he,Real.cos_add_pi,Real.cos_nat_mul_two_pi]

theorem heights_unbounded (T : ℝ) :
    ∃ k : ℕ, T<positiveHeight k ∧ T<negativeHeight k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (T*Real.log 2/(2*Real.pi))
  have hp : 0<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hl : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hk' : T*Real.log 2 < (k:ℝ)*(2*Real.pi) := (div_lt_iff₀ hp).mp hk
  refine ⟨k, ?_, ?_⟩
  · exact (lt_div_iff₀ hl).mpr hk'
  · apply (lt_div_iff₀ hl).mpr
    exact lt_add_of_lt_of_pos hk' Real.pi_pos

/-- Even nonnegative corrections have both signs after inserting the original
cosine coefficients, at heights beyond any prescribed threshold. -/
theorem positive_correction_has_both_signs (correction : ℕ → ℝ)
    (hc : 0<correction 2) (T : ℝ) :
    ∃ tplus tminus : ℝ, T<tplus ∧ T<tminus ∧
      0<weightedCorrection 3 tplus correction ∧ weightedCorrection 3 tminus correction<0 := by
  obtain ⟨k,hp,hn⟩ := heights_unbounded T
  refine ⟨positiveHeight k,negativeHeight k,hp,hn,?_,?_⟩
  · rw [weightedCorrection_three,cos_positiveHeight,mul_one]
    exact mul_pos gateWeight_three_two_pos hc
  · rw [weightedCorrection_three,cos_negativeHeight,mul_neg_one]
    exact neg_neg_of_pos (mul_pos gateWeight_three_two_pos hc)

/-- The variance correction is exactly the difference between the two quadratic
readouts, with all original weights, cutoffs and prime powers retained. -/
theorem quadratic_mixture_gate_defect (X t : ℝ) (w : Fin 3 → ℝ)
    (channel : ℕ → Fin 3 → ℝ) (hw : w 0+w 1+w 2=1) :
    weightedCorrection X t (fun n => DesertCompanion.mix3 w (fun j => (channel n j)^2)) -
      weightedCorrection X t (fun n => (DesertCompanion.mix3 w (channel n))^2) =
      weightedCorrection X t (fun n => DesertCompanion.pairVariance w (channel n)) := by
  unfold weightedCorrection
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have h := DesertCompanion.variance_identity w (channel n) hw
  calc
    _ = DesertTransfer.gateWeight X n *
      (DesertCompanion.mix3 w (fun j => channel n j^2)-(DesertCompanion.mix3 w (channel n))^2) *
        Real.cos (t*Real.log n) := by ring
    _ = _ := by rw [h]

/-- Neither quadratic readout dominates the other at all sufficiently large
heights once the mixture has a positive variance at the prime2 channel. -/
theorem quadratic_mixture_order_reverses (w : Fin 3 → ℝ)
    (channel : ℕ → Fin 3 → ℝ) (hw : w 0+w 1+w 2=1)
    (hvariance : 0<DesertCompanion.pairVariance w (channel 2)) (T : ℝ) :
    ∃ tplus tminus : ℝ, T<tplus ∧ T<tminus ∧
      weightedCorrection 3 tplus (fun n => (DesertCompanion.mix3 w (channel n))^2) <
        weightedCorrection 3 tplus (fun n => DesertCompanion.mix3 w (fun j => channel n j^2)) ∧
      weightedCorrection 3 tminus (fun n => DesertCompanion.mix3 w (fun j => channel n j^2)) <
        weightedCorrection 3 tminus (fun n => (DesertCompanion.mix3 w (channel n))^2) := by
  obtain ⟨tp,tm,htp,htm,hp,hm⟩ := positive_correction_has_both_signs
    (fun n => DesertCompanion.pairVariance w (channel n)) hvariance T
  refine ⟨tp,tm,htp,htm,?_,?_⟩
  · rw [← quadratic_mixture_gate_defect 3 tp w channel hw] at hp
    linarith
  · rw [← quadratic_mixture_gate_defect 3 tm w channel hw] at hm
    linarith

/-- The actual original cosine gate itself changes sign at cutoff3; this is
compatible with its logarithmic upper bound and does not refute that bound. -/
theorem originalMangoldtGate_three (t : ℝ) :
    DesertOctavian.originalMangoldtGate 3 t =
      weightedCorrection 3 t (fun _ => 1) := by
  simp [DesertOctavian.originalMangoldtGate,weightedCorrection]

/-- Exact positive p=2 variance in the recorded companion formula. -/
def companionVarianceAtTwo (alpha : ℝ) : ℝ :=
  DesertCompanion.companionValue 271386688 145800 (-72) alpha + 2^35-alpha^2

theorem companionVarianceAtTwo_pos (alpha : ℝ)
    (ha : 5*alpha^2-252384*alpha-3246704640=0) (hbound : -10627≤alpha) :
    0<companionVarianceAtTwo alpha := by
  have h := DesertCompanion.prime_two_defect_neg alpha ha hbound
  unfold companionVarianceAtTwo
  linarith

#print axioms gateWeight_endpoint_three
#print axioms gateWeight_three_two_pos
#print axioms weightedCorrection_three
#print axioms cos_positiveHeight
#print axioms cos_negativeHeight
#print axioms heights_unbounded
#print axioms positive_correction_has_both_signs
#print axioms quadratic_mixture_gate_defect
#print axioms quadratic_mixture_order_reverses
#print axioms originalMangoldtGate_three
#print axioms companionVarianceAtTwo_pos
end
end DesertSignedCompression
