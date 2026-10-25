import RHClose.BrandtPlancherelWindow
import RHClose.PolyaPeterssonEdge
import Mathlib.Analysis.InnerProductSpace.Basic

set_option maxHeartbeats 4000000

/-!
# BrandtAllPrimePowerV — extend the Plancherel mass basis to first powers

The existing `BrandtPlancherelWindow` treats exponents at least two. The
von-Mangoldt support also contains first powers. This file joins them to the
same mass-orthogonal family, leaving the known class-number remainder and
the outer-level tower hypotheses separate.
-/

namespace RHClose.BrandtAllPrimePowerV

open RHClose.BrandtMassInner RHClose.BrandtPlancherelWindow
open RHClose.PolyaPeterssonEdge RHClose.PolyaPrimeEnergyLimit
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- The mass pairing of `V_{q^a}` and `V_{r^b}`, where `V_q = T_q` and
`V_{q^a}=T_{q^a}-T_{q^{a-2}}` for `a≥2`. -/
def massInnerVAll (q r a b : ℕ) : ℤ :=
  if a = 1 then
    if b = 1 then (massInner (q ^ a) (r ^ b) : ℤ)
    else (massInner (q ^ a) (r ^ b) : ℤ) - massInner (q ^ a) (r ^ (b - 2))
  else if b = 1 then
    (massInner (q ^ a) (r ^ b) : ℤ) - massInner (q ^ (a - 2)) (r ^ b)
  else massInnerV q r a b

private theorem massInner_comm (m n : ℕ) : massInner m n = massInner n m := by
  unfold massInner
  rw [Nat.gcd_comm, mul_comm]

private theorem massInner_q_Vb_zero {q : ℕ} (hq : q.Prime)
    {b : ℕ} (hb : 2 ≤ b) :
    (massInner q (q ^ b) : ℤ) - massInner q (q ^ (b - 2)) = 0 := by
  by_cases hb2 : b = 2
  · subst b
    have hleft : massInner q (q ^ 2) = 0 := by
      have h := massInner_primePow hq 1 2
      norm_num at h
      simpa using h
    have hright : massInner q (q ^ (2 - 2)) = 0 := by
      have h := massInner_primePow hq 1 0
      norm_num at h
      simpa using h
    simpa [hleft] using hright
  · have hb3 : 3 ≤ b := by omega
    have h := massInner_plancherel_orthogonal hq (a := b) (b := 1) (by omega)
    have hcomm : massInner q (q ^ b) = massInner q (q ^ (b - 2)) := by
      simpa [massInner_comm] using h
    have hcast : (massInner q (q ^ b) : ℤ) = massInner q (q ^ (b - 2)) := by
      exact_mod_cast hcomm
    exact sub_eq_zero.mpr hcast

/-- The first-power norm has the same formula `q^(a-1)+q^a` as the higher
Plancherel vectors. -/
theorem massInnerVAll_self {q : ℕ} (hq : q.Prime) {a : ℕ} (ha : 1 ≤ a) :
    massInnerVAll q q a a = (q : ℤ) ^ (a - 1) + (q : ℤ) ^ a := by
  by_cases h1 : a = 1
  · subst a
    have h := massInner_primePow hq 1 1
    norm_num [Finset.sum_range_succ] at h
    have hcast : (massInner q q : ℤ) = 1 + q := by exact_mod_cast h
    simpa [massInnerVAll] using hcast
  · have ha2 : 2 ≤ a := by omega
    simp [massInnerVAll, h1, massInnerV_self hq ha2]

/-- Same-prime orthogonality now includes `T_q` itself. -/
theorem massInnerVAll_same_prime_zero {q : ℕ} (hq : q.Prime)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    massInnerVAll q q a b = 0 := by
  by_cases ha1 : a = 1
  · by_cases hb1 : b = 1
    · exact (hab (ha1.trans hb1.symm)).elim
    · have hb2 : 2 ≤ b := by omega
      simpa [massInnerVAll, ha1, hb1] using massInner_q_Vb_zero hq hb2
  · have ha2 : 2 ≤ a := by omega
    by_cases hb1 : b = 1
    · have h := massInner_q_Vb_zero hq ha2
      have hcomm :
          (massInner (q ^ a) q : ℤ) - massInner (q ^ (a - 2)) q = 0 := by
        simpa only [massInner_comm] using h
      simpa [massInnerVAll, ha1, hb1] using hcomm
    · have hb2 : 2 ≤ b := by omega
      simpa [massInnerVAll, ha1, hb1] using
        massInnerV_eq_zero_of_ne hq ha2 hb2 hab

private theorem massInner_first_distinct_zero {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (b : ℕ) :
    massInner q (r ^ b) = 0 := by
  have h := massInner_primePow_distinct hq hr hqr 1 b
  norm_num at h
  simpa using h

private theorem massInner_distinct_first_zero {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (a : ℕ) :
    massInner (q ^ a) r = 0 := by
  have h := massInner_primePow_distinct hq hr hqr a 1
  norm_num at h
  simpa using h

/-- Distinct prime-power families are orthogonal, including first powers. -/
theorem massInnerVAll_distinct_primes_zero {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    massInnerVAll q r a b = 0 := by
  by_cases ha1 : a = 1
  · by_cases hb1 : b = 1
    · subst a; subst b
      simpa [massInnerVAll] using massInner_first_distinct_zero hq hr hqr 1
    · have hb2 : 2 ≤ b := by omega
      simp [massInnerVAll, ha1, hb1,
        massInner_first_distinct_zero hq hr hqr]
  · have ha2 : 2 ≤ a := by omega
    by_cases hb1 : b = 1
    · subst b
      simp [massInnerVAll, ha1,
        massInner_distinct_first_zero hq hr hqr]
    · have hb2 : 2 ≤ b := by omega
      simpa [massInnerVAll, ha1, hb1] using
        massInnerV_eq_zero_of_primes_ne hq hr hqr ha2 hb2

/-- Two distinct prime-power labels are orthogonal in the complete
first-and-higher-power Plancherel mass basis. -/
theorem massInnerVAll_zero_of_pair_ne {q r a b : ℕ}
    (hq : q.Prime) (hr : r.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hpair : (q, a) ≠ (r, b)) :
    massInnerVAll q r a b = 0 := by
  by_cases hqr : q = r
  · subst r
    have hab : a ≠ b := by
      intro hab
      exact hpair (by simp [hab])
    exact massInnerVAll_same_prime_zero hq ha hb hab
  · exact massInnerVAll_distinct_primes_zero hq hr hqr ha hb

/-- Hilbert-valued mass Gram on any finite family of prime-power labels. -/
def massVHilbertGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset (ℕ × ℕ)) (v : (ℕ × ℕ) → E) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s,
    ((massInnerVAll i.1 j.1 i.2 j.2 : ℤ) : ℝ) * ⟪v i, v j⟫

/-- No prime-power mass cross terms remain, including those involving
first powers and distinct primes. -/
theorem massVHilbertGram_eq_diagonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset (ℕ × ℕ)) (v : (ℕ × ℕ) → E)
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2) :
    massVHilbertGram s v =
      ∑ i ∈ s, ((i.1 : ℝ) ^ (i.2 - 1) + (i.1 : ℝ) ^ i.2) * ‖v i‖ ^ 2 := by
  classical
  unfold massVHilbertGram
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [massInnerVAll_self (hprime i hi) (hpos i hi)]
    push_cast
    rw [real_inner_self_eq_norm_sq]
  · intro j hj hji
    have hij : (i.1, i.2) ≠ (j.1, j.2) := by
      simpa only [Prod.mk.eta] using (Ne.symm hji)
    have hzero := massInnerVAll_zero_of_pair_ne
      (hprime i hi) (hprime j hj) (hpos i hi) (hpos j hj) hij
    rw [hzero]
    simp
  · exact fun hnot => (hnot hi).elim

/-- The positive mass norm of one prime-power Plancherel vector. -/
def vMassNorm (i : ℕ × ℕ) : ℝ :=
  (i.1 : ℝ) ^ (i.2 - 1) + (i.1 : ℝ) ^ i.2

theorem vMassNorm_pos {i : ℕ × ℕ} (hprime : i.1.Prime)
    (_hpos : 1 ≤ i.2) : 0 < vMassNorm i := by
  unfold vMassNorm
  have hq : (0 : ℝ) < i.1 := by exact_mod_cast hprime.pos
  positivity

theorem one_le_vMassNorm {i : ℕ × ℕ} (hprime : i.1.Prime) :
    1 ≤ vMassNorm i := by
  unfold vMassNorm
  have hq : (1 : ℝ) ≤ i.1 := by exact_mod_cast hprime.one_le
  have hpow : (1 : ℝ) ≤ (i.1 : ℝ) ^ i.2 := one_le_pow₀ hq
  have hfirst : 0 ≤ (i.1 : ℝ) ^ (i.2 - 1) := by positivity
  linarith

/-- Normalize each Hilbert tooth by the square root of its mass norm. -/
def normalizedVEdge {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : (ℕ × ℕ) → E) (i : ℕ × ℕ) : E :=
  (1 / Real.sqrt (vMassNorm i)) • v i

theorem norm_normalizedVEdge_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : (ℕ × ℕ) → E) {i : ℕ × ℕ} (hprime : i.1.Prime) :
    ‖normalizedVEdge v i‖ ≤ ‖v i‖ := by
  have hN : (1 : ℝ) ≤ vMassNorm i := one_le_vMassNorm hprime
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (vMassNorm i) := Real.one_le_sqrt.mpr hN
  have hsqrt0 : 0 < Real.sqrt (vMassNorm i) := lt_of_lt_of_le one_pos hsqrt
  have hscalar : |1 / Real.sqrt (vMassNorm i)| ≤ 1 := by
    rw [abs_of_nonneg (one_div_nonneg.mpr hsqrt0.le)]
    exact (div_le_one hsqrt0).mpr hsqrt
  unfold normalizedVEdge
  rw [norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right hscalar (norm_nonneg (v i))

/-- The normalized complete prime-power mass Gram is literally the sum of
Hilbert tooth norms. -/
theorem massVHilbertGram_normalized_eq_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset (ℕ × ℕ)) (v : (ℕ × ℕ) → E)
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2) :
    massVHilbertGram s (normalizedVEdge v) =
      ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [massVHilbertGram_eq_diagonal s (normalizedVEdge v) hprime hpos]
  apply Finset.sum_congr rfl
  intro i hi
  have hN : 0 < vMassNorm i := vMassNorm_pos (hprime i hi) (hpos i hi)
  have hsqrt : 0 < Real.sqrt (vMassNorm i) := Real.sqrt_pos.2 hN
  simp only [normalizedVEdge, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (one_div_nonneg.mpr hsqrt.le)]
  change vMassNorm i * (1 / Real.sqrt (vMassNorm i) * ‖v i‖) ^ 2 = ‖v i‖ ^ 2
  rw [mul_pow, one_div_pow, Real.sq_sqrt hN.le]
  field_simp

/-- On any finite set of genuine prime-power labels, the normalized Brandt
mass Gram of the *actual Pólya Hilbert edge vectors* is exactly the Pólya
prime energy carried by those teeth. This is the fixed-level mass-side
identification; no Eichler class remainder or cofinal limit is asserted. -/
theorem massVHilbertGram_polyaEdges_eq_primeTerms
    (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    massVHilbertGram s
        (normalizedVEdge (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2))) =
      ∑ i ∈ s, fullWeightedPrimeTerm f (i.1 ^ i.2) := by
  rw [massVHilbertGram_normalized_eq_sum s
    (fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2)) hprime hpos]
  apply Finset.sum_congr rfl
  intro i _
  exact norm_sq_primeEdgeLp f hfc hfs (i.1 ^ i.2)

end

#print axioms RHClose.BrandtAllPrimePowerV.massInnerVAll_self
#print axioms RHClose.BrandtAllPrimePowerV.massInnerVAll_same_prime_zero
#print axioms RHClose.BrandtAllPrimePowerV.massInnerVAll_distinct_primes_zero
#print axioms RHClose.BrandtAllPrimePowerV.massInnerVAll_zero_of_pair_ne
#print axioms RHClose.BrandtAllPrimePowerV.massVHilbertGram_eq_diagonal
#print axioms RHClose.BrandtAllPrimePowerV.massVHilbertGram_normalized_eq_sum
#print axioms RHClose.BrandtAllPrimePowerV.norm_normalizedVEdge_le
#print axioms RHClose.BrandtAllPrimePowerV.massVHilbertGram_polyaEdges_eq_primeTerms
