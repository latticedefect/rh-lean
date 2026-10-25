import RHClose.BrandtSerreTrace
import RHClose.PolyaPeterssonEdge
import RHClose.ClassBoundPolynomial
import RHClose.PolyaWeightedJumpRapidTail

/-!
# BrandtPeterssonEdgeError — a uniform class remainder for Pólya edge vectors

`BrandtSerreTrace` proves fixed-index normalized trace convergence by bounding
the class-number part independently of the level. Here that internal estimate
is made an explicit finite error bound. The remaining moving-support task is
to control its contraction with the `PolyaPeterssonEdge` Hilbert vectors.
Nothing here constructs an Eichler trace tower or proves RH.
-/

namespace RHClose.BrandtPeterssonEdgeError

open RHClose.BrandtSerreTrace RHClose.BrandtMassLink RHClose.BrandtMassInner
open RHClose.BrandtEichlerTrace RHClose.CompleteWaveTraceStitch
open RHClose.InvoluteQToP
open RHClose.GlobalPeterssonLift RHClose.PolyaPeterssonEdge
open RHClose.ClassBoundPolynomial
open Filter
open RiemannHypothesis
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

/-- A level-independent bound on the class part of one Brandt trace product. -/
def classProductBound (m n : ℕ) : ℝ :=
  ∑ d ∈ (Nat.gcd m n).divisors,
    (d : ℝ) * classBound (m * n / d ^ 2)

/-- A coarse polynomial bound; no Kronecker--Hurwitz hypothesis is used. -/
theorem classProductBound_le_poly {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    classProductBound m n ≤
      ((m * n : ℕ) : ℝ) ^ 2 *
        (4 * ((m * n : ℕ) : ℝ) + 1) ^ 2 *
        (8 * ((m * n : ℕ) : ℝ) + 1) := by
  let Q : ℕ := m * n
  let C : ℝ := (4 * (Q : ℝ) + 1) ^ 2 * (8 * Q + 1)
  have hQ : 0 < Q := Nat.mul_pos hm hn
  have hQreal : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm : ∀ d ∈ (Nat.gcd m n).divisors,
      (d : ℝ) * classBound (m * n / d ^ 2) ≤ (Q : ℝ) * C := by
    intro d hd
    have hdg : d ≤ Nat.gcd m n :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hm) (Nat.mem_divisors.mp hd).1
    have hgm : Nat.gcd m n ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)
    have hmQ : m ≤ Q := by
      dsimp [Q]
      have h1 : 1 ≤ n := hn
      nlinarith
    have hdQ : (d : ℝ) ≤ Q := by exact_mod_cast (hdg.trans (hgm.trans hmQ))
    have hNQ : ((m * n / d ^ 2 : ℕ) : ℝ) ≤ Q := by
      exact_mod_cast Nat.div_le_self Q (d ^ 2)
    have hbound := classBound_le_cubic (m * n / d ^ 2)
    have hpoly :
        (4 * ((m * n / d ^ 2 : ℕ) : ℝ) + 1) ^ 2 *
            (8 * ((m * n / d ^ 2 : ℕ) : ℝ) + 1) ≤ C := by
      dsimp [C]
      gcongr
    have hclass : classBound (m * n / d ^ 2) ≤ C := hbound.trans hpoly
    have hclass0 : 0 ≤ classBound (m * n / d ^ 2) := by
      unfold classBound
      apply Finset.sum_nonneg
      intro s _
      split_ifs
      · exact_mod_cast hurwitzClassNumber_nonneg _
      · exact le_rfl
    calc
      (d : ℝ) * classBound (m * n / d ^ 2) ≤
          (Q : ℝ) * classBound (m * n / d ^ 2) :=
        mul_le_mul_of_nonneg_right hdQ hclass0
      _ ≤ (Q : ℝ) * C := mul_le_mul_of_nonneg_left hclass hQreal
  unfold classProductBound
  calc
    (∑ d ∈ (Nat.gcd m n).divisors,
      (d : ℝ) * classBound (m * n / d ^ 2)) ≤
      ∑ _d ∈ (Nat.gcd m n).divisors, (Q : ℝ) * C := by
        apply Finset.sum_le_sum
        exact hterm
    _ ≤ (Q : ℝ) ^ 2 * C := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Nat.gcd m n).divisors.card : ℝ) ≤ Q := by
        exact_mod_cast ((Nat.card_divisors_le_self (Nat.gcd m n)).trans
          ((Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)).trans (by
            change m ≤ m * n
            have h1 : 1 ≤ n := hn
            nlinarith)))
      nlinarith [mul_nonneg hQreal hC]
    _ = _ := by dsimp [Q, C]; ring

/-- A separable form of the same bound, convenient for Hilbert-edge tails. -/
theorem classProductBound_le_pow5 {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    classProductBound m n ≤ 225 * (((m * n : ℕ) : ℝ) ^ 5) := by
  have hQ : (1 : ℝ) ≤ (m * n : ℕ) := by
    exact_mod_cast Nat.mul_pos hm hn
  calc
    classProductBound m n ≤
        (((m * n : ℕ) : ℝ) ^ 2) *
          (4 * ((m * n : ℕ) : ℝ) + 1) ^ 2 *
          (8 * ((m * n : ℕ) : ℝ) + 1) :=
      classProductBound_le_poly hm hn
    _ ≤ (((m * n : ℕ) : ℝ) ^ 2) *
          (5 * ((m * n : ℕ) : ℝ)) ^ 2 *
          (9 * ((m * n : ℕ) : ℝ)) := by
      gcongr <;> linarith
    _ = 225 * (((m * n : ℕ) : ℝ) ^ 5) := by ring

/-- The class-number remainder of a trace product is bounded by
`classProductBound`, with no growth in the outer level. -/
theorem abs_traceProduct_sub_mass_le
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    |waveTraceProduct S m n -
      (((p : ℝ) - 1) / 12) * (massInner m n : ℝ)| ≤
        classProductBound m n := by
  rw [waveTraceProduct_eq_massInner_add_class S hE hm hn hmp hnp]
  simp only [add_sub_cancel_left]
  unfold classProductBound
  calc
    |∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℝ) * classTerm p (m * n / d ^ 2)| ≤
        ∑ d ∈ (Nat.gcd m n).divisors,
          |(d : ℝ) * classTerm p (m * n / d ^ 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (Nat.gcd m n).divisors,
          (d : ℝ) * classBound (m * n / d ^ 2) := by
      apply Finset.sum_le_sum
      intro d _
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      exact mul_le_mul_of_nonneg_left
        (abs_classTerm_le p (m * n / d ^ 2)) (Nat.cast_nonneg d)

/-- The trace Gram error after the standard `(p−1)/12` normalization. -/
def normalizedBrandtError {H p : ℕ} (S : InvolutedHeckeTower H p)
    (m n : ℕ) : ℝ :=
  12 / ((p : ℝ) - 1) * waveTraceProduct S m n -
    (massInner m n : ℝ)

theorem abs_normalizedBrandtError_le
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    |normalizedBrandtError S m n| ≤
      12 / ((p : ℝ) - 1) * classProductBound m n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
  have hden : 0 < (p : ℝ) - 1 := by linarith
  have hfactor : 0 ≤ (12 : ℝ) / ((p : ℝ) - 1) := by positivity
  have hident : normalizedBrandtError S m n =
      (12 / ((p : ℝ) - 1)) *
        (waveTraceProduct S m n - (((p : ℝ) - 1) / 12) * (massInner m n : ℝ)) := by
    unfold normalizedBrandtError
    field_simp [hden.ne']
  rw [hident, abs_mul, abs_of_nonneg hfactor]
  exact mul_le_mul_of_nonneg_left
    (abs_traceProduct_sub_mass_le S hE hm hn hmp hnp) hfactor

/-- The explicit finite error budget when the Brandt trace Gram is paired
with the actual Pólya prime-edge vectors.  The right side is the exact
weighted class-bound contraction still needing a moving-support estimate. -/
theorem abs_edgeError_contraction_le
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    |∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        normalizedBrandtError S m n *
          ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫| ≤
      ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        (12 / ((p : ℝ) - 1) * classProductBound m n) *
          ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ := by
  calc
    _ ≤ ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
          |normalizedBrandtError S m n| *
            ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ :=
      abs_error_contraction_le (primeEdgeLp f hfc hfs)
        (Finset.Ico 1 p) (normalizedBrandtError S)
    _ ≤ ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
          (12 / ((p : ℝ) - 1) * classProductBound m n) *
            ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hm).1
      have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hn).1
      have hmp : Nat.Coprime m p :=
        (S.level_prime.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hm0 (Finset.mem_Ico.mp hm).2)).symm
      have hnp : Nat.Coprime n p :=
        (S.level_prime.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hn0 (Finset.mem_Ico.mp hn).2)).symm
      have hbound := abs_normalizedBrandtError_le S hE hm0 hn0 hmp hnp
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) (norm_nonneg _)

/-- The polynomially weighted `L¹` mass of the Pólya edge vectors below the
outer level. -/
def weightedEdgeMass (f : ℝ → ℝ) (hfc : Continuous f)
    (hfs : HasCompactSupport f) (p : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 p, (n : ℝ) ^ 5 * ‖primeEdgeLp f hfc hfs n‖

/-- A single separable budget for the moving Brandt class error.  Proving
`weightedEdgeMass` uniformly bounded would make the explicit `1/(p−1)`
factor decisive. -/
theorem abs_edgeError_contraction_le_weightedMass
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    |∑ m ∈ Finset.Ico 1 p, ∑ n ∈ Finset.Ico 1 p,
        normalizedBrandtError S m n *
          ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫| ≤
      (2700 / ((p : ℝ) - 1)) * (weightedEdgeMass f hfc hfs p) ^ 2 := by
  have hden : 0 < (p : ℝ) - 1 := by
    have hp : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
    linarith
  have hbase := abs_edgeError_contraction_le S hE f hfc hfs
  refine hbase.trans ?_
  let s := Finset.Ico 1 p
  have hpoint : ∀ m ∈ s, ∀ n ∈ s,
      (12 / ((p : ℝ) - 1) * classProductBound m n) *
          ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ ≤
        (12 / ((p : ℝ) - 1) *
          (225 * (((m * n : ℕ) : ℝ) ^ 5))) *
          ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ := by
    intro m hm n hn
    have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hm).1
    have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hn).1
    have hb := classProductBound_le_pow5 hm0 hn0
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb (by positivity)) (norm_nonneg _))
      (norm_nonneg _)
  calc
    (∑ m ∈ s, ∑ n ∈ s,
        (12 / ((p : ℝ) - 1) * classProductBound m n) *
          ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖) ≤
      ∑ m ∈ s, ∑ n ∈ s,
        (12 / ((p : ℝ) - 1) * (225 * (((m * n : ℕ) : ℝ) ^ 5))) *
          ‖primeEdgeLp f hfc hfs m‖ * ‖primeEdgeLp f hfc hfs n‖ := by
          apply Finset.sum_le_sum
          intro m hm
          apply Finset.sum_le_sum
          intro n hn
          exact hpoint m hm n hn
    _ = (2700 / ((p : ℝ) - 1)) * (weightedEdgeMass f hfc hfs p) ^ 2 := by
      unfold weightedEdgeMass
      dsimp [s]
      simp_rw [Nat.cast_mul, mul_pow]
      rw [sq, Finset.sum_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring

/-- A true moving-support prime-side limit, conditional only on a uniform
polynomially weighted edge-mass bound and the stated Eichler trace towers.
The uniform edge bound is the remaining analytic task for this lemma; this
statement does not construct the towers or the Pólya variance transport. -/
theorem edgeError_tendsto_zero_of_uniform_mass
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k, weightedEdgeMass f hfc hfs (pk k) ≤ B) :
    Tendsto
      (fun k => ∑ m ∈ Finset.Ico 1 (pk k), ∑ n ∈ Finset.Ico 1 (pk k),
        normalizedBrandtError (S k) m n *
          ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫)
      atTop (nhds 0) := by
  have hcast : Tendsto (fun k => (pk k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hden : Tendsto (fun k => (pk k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hcast
  have hfactor : Tendsto (fun k => (2700 : ℝ) / ((pk k : ℝ) - 1))
      atTop (nhds 0) := hden.const_div_atTop 2700
  have hlimit : Tendsto (fun k => (2700 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2)
      atTop (nhds 0) := by simpa using hfactor.mul_const (B ^ 2)
  refine squeeze_zero_norm (a := fun k => (2700 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2) ?_ hlimit
  intro k
  rw [Real.norm_eq_abs]
  have hmass0 : 0 ≤ weightedEdgeMass f hfc hfs (pk k) := by
    unfold weightedEdgeMass
    exact Finset.sum_nonneg fun n _ => by positivity
  have hmassSq : (weightedEdgeMass f hfc hfs (pk k)) ^ 2 ≤ B ^ 2 := by
    nlinarith [hB k]
  have hp1 : (1 : ℝ) < pk k := by exact_mod_cast (S k).level_prime.one_lt
  have hden0 : 0 < (pk k : ℝ) - 1 := by linarith
  have hfactor0 : 0 ≤ (2700 : ℝ) / ((pk k : ℝ) - 1) := by positivity
  exact (abs_edgeError_contraction_le_weightedMass (S k) (hE k) f hfc hfs).trans
    (mul_le_mul_of_nonneg_left hmassSq hfactor0)

/-- The analytic input can be stated as one explicit weighted `L¹` series
of the Pólya edge norms.  The current library proves only the unweighted
square series; this hypothesis is not discharged here. -/
theorem edgeError_tendsto_zero_of_weighted_summable
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hsum : Summable (fun n : ℕ =>
      (n : ℝ) ^ 5 * ‖primeEdgeLp f hfc hfs n‖)) :
    Tendsto
      (fun k => ∑ m ∈ Finset.Ico 1 (pk k), ∑ n ∈ Finset.Ico 1 (pk k),
        normalizedBrandtError (S k) m n *
          ⟪primeEdgeLp f hfc hfs m, primeEdgeLp f hfc hfs n⟫)
      atTop (nhds 0) := by
  let B : ℝ := ∑' n : ℕ, (n : ℝ) ^ 5 * ‖primeEdgeLp f hfc hfs n‖
  have hnn : ∀ n : ℕ,
      0 ≤ (n : ℝ) ^ 5 * ‖primeEdgeLp f hfc hfs n‖ := by
    intro n
    positivity
  have hB0 : 0 ≤ B := tsum_nonneg hnn
  apply edgeError_tendsto_zero_of_uniform_mass S hE hp f hfc hfs B hB0
  intro k
  exact hsum.sum_le_tsum (Finset.Ico 1 (pk k)) (fun n _ => hnn n)

/-- The moving class-number error vanishes for every genuine Pólya window,
conditional on an actual cofinal family of towers satisfying the Eichler
trace formula.  The weighted edge-tail hypothesis is discharged by the
existing Pólya decay, via `PolyaWeightedJumpRapidTail`. -/
theorem edgeError_tendsto_zero_of_eichler_tower
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k => ∑ m ∈ Finset.Ico 1 (pk k), ∑ n ∈ Finset.Ico 1 (pk k),
        normalizedBrandtError (S k) m n *
          ⟪primeEdgeLp f hf.smooth.continuous
              (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) m,
            primeEdgeLp f hf.smooth.continuous
              (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n⟫)
      atTop (nhds 0) :=
  edgeError_tendsto_zero_of_weighted_summable S hE hp f
    hf.smooth.continuous
    (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
    (RHClose.PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm hx hf)

end

#print axioms RHClose.BrandtPeterssonEdgeError.abs_traceProduct_sub_mass_le
#print axioms RHClose.BrandtPeterssonEdgeError.classProductBound_le_poly
#print axioms RHClose.BrandtPeterssonEdgeError.classProductBound_le_pow5
#print axioms RHClose.BrandtPeterssonEdgeError.abs_normalizedBrandtError_le
#print axioms RHClose.BrandtPeterssonEdgeError.abs_edgeError_contraction_le
#print axioms RHClose.BrandtPeterssonEdgeError.abs_edgeError_contraction_le_weightedMass
#print axioms RHClose.BrandtPeterssonEdgeError.edgeError_tendsto_zero_of_uniform_mass
#print axioms RHClose.BrandtPeterssonEdgeError.edgeError_tendsto_zero_of_weighted_summable
#print axioms RHClose.BrandtPeterssonEdgeError.edgeError_tendsto_zero_of_eichler_tower
