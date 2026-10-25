import RHClose.BrandtAllPrimePowerV
import RHClose.BrandtPeterssonEdgeError
import RHClose.PrimePowerLabelSupport

/-!
# BrandtVEdgeTrace — the actual trace-product split in the full V basis

This is the finite join between the normalized prime-power mass basis and
the Brandt class-error bound. `V_q=T_q`; for exponent at least two,
`V_{q^a}=T_{q^a}-T_{q^{a-2}}`. The product trace has the already-proved
diagonal mass term plus a signed combination of the raw class errors.
The moving-support limit of that signed combination is not asserted here.
-/

namespace RHClose.BrandtVEdgeTrace

open RHClose.BrandtAllPrimePowerV RHClose.BrandtPeterssonEdgeError
open RHClose.BrandtMassInner RHClose.CompleteWaveTraceStitch
open RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.BrandtEichlerTrace
open RHClose.PolyaPeterssonEdge RHClose.PolyaPrimeEnergyLimit
open RHClose.PrimePowerLabelSupport
open MeasureTheory
open Filter
open RiemannHypothesis
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section

/-- The trace pairing of two Plancherel prime-power teeth. -/
def vTraceProduct {H p : ℕ} (S : InvolutedHeckeTower H p)
    (q r a b : ℕ) : ℝ :=
  if a = 1 then
    if b = 1 then waveTraceProduct S (q ^ a) (r ^ b)
    else waveTraceProduct S (q ^ a) (r ^ b) -
      waveTraceProduct S (q ^ a) (r ^ (b - 2))
  else if b = 1 then
    waveTraceProduct S (q ^ a) (r ^ b) -
      waveTraceProduct S (q ^ (a - 2)) (r ^ b)
  else
    waveTraceProduct S (q ^ a) (r ^ b) -
      waveTraceProduct S (q ^ a) (r ^ (b - 2)) -
      waveTraceProduct S (q ^ (a - 2)) (r ^ b) +
      waveTraceProduct S (q ^ (a - 2)) (r ^ (b - 2))

/-- The actual Hecke operator represented by a prime-power Plancherel tooth. -/
def vHeckeMatrix {H p : ℕ} (S : InvolutedHeckeTower H p)
    (q a : ℕ) : Matrix (Fin H) (Fin H) ℝ :=
  if a = 1 then realHeckeMatrix S q
  else realHeckeMatrix S (q ^ a) - realHeckeMatrix S (q ^ (a - 2))

/-- The signed trace definition above is literally the trace of the product
of two actual Plancherel Hecke operators. -/
theorem vTraceProduct_eq_trace_mul
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (q r a b : ℕ) :
    vTraceProduct S q r a b =
      Matrix.trace (vHeckeMatrix S q a * vHeckeMatrix S r b) := by
  by_cases ha1 : a = 1 <;> by_cases hb1 : b = 1 <;>
    simp [vTraceProduct, vHeckeMatrix, waveTraceProduct,
      ha1, hb1, Matrix.sub_mul, Matrix.mul_sub]
  all_goals ring

/-- The same signed combination of normalized raw Brandt class errors. -/
def vClassError {H p : ℕ} (S : InvolutedHeckeTower H p)
    (q r a b : ℕ) : ℝ :=
  if a = 1 then
    if b = 1 then normalizedBrandtError S (q ^ a) (r ^ b)
    else normalizedBrandtError S (q ^ a) (r ^ b) -
      normalizedBrandtError S (q ^ a) (r ^ (b - 2))
  else if b = 1 then
    normalizedBrandtError S (q ^ a) (r ^ b) -
      normalizedBrandtError S (q ^ (a - 2)) (r ^ b)
  else
    normalizedBrandtError S (q ^ a) (r ^ b) -
      normalizedBrandtError S (q ^ a) (r ^ (b - 2)) -
      normalizedBrandtError S (q ^ (a - 2)) (r ^ b) +
      normalizedBrandtError S (q ^ (a - 2)) (r ^ (b - 2))

/-- Exact finite mass/class split for the complete first-and-higher-power
Plancherel basis. No trace formula is needed for this algebraic identity. -/
theorem normalized_vTraceProduct_eq_mass_add_error
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (q r a b : ℕ) :
    12 / ((p : ℝ) - 1) * vTraceProduct S q r a b =
      (massInnerVAll q r a b : ℝ) + vClassError S q r a b := by
  by_cases ha : a = 1 <;> by_cases hb : b = 1 <;>
    simp [vTraceProduct, vClassError, massInnerVAll,
      RHClose.BrandtPlancherelWindow.massInnerV,
      normalizedBrandtError, ha, hb] <;> ring_nf

/-- Exact finite assembly: the normalized trace Gram of actual Plancherel
Hecke operators, tested on the Pólya edge vectors, is the Pólya prime-tooth
packing plus one explicit signed class-error contraction. -/
theorem normalized_vTraceGram_polyaEdges_eq_primeTerms_add_error
    {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hpos : ∀ i ∈ s, 1 ≤ i.2)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
     let v := normalizedVEdge e
     ∑ i ∈ s, ∑ j ∈ s,
       (12 / ((p : ℝ) - 1) * vTraceProduct S i.1 j.1 i.2 j.2) *
         ⟪v i, v j⟫) =
      (∑ i ∈ s, fullWeightedPrimeTerm f (i.1 ^ i.2)) +
        (let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
         let v := normalizedVEdge e
         ∑ i ∈ s, ∑ j ∈ s,
           vClassError S i.1 j.1 i.2 j.2 * ⟪v i, v j⟫) := by
  let e : (ℕ × ℕ) → Lp ℝ 2 (volume : Measure ℝ) :=
    fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  dsimp only
  calc
    (∑ i ∈ s, ∑ j ∈ s,
      (12 / ((p : ℝ) - 1) * vTraceProduct S i.1 j.1 i.2 j.2) *
        ⟪v i, v j⟫) =
      ∑ i ∈ s, ∑ j ∈ s,
        (((massInnerVAll i.1 j.1 i.2 j.2 : ℤ) : ℝ) * ⟪v i, v j⟫ +
          vClassError S i.1 j.1 i.2 j.2 * ⟪v i, v j⟫) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [normalized_vTraceProduct_eq_mass_add_error]
        ring
    _ = massVHilbertGram s v +
        ∑ i ∈ s, ∑ j ∈ s,
          vClassError S i.1 j.1 i.2 j.2 * ⟪v i, v j⟫ := by
        unfold massVHilbertGram
        simp_rw [Finset.sum_add_distrib]
    _ = (∑ i ∈ s, fullWeightedPrimeTerm f (i.1 ^ i.2)) +
        ∑ i ∈ s, ∑ j ∈ s,
          vClassError S i.1 j.1 i.2 j.2 * ⟪v i, v j⟫ := by
        rw [show massVHilbertGram s v =
          ∑ i ∈ s, fullWeightedPrimeTerm f (i.1 ^ i.2) by
            simpa [v, e] using
              massVHilbertGram_polyaEdges_eq_primeTerms s hprime hpos f hfc hfs]

private theorem abs_raw_error_le_top
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    {q r a b e t : ℕ} (hq : q.Prime) (hr : r.Prime)
    (he : e ≤ a) (ht : t ≤ b)
    (hqa : q ^ a < p) (hrb : r ^ b < p) :
    |normalizedBrandtError S (q ^ e) (r ^ t)| ≤
      (12 / ((p : ℝ) - 1)) *
        (225 * (((q ^ a * r ^ b : ℕ) : ℝ) ^ 5)) := by
  have hqe : 0 < q ^ e := pow_pos hq.pos _
  have hrt : 0 < r ^ t := pow_pos hr.pos _
  have hqea : q ^ e ≤ q ^ a := Nat.pow_le_pow_right hq.pos he
  have hrbt : r ^ t ≤ r ^ b := Nat.pow_le_pow_right hr.pos ht
  have hqep : q ^ e < p := lt_of_le_of_lt hqea hqa
  have hrtp : r ^ t < p := lt_of_le_of_lt hrbt hrb
  have hcopq : Nat.Coprime (q ^ e) p :=
    (S.level_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hqe hqep)).symm
  have hcopr : Nat.Coprime (r ^ t) p :=
    (S.level_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hrt hrtp)).symm
  have hbase := abs_normalizedBrandtError_le S hE hqe hrt hcopq hcopr
  have hpoly := classProductBound_le_pow5 hqe hrt
  have hQ : (q ^ e * r ^ t : ℕ) ≤ q ^ a * r ^ b :=
    Nat.mul_le_mul hqea hrbt
  have hQreal : (((q ^ e * r ^ t : ℕ) : ℝ)) ≤ (q ^ a * r ^ b : ℕ) := by
    exact_mod_cast hQ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
  have hfactor : 0 ≤ (12 : ℝ) / ((p : ℝ) - 1) := by
    have hden : 0 < (p : ℝ) - 1 := by linarith
    positivity
  calc
    |normalizedBrandtError S (q ^ e) (r ^ t)| ≤
        (12 / ((p : ℝ) - 1)) * classProductBound (q ^ e) (r ^ t) := hbase
    _ ≤ (12 / ((p : ℝ) - 1)) *
          (225 * (((q ^ e * r ^ t : ℕ) : ℝ) ^ 5)) :=
      mul_le_mul_of_nonneg_left hpoly hfactor
    _ ≤ (12 / ((p : ℝ) - 1)) *
          (225 * (((q ^ a * r ^ b : ℕ) : ℝ) ^ 5)) := by
      gcongr

private theorem abs_four_term_le (F w x y z : ℝ)
    (hw : |w| ≤ F) (hx : |x| ≤ F) (hy : |y| ≤ F) (hz : |z| ≤ F) :
    |w - x - y + z| ≤ 4 * F := by
  have h1 : |w - x| ≤ |w| + |x| := by
    simpa using abs_sub_le w 0 x
  have h2 : |w - x - y| ≤ |w - x| + |y| := by
    simpa using abs_sub_le (w - x) 0 y
  have h3 : |w - x - y + z| ≤ |w - x - y| + |z| := abs_add_le _ _
  linarith

/-- Every V-basis class error is bounded by at most four raw Brandt class
errors, uniformly on teeth below the outer prime level. -/
theorem abs_vClassError_le
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqa : q ^ a < p) (hrb : r ^ b < p) :
    |vClassError S q r a b| ≤
      4 * ((12 / ((p : ℝ) - 1)) *
        (225 * (((q ^ a * r ^ b : ℕ) : ℝ) ^ 5))) := by
  let F : ℝ := (12 / ((p : ℝ) - 1)) *
    (225 * (((q ^ a * r ^ b : ℕ) : ℝ) ^ 5))
  have hF : 0 ≤ F := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
    have hden : 0 < (p : ℝ) - 1 := by linarith
    dsimp [F]
    positivity
  have hraw : ∀ e t : ℕ, e ≤ a → t ≤ b →
      |normalizedBrandtError S (q ^ e) (r ^ t)| ≤ F := by
    intro e t he ht
    exact abs_raw_error_le_top S hE hq hr he ht hqa hrb
  by_cases ha1 : a = 1
  · by_cases hb1 : b = 1
    · simpa [vClassError, ha1, hb1, F] using
        (le_trans (hraw a b le_rfl le_rfl) (by linarith : F ≤ 4 * F))
    · have h1 := hraw a b le_rfl le_rfl
      have h2 := hraw a (b - 2) le_rfl (Nat.sub_le _ _)
      have hdiff : |normalizedBrandtError S (q ^ a) (r ^ b) -
          normalizedBrandtError S (q ^ a) (r ^ (b - 2))| ≤ 2 * F := by
        have ht : |normalizedBrandtError S (q ^ a) (r ^ b) -
            normalizedBrandtError S (q ^ a) (r ^ (b - 2))| ≤
            |normalizedBrandtError S (q ^ a) (r ^ b)| +
              |normalizedBrandtError S (q ^ a) (r ^ (b - 2))| := by
          simpa using abs_sub_le
            (normalizedBrandtError S (q ^ a) (r ^ b)) 0
            (normalizedBrandtError S (q ^ a) (r ^ (b - 2)))
        linarith
      simpa [vClassError, ha1, hb1, F] using
        (le_trans hdiff (by linarith : 2 * F ≤ 4 * F))
  · by_cases hb1 : b = 1
    · have h1 := hraw a b le_rfl le_rfl
      have h2 := hraw (a - 2) b (Nat.sub_le _ _) le_rfl
      have hdiff : |normalizedBrandtError S (q ^ a) (r ^ b) -
          normalizedBrandtError S (q ^ (a - 2)) (r ^ b)| ≤ 2 * F := by
        have ht : |normalizedBrandtError S (q ^ a) (r ^ b) -
            normalizedBrandtError S (q ^ (a - 2)) (r ^ b)| ≤
            |normalizedBrandtError S (q ^ a) (r ^ b)| +
              |normalizedBrandtError S (q ^ (a - 2)) (r ^ b)| := by
          simpa using abs_sub_le
            (normalizedBrandtError S (q ^ a) (r ^ b)) 0
            (normalizedBrandtError S (q ^ (a - 2)) (r ^ b))
        linarith
      simpa [vClassError, ha1, hb1, F] using
        (le_trans hdiff (by linarith : 2 * F ≤ 4 * F))
    · have h1 := hraw a b le_rfl le_rfl
      have h2 := hraw a (b - 2) le_rfl (Nat.sub_le _ _)
      have h3 := hraw (a - 2) b (Nat.sub_le _ _) le_rfl
      have h4 := hraw (a - 2) (b - 2) (Nat.sub_le _ _) (Nat.sub_le _ _)
      simpa [vClassError, ha1, hb1, F] using abs_four_term_le F
        (normalizedBrandtError S (q ^ a) (r ^ b))
        (normalizedBrandtError S (q ^ a) (r ^ (b - 2)))
        (normalizedBrandtError S (q ^ (a - 2)) (r ^ b))
        (normalizedBrandtError S (q ^ (a - 2)) (r ^ (b - 2)))
        h1 h2 h3 h4

/-- The finite class-error contraction on the normalized V-basis Pólya
edges has one separable polynomial-weight budget. -/
theorem abs_vClassError_polyaEdges_boundedMultiplier_le
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hlevel : ∀ i ∈ s, i.1 ^ i.2 < p)
    (K : (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, |K i j| ≤ 1)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
     let v := normalizedVEdge e
     |∑ i ∈ s, ∑ j ∈ s,
        (K i j * vClassError S i.1 j.1 i.2 j.2) * ⟪v i, v j⟫|) ≤
      (10800 / ((p : ℝ) - 1)) *
        (∑ i ∈ s, ((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 *
          ‖primeEdgeLp f hfc hfs (i.1 ^ i.2)‖) ^ 2 := by
  let e : (ℕ × ℕ) → Lp ℝ 2 (volume : Measure ℝ) :=
    fun i => primeEdgeLp f hfc hfs (i.1 ^ i.2)
  let v := normalizedVEdge e
  dsimp only
  have hp1 : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
  have hden : 0 < (p : ℝ) - 1 := by linarith
  have hpoint : ∀ i ∈ s, ∀ j ∈ s,
      |K i j * vClassError S i.1 j.1 i.2 j.2| * ‖v i‖ * ‖v j‖ ≤
        (10800 / ((p : ℝ) - 1) *
          (((i.1 ^ i.2 * j.1 ^ j.2 : ℕ) : ℝ) ^ 5)) *
          ‖e i‖ * ‖e j‖ := by
    intro i hi j hj
    have herr := abs_vClassError_le S hE (hprime i hi) (hprime j hj)
      (hlevel i hi) (hlevel j hj)
    have hvi := norm_normalizedVEdge_le e (hprime i hi)
    have hvj := norm_normalizedVEdge_le e (hprime j hj)
    have hF : 0 ≤ (10800 / ((p : ℝ) - 1) *
        (((i.1 ^ i.2 * j.1 ^ j.2 : ℕ) : ℝ) ^ 5)) := by positivity
    have hbound : |vClassError S i.1 j.1 i.2 j.2| ≤
        10800 / ((p : ℝ) - 1) *
          (((i.1 ^ i.2 * j.1 ^ j.2 : ℕ) : ℝ) ^ 5) := by
      convert herr using 1
      ring
    have hmultiplier : |K i j * vClassError S i.1 j.1 i.2 j.2| ≤
        |vClassError S i.1 j.1 i.2 j.2| := by
      rw [abs_mul]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hK i hi j hj)
          (abs_nonneg (vClassError S i.1 j.1 i.2 j.2))
    calc
      |K i j * vClassError S i.1 j.1 i.2 j.2| * ‖v i‖ * ‖v j‖ ≤
          |vClassError S i.1 j.1 i.2 j.2| * ‖v i‖ * ‖v j‖ := by
        gcongr
      _ ≤
          (10800 / ((p : ℝ) - 1) *
            (((i.1 ^ i.2 * j.1 ^ j.2 : ℕ) : ℝ) ^ 5)) *
            ‖v i‖ * ‖v j‖ := by
        gcongr
      _ ≤ (10800 / ((p : ℝ) - 1) *
            (((i.1 ^ i.2 * j.1 ^ j.2 : ℕ) : ℝ) ^ 5)) *
            ‖e i‖ * ‖e j‖ := by
        gcongr
  have hbase := RHClose.GlobalPeterssonLift.abs_error_contraction_le
    v s (fun i j => K i j * vClassError S i.1 j.1 i.2 j.2)
  refine hbase.trans ?_
  calc
    (∑ i ∈ s, ∑ j ∈ s,
      |K i j * vClassError S i.1 j.1 i.2 j.2| * ‖v i‖ * ‖v j‖) ≤
      ∑ i ∈ s, ∑ j ∈ s,
        (10800 / ((p : ℝ) - 1) *
          (((i.1 ^ i.2 * j.1 ^ j.2 : ℕ) : ℝ) ^ 5)) *
          ‖e i‖ * ‖e j‖ := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact hpoint i hi j hj
    _ = (10800 / ((p : ℝ) - 1)) *
        (∑ i ∈ s, ((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 * ‖e i‖) ^ 2 := by
      simp_rw [Nat.cast_mul, mul_pow]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The original untwisted estimate is the constant-one multiplier case. -/
theorem abs_vClassError_polyaEdges_le
    {H p : ℕ} (S : InvolutedHeckeTower H p) (hE : EichlerTraceTower S)
    (s : Finset (ℕ × ℕ))
    (hprime : ∀ i ∈ s, i.1.Prime)
    (hlevel : ∀ i ∈ s, i.1 ^ i.2 < p)
    (f : ℝ → ℝ) (hfc : Continuous f) (hfs : HasCompactSupport f) :
    (let e := fun i : ℕ × ℕ => primeEdgeLp f hfc hfs (i.1 ^ i.2)
     let v := normalizedVEdge e
     |∑ i ∈ s, ∑ j ∈ s,
        vClassError S i.1 j.1 i.2 j.2 * ⟪v i, v j⟫|) ≤
      (10800 / ((p : ℝ) - 1)) *
        (∑ i ∈ s, ((i.1 ^ i.2 : ℕ) : ℝ) ^ 5 *
          ‖primeEdgeLp f hfc hfs (i.1 ^ i.2)‖) ^ 2 := by
  simpa only [one_mul] using
    abs_vClassError_polyaEdges_boundedMultiplier_le S hE s hprime hlevel
      (fun _ _ => 1) (by intro i hi j hj; norm_num) f hfc hfs

/-- The moving V-basis class-error contraction vanishes on the actual
Pólya edge vectors. The arithmetic inputs are a cofinal Eichler trace tower
and an injectively indexed finite set of prime-power teeth at each level.
The analytic rapid-tail estimate is already proved in the tree. -/
theorem vClassError_boundedMultiplier_tendsto_zero_of_eichler_tower
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : ℕ → Finset (ℕ × ℕ))
    (hprime : ∀ k i, i ∈ s k → i.1.Prime)
    (hlevel : ∀ k i, i ∈ s k → i.1 ^ i.2 < pk k)
    (hinj : ∀ k i, i ∈ s k → ∀ j, j ∈ s k →
      i.1 ^ i.2 = j.1 ^ j.2 → i = j)
    (K : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ)
    (hK : ∀ k i, i ∈ s k → ∀ j, j ∈ s k → |K k i j| ≤ 1)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        let v := normalizedVEdge e
        ∑ i ∈ s k, ∑ j ∈ s k,
          (K k i j * vClassError (S k) i.1 j.1 i.2 j.2) * ⟪v i, v j⟫)
      atTop (nhds 0) := by
  let e : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n =>
    primeEdgeLp f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) n
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ 5 * ‖e n‖
  have hsum : Summable w :=
    RHClose.PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm hx hf
  let B : ℝ := ∑' n : ℕ, w n
  have hnn : ∀ n, 0 ≤ w n := fun n => by dsimp [w]; positivity
  have hB0 : 0 ≤ B := tsum_nonneg hnn
  have hcast : Tendsto (fun k => (pk k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hden : Tendsto (fun k => (pk k : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hcast
  have hfactor : Tendsto (fun k => (10800 : ℝ) / ((pk k : ℝ) - 1))
      atTop (nhds 0) := hden.const_div_atTop 10800
  have hlimit : Tendsto (fun k => (10800 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2)
      atTop (nhds 0) := by simpa using hfactor.mul_const (B ^ 2)
  refine squeeze_zero_norm (a := fun k => (10800 : ℝ) / ((pk k : ℝ) - 1) * B ^ 2) ?_ hlimit
  intro k
  rw [Real.norm_eq_abs]
  have hmass : (∑ i ∈ s k, w (i.1 ^ i.2)) ≤ B := by
    have himg : (∑ i ∈ s k, w (i.1 ^ i.2)) =
        ∑ n ∈ (s k).image (fun i => i.1 ^ i.2), w n := by
      rw [Finset.sum_image (fun i hi j hj h => hinj k i hi j hj h)]
    rw [himg]
    exact hsum.sum_le_tsum _ (fun n _ => hnn n)
  have hmass0 : 0 ≤ ∑ i ∈ s k, w (i.1 ^ i.2) :=
    Finset.sum_nonneg fun i _ => hnn _
  have hmassSq : (∑ i ∈ s k, w (i.1 ^ i.2)) ^ 2 ≤ B ^ 2 := by
    nlinarith
  have hp1 : (1 : ℝ) < pk k := by exact_mod_cast (S k).level_prime.one_lt
  have hfactor0 : 0 ≤ (10800 : ℝ) / ((pk k : ℝ) - 1) := by
    have hden0 : 0 < (pk k : ℝ) - 1 := by linarith
    positivity
  have hfinite := abs_vClassError_polyaEdges_boundedMultiplier_le (S k) (hE k) (s k)
    (hprime k) (hlevel k) (K k) (hK k) f hf.smooth.continuous
    (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
  have hfin :
      |∑ i ∈ s k, ∑ j ∈ s k,
          (K k i j * vClassError (S k) i.1 j.1 i.2 j.2) *
            ⟪normalizedVEdge (fun i : ℕ × ℕ => e (i.1 ^ i.2)) i,
              normalizedVEdge (fun i : ℕ × ℕ => e (i.1 ^ i.2)) j⟫| ≤
        (10800 / ((pk k : ℝ) - 1)) *
          (∑ i ∈ s k, w (i.1 ^ i.2)) ^ 2 := by
    simpa [e, w] using hfinite
  exact hfin.trans (mul_le_mul_of_nonneg_left hmassSq hfactor0)

/-- Preserve the original API for the untwisted class contraction. -/
theorem vClassError_tendsto_zero_of_eichler_tower
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : ℕ → Finset (ℕ × ℕ))
    (hprime : ∀ k i, i ∈ s k → i.1.Prime)
    (hlevel : ∀ k i, i ∈ s k → i.1 ^ i.2 < pk k)
    (hinj : ∀ k i, i ∈ s k → ∀ j, j ∈ s k →
      i.1 ^ i.2 = j.1 ^ j.2 → i = j)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        let v := normalizedVEdge e
        ∑ i ∈ s k, ∑ j ∈ s k,
          vClassError (S k) i.1 j.1 i.2 j.2 * ⟪v i, v j⟫)
      atTop (nhds 0) := by
  simpa only [one_mul] using
    vClassError_boundedMultiplier_tendsto_zero_of_eichler_tower S hE hp s
      hprime hlevel hinj (fun _ _ _ => 1)
      (by intro k i hi j hj; norm_num) hx hf

/-- The normalized trace Gram of the actual prime-power V-operators
approaches the Pólya prime packing on the same moving support.  The only
arithmetic assumptions are the supplied cofinal Eichler towers and a
nonduplicating prime-power label family below each level. -/
theorem normalized_vTraceGram_sub_primeTerms_tendsto_zero
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    (s : ℕ → Finset (ℕ × ℕ))
    (hprime : ∀ k i, i ∈ s k → i.1.Prime)
    (hpos : ∀ k i, i ∈ s k → 1 ≤ i.2)
    (hlevel : ∀ k i, i ∈ s k → i.1 ^ i.2 < pk k)
    (hinj : ∀ k i, i ∈ s k → ∀ j, j ∈ s k →
      i.1 ^ i.2 = j.1 ^ j.2 → i = j)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        let v := normalizedVEdge e
        (∑ i ∈ s k, ∑ j ∈ s k,
          (12 / ((pk k : ℝ) - 1) *
            vTraceProduct (S k) i.1 j.1 i.2 j.2) * ⟪v i, v j⟫) -
          ∑ i ∈ s k, fullWeightedPrimeTerm f (i.1 ^ i.2))
      atTop (nhds 0) := by
  have hpoint :
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        let v := normalizedVEdge e
        (∑ i ∈ s k, ∑ j ∈ s k,
          (12 / ((pk k : ℝ) - 1) *
            vTraceProduct (S k) i.1 j.1 i.2 j.2) * ⟪v i, v j⟫) -
          ∑ i ∈ s k, fullWeightedPrimeTerm f (i.1 ^ i.2)) =
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        let v := normalizedVEdge e
        ∑ i ∈ s k, ∑ j ∈ s k,
          vClassError (S k) i.1 j.1 i.2 j.2 * ⟪v i, v j⟫) := by
    funext k
    have h := normalized_vTraceGram_polyaEdges_eq_primeTerms_add_error
      (S k) (s k) (hprime k) (hpos k) f hf.smooth.continuous
      (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
    dsimp at h ⊢
    linarith
  rw [hpoint]
  exact vClassError_tendsto_zero_of_eichler_tower S hE hp s
    hprime hlevel hinj hx hf

/-- **Complete prime-energy side of the normalized V-window, conditional on
a genuine cofinal Eichler trace family.** Every von-Mangoldt prime power below
the outer level is included exactly once. The limit is the full Pólya prime
energy, not merely a fixed-support or numerical proxy. This theorem does not
construct the family or identify the archimedean/horizon and variance legs. -/
theorem normalized_vTraceGram_tendsto_fullPrime
    {Hk pk : ℕ → ℕ} (S : ∀ k, InvolutedHeckeTower (Hk k) (pk k))
    (hE : ∀ k, EichlerTraceTower (S k))
    (hp : Tendsto pk atTop atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f) :
    Tendsto
      (fun k =>
        let e := fun i : ℕ × ℕ => primeEdgeLp f hf.smooth.continuous
          (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf)
          (i.1 ^ i.2)
        let v := normalizedVEdge e
        ∑ i ∈ primePowerLabels (pk k),
          ∑ j ∈ primePowerLabels (pk k),
            (12 / ((pk k : ℝ) - 1) *
              vTraceProduct (S k) i.1 j.1 i.2 j.2) * ⟪v i, v j⟫)
      atTop (nhds (fullWeightedPrimeEnergy f)) := by
  let s : ℕ → Finset (ℕ × ℕ) := fun k => primePowerLabels (pk k)
  have hprime : ∀ k i, i ∈ s k → i.1.Prime := by
    intro k i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.1
  have hpos : ∀ k i, i ∈ s k → 1 ≤ i.2 := by
    intro k i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.1
  have hlevel : ∀ k i, i ∈ s k → i.1 ^ i.2 < pk k := by
    intro k i hi
    exact (mem_primePowerLabels_iff.mp hi).2.2.2.2
  have hinj : ∀ k i, i ∈ s k → ∀ j, j ∈ s k →
      i.1 ^ i.2 = j.1 ^ j.2 → i = j := by
    intro k i hi j hj heq
    exact primePowerLabels_injective (pk k) hi hj heq
  have hdiff := normalized_vTraceGram_sub_primeTerms_tendsto_zero
    S hE hp s hprime hpos hlevel hinj hx hf
  have hprimeLimit := sum_primePowerLabels_tendsto_fullPrime pk hp
    (fun k => (S k).level_prime) hx hf
  have hsum := hdiff.add hprimeLimit
  simpa [s, sub_add_cancel] using hsum

end

#print axioms RHClose.BrandtVEdgeTrace.normalized_vTraceProduct_eq_mass_add_error
#print axioms RHClose.BrandtVEdgeTrace.vTraceProduct_eq_trace_mul
#print axioms RHClose.BrandtVEdgeTrace.normalized_vTraceGram_polyaEdges_eq_primeTerms_add_error
#print axioms RHClose.BrandtVEdgeTrace.abs_vClassError_le
#print axioms RHClose.BrandtVEdgeTrace.abs_vClassError_polyaEdges_le
#print axioms RHClose.BrandtVEdgeTrace.abs_vClassError_polyaEdges_boundedMultiplier_le
#print axioms RHClose.BrandtVEdgeTrace.vClassError_boundedMultiplier_tendsto_zero_of_eichler_tower
#print axioms RHClose.BrandtVEdgeTrace.vClassError_tendsto_zero_of_eichler_tower
#print axioms RHClose.BrandtVEdgeTrace.normalized_vTraceGram_sub_primeTerms_tendsto_zero
#print axioms RHClose.BrandtVEdgeTrace.normalized_vTraceGram_tendsto_fullPrime
