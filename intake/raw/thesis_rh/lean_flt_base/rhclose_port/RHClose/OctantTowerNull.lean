import RHClose.OctantClose
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# OctantTowerNull -- null directions of the coherent form

`OctantClose.riemannHypothesis_of_octant_null_and_strictGap` still assumes

`hnull : ∀ᶠ k, ∃ b, coherent b = 0 ∧ 0 < energy b`.

At one level `p` with Brandt dimension `H`:

1. `exists_nonzero_hecke_relation`: if `H + 1 < p`, some nonzero `β` on
   `Ico 1 p` has `∑ βₙ Tₙ = 0` (the commuting, Eichler-self-adjoint `Tₙ` span at
   most `H` dimensions: joint eigenspaces, `iSup_iInf_eq_top_of_commute`).
2. `exists_mem_ker_weighted_not_mem`: for vectors `fᵢ ≠ 0`, injective weights `tᵢ`
   and a nonzero relation `∑ βᵢ fᵢ = 0`, some relation `γ` has `∑ tᵢγᵢ fᵢ ≠ 0`
   (Lagrange interpolation in `diag t`).
3. `realHeckeMatrix_ne_zero`: `Tₙ ≠ 0` for `n ∈ Ico 1 p`, `H > 0` (Ward).
4. `completeHeckeOperator_eq_zero_of_trace_sq_eq_zero`: `tr(A²) = 0 ⇒ A = 0`
   (weighted Frobenius norm).
5. `horizonOrientationEnergy_eq_half_add_half`: energy `= ½ tr(A_c²) + ½ tr(A_d²)`,
   `A_c` from the coherent coefficient, `A_d` from forward minus reflected.
6. `exists_null_direction`, then `hnull_of_cofinal` and the octant RH theorem with
   only cofinality, `0 < H < p − 1`, and the strict gap as inputs.
-/

namespace RHClose.OctantTowerNull

open Filter Matrix ProbabilityTheory Module.End
open scoped Topology BigOperators Function
open RiemannHypothesis
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.GlobalBornSquareChannel
open RHClose.GlobalWaveTraceEnergy
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability

noncomputable section

/-- **Lagrange step.**  A nonzero relation among nonzero vectors, with injective
weights, has a relation whose weighted combination is nonzero. -/
theorem exists_mem_ker_weighted_not_mem {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (f : ι → V) (t : ι → ℝ)
    (ht : Function.Injective t) (hf : ∀ i, f i ≠ 0)
    (β : ι → ℝ) (hβ : β ≠ 0) (hrel : ∑ i, β i • f i = 0) :
    ∃ γ : ι → ℝ, ∑ i, γ i • f i = 0 ∧ ∑ i, (t i * γ i) • f i ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hpow : ∀ n : ℕ, ∑ i, (t i ^ n * β i) • f i = 0 := by
    intro n
    induction n with
    | zero => simpa using hrel
    | succ n ih =>
        have hnext := hcon (fun i => t i ^ n * β i) ih
        have heq : ∀ i, (t i * (t i ^ n * β i)) • f i = (t i ^ (n + 1) * β i) • f i := by
          intro i
          congr 1
          ring
        simpa only [heq] using hnext
  have hpoly : ∀ P : Polynomial ℝ, ∑ i, (P.eval (t i) * β i) • f i = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
        simp only [Polynomial.eval_add, add_mul, add_smul, Finset.sum_add_distrib]
        rw [hp, hq]
        simp
    | monomial n a =>
        simp only [Polynomial.eval_monomial]
        have heq : (∑ i, (a * t i ^ n * β i) • f i) =
            a • ∑ i, (t i ^ n * β i) • f i := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul]
          congr 1
          ring
        rw [heq, hpow n, smul_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
  simp only [Pi.zero_apply] at hj
  have hbasis := hpoly (Lagrange.basis Finset.univ t j)
  have heval_self : (Lagrange.basis Finset.univ t j).eval (t j) = 1 :=
    Lagrange.eval_basis_self ht.injOn (Finset.mem_univ j)
  have hsingle : (∑ i, ((Lagrange.basis Finset.univ t j).eval (t i) * β i) • f i) =
      ((Lagrange.basis Finset.univ t j).eval (t j) * β j) • f j := by
    apply Finset.sum_eq_single
    · intro k _ hk
      have hz : (Lagrange.basis Finset.univ t j).eval (t k) = 0 :=
        Lagrange.eval_basis_of_ne (Ne.symm hk) (Finset.mem_univ k)
      rw [hz]
      simp
    · intro hjmem
      exact absurd (Finset.mem_univ j) hjmem
  rw [hsingle, heval_self, one_mul] at hbasis
  rcases smul_eq_zero.mp hbasis with h1 | h2
  · exact hj h1
  · exact hf j h2

/-- **A commuting, symmetric family of real matrices indexed by a finite type larger than
the ambient dimension has a nonzero linear relation.**  This is the abstract joint-eigenspace
step: the family is simultaneously diagonalizable (`directSum_isInternal_of_pairwise_commute`);
collecting per-block bases gives a basis `v` of the ambient `Fin H`-dimensional space indexed by
a type `K` of the same cardinality `H`; the linear map sending a coefficient vector to its
`H`-tuple of joint eigenvalue-pairings has nontrivial kernel once `Fintype.card Idx > H`
(rank–nullity); any element of that kernel annihilates every `T̃ n` since it kills every basis
vector. -/
theorem exists_nonzero_relation_of_commuting_symmetric {H : ℕ} {Idx : Type*} [Fintype Idx]
    [DecidableEq Idx] (Ttil : Idx → Matrix (Fin H) (Fin H) ℝ)
    (hsymm : ∀ n, (Ttil n).IsHermitian)
    (hcomm : ∀ i j, Ttil i * Ttil j = Ttil j * Ttil i)
    (hcard : H < Fintype.card Idx) :
    ∃ β : Idx → ℝ, β ≠ 0 ∧ ∑ n, β n • Ttil n = 0 := by
  classical
  have hmul : ∀ A B : Matrix (Fin H) (Fin H) ℝ,
      Matrix.toEuclideanLin (A * B) = (Matrix.toEuclideanLin A) ∘ₗ (Matrix.toEuclideanLin B) := by
    intro A B
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul _ _ _ A B
  set f : Idx → (EuclideanSpace ℝ (Fin H) →ₗ[ℝ] EuclideanSpace ℝ (Fin H)) :=
    fun n => Matrix.toEuclideanLin (Ttil n) with hfdef
  have hfsymm : ∀ n, (f n).IsSymmetric := fun n => Matrix.isHermitian_iff_isSymmetric.mp (hsymm n)
  have hfcomm : Pairwise (Commute on f) := by
    intro i j hij
    show f i * f j = f j * f i
    show (Matrix.toEuclideanLin (Ttil i)) ∘ₗ (Matrix.toEuclideanLin (Ttil j))
        = (Matrix.toEuclideanLin (Ttil j)) ∘ₗ (Matrix.toEuclideanLin (Ttil i))
    rw [← hmul, ← hmul, hcomm i j]
  have hInternal := LinearMap.IsSymmetric.LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute
    (T := f) hfsymm hfcomm
  set v := hInternal.collectedBasis (fun α => Module.Basis.ofVectorSpace ℝ _)
    with hvdef
  haveI hFinK : Fintype (Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) :=
    FiniteDimensional.fintypeBasisIndex v
  have hcardK : Module.finrank ℝ (EuclideanSpace ℝ (Fin H)) =
      Fintype.card (Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) :=
    Module.finrank_eq_card_basis v
  have hfinrankE : Module.finrank ℝ (EuclideanSpace ℝ (Fin H)) = H := finrank_euclideanSpace_fin
  have hKH : Fintype.card (Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) = H := by
    rw [← hcardK, hfinrankE]
  let Φ : (Idx → ℝ) →ₗ[ℝ]
      ((Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) → ℝ) :=
    { toFun := fun β k => ∑ n, β n * k.1 n
      map_add' := by intro x y; funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c x; funext k; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]; ring_nf }
  have hfinrank_dom : Module.finrank ℝ (Idx → ℝ) = Fintype.card Idx := Module.finrank_fintype_fun_eq_card ℝ
  have hfinrank_cod : Module.finrank ℝ
      ((Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) → ℝ) =
      Fintype.card (Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) :=
    Module.finrank_fintype_fun_eq_card ℝ
  have hlt : Module.finrank ℝ
      ((Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j)))) → ℝ) <
      Module.finrank ℝ (Idx → ℝ) := by
    rw [hfinrank_cod, hfinrank_dom, hKH]; exact hcard
  have hker : Φ.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨β, hβmem, hβne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker] at hβmem
  refine ⟨β, hβne, ?_⟩
  have hvanish : ∀ k : Σ i : Idx → ℝ, ↥(Module.Basis.ofVectorSpaceIndex ℝ ↥(⨅ j, eigenspace (f j) (i j))),
      (∑ n, β n • f n) (v k) = 0 := by
    intro k
    have hmem : v k ∈ ⨅ j, eigenspace (f j) (k.1 j) := by
      rw [hvdef]; exact hInternal.collectedBasis_mem _ k
    have heig : ∀ n : Idx, f n (v k) = k.1 n • v k := by
      intro n
      have hmemN : v k ∈ eigenspace (f n) (k.1 n) := (Submodule.mem_iInf _).mp hmem n
      exact (Module.End.mem_eigenspace_iff).mp hmemN
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, heig, smul_smul]
    rw [← Finset.sum_smul]
    have hzero : ∑ n, β n * k.1 n = 0 := congrFun hβmem k
    rw [hzero, zero_smul]
  have hzeroLin : (∑ n, β n • f n) = 0 := by
    apply v.ext
    intro k
    rw [hvanish k, LinearMap.zero_apply]
  have hmatlin : Matrix.toEuclideanLin (∑ n, β n • Ttil n) = 0 := by
    rw [map_sum]
    simp_rw [map_smul]
    exact hzeroLin
  exact Matrix.toEuclideanLin.injective (a₁ := ∑ n, β n • Ttil n) (a₂ := 0) (by rw [hmatlin, map_zero])

/-- **A nonzero Hecke relation below the level** once `H + 1 < p`. -/
theorem exists_nonzero_hecke_relation {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hHp : H + 1 < p) :
    ∃ β : ℕ → ℝ, (∃ n ∈ Finset.Ico 1 p, β n ≠ 0) ∧
      ∑ n ∈ Finset.Ico 1 p, β n • realHeckeMatrix S n = 0 := by
  classical
  set D : Matrix (Fin H) (Fin H) ℝ := Matrix.diagonal (fun i => Real.sqrt (M.weight i)) with hDdef
  set Dinv : Matrix (Fin H) (Fin H) ℝ := Matrix.diagonal (fun i => (Real.sqrt (M.weight i))⁻¹)
    with hDinvdef
  have hDDinv : D * Dinv = 1 := by
    rw [hDdef, hDinvdef, Matrix.diagonal_mul_diagonal]
    have heq : (fun i => Real.sqrt (M.weight i) * (Real.sqrt (M.weight i))⁻¹) =
        (fun _ : Fin H => (1 : ℝ)) := by
      funext i
      exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (M.weight_pos i))
    rw [heq, Matrix.diagonal_one]
  have hDinvD : Dinv * D = 1 := by
    rw [hDdef, hDinvdef, Matrix.diagonal_mul_diagonal]
    have heq : (fun i => (Real.sqrt (M.weight i))⁻¹ * Real.sqrt (M.weight i)) =
        (fun _ : Fin H => (1 : ℝ)) := by
      funext i
      exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (M.weight_pos i))
    rw [heq, Matrix.diagonal_one]
  set Ttil : {n // n ∈ Finset.Ico 1 p} → Matrix (Fin H) (Fin H) ℝ :=
    fun n => Dinv * realHeckeMatrix S (n : ℕ) * D with hTtildef
  have hRealCommute : ∀ m n : ℕ,
      realHeckeMatrix S m * realHeckeMatrix S n = realHeckeMatrix S n * realHeckeMatrix S m := by
    intro m n
    have hcast := congrArg (Int.castRingHom ℝ).mapMatrix (S.toHeckeTower.commute m n)
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hcast
    simpa [realHeckeMatrix] using hcast
  have hsymm : ∀ n : {n // n ∈ Finset.Ico 1 p}, (Ttil n).IsHermitian := by
    intro n
    ext i j
    have step1 : (Dinv * realHeckeMatrix S (n : ℕ) * D) i j =
        (Real.sqrt (M.weight i))⁻¹ * realHeckeMatrix S (n : ℕ) i j * Real.sqrt (M.weight j) := by
      show ((Dinv * realHeckeMatrix S (n : ℕ)) * D) i j = _
      rw [hDdef, hDinvdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have step2 : (Dinv * realHeckeMatrix S (n : ℕ) * D) j i =
        (Real.sqrt (M.weight j))⁻¹ * realHeckeMatrix S (n : ℕ) j i * Real.sqrt (M.weight i) := by
      show ((Dinv * realHeckeMatrix S (n : ℕ)) * D) j i = _
      rw [hDdef, hDinvdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have heich : realHeckeMatrix S (n : ℕ) i j * M.weight j = realHeckeMatrix S (n : ℕ) j i * M.weight i := by
      simpa [realHeckeMatrix] using M.eichler (n : ℕ) i j
    show (Ttil n)ᴴ i j = Ttil n i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    show Ttil n j i = Ttil n i j
    rw [hTtildef]
    dsimp only
    rw [step1, step2]
    have hsi : Real.sqrt (M.weight i) ≠ 0 := Real.sqrt_ne_zero'.mpr (M.weight_pos i)
    have hsj : Real.sqrt (M.weight j) ≠ 0 := Real.sqrt_ne_zero'.mpr (M.weight_pos j)
    have hi2 : Real.sqrt (M.weight i) ^ 2 = M.weight i := Real.sq_sqrt (M.weight_pos i).le
    have hj2 : Real.sqrt (M.weight j) ^ 2 = M.weight j := Real.sq_sqrt (M.weight_pos j).le
    field_simp
    rw [hi2, hj2]
    linarith [heich]
  have hcomm : ∀ m n : {n // n ∈ Finset.Ico 1 p}, Ttil m * Ttil n = Ttil n * Ttil m := by
    intro m n
    rw [hTtildef]
    dsimp only
    have key : ∀ A B : Matrix (Fin H) (Fin H) ℝ,
        Dinv * A * D * (Dinv * B * D) = Dinv * (A * B) * D := by
      intro A B
      simp only [mul_assoc]
      rw [← mul_assoc D Dinv (B * D), hDDinv, one_mul]
    rw [key, hRealCommute (m : ℕ) (n : ℕ), ← key]
  obtain ⟨β, hβne, hβrel⟩ :=
    exists_nonzero_relation_of_commuting_symmetric (Ttil := Ttil) hsymm hcomm
      (by rw [Fintype.card_coe, Nat.card_Ico]; omega)
  set βext : ℕ → ℝ := fun n => if h : n ∈ Finset.Ico 1 p then β ⟨n, h⟩ else 0 with hβextdef
  refine ⟨βext, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hβne
    simp only [Pi.zero_apply] at hi
    refine ⟨(i : ℕ), i.2, ?_⟩
    simp only [hβextdef, dif_pos i.2]
    exact hi
  · have hconvert : ∑ n ∈ Finset.Ico 1 p, βext n • realHeckeMatrix S n =
        ∑ i : {n // n ∈ Finset.Ico 1 p}, β i • realHeckeMatrix S (i : ℕ) := by
      rw [← Finset.sum_coe_sort (Finset.Ico 1 p) (fun n => βext n • realHeckeMatrix S n)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hβextdef, dif_pos i.2]
    rw [hconvert]
    have hun : ∀ i : {n // n ∈ Finset.Ico 1 p}, realHeckeMatrix S (i : ℕ) = D * Ttil i * Dinv := by
      intro i
      rw [hTtildef]
      dsimp only
      have step : D * (Dinv * realHeckeMatrix S (i : ℕ) * D) * Dinv =
          (D * Dinv) * realHeckeMatrix S (i : ℕ) * (D * Dinv) := by
        simp only [mul_assoc]
      rw [step, hDDinv, one_mul, mul_one]
    have heq : ∑ i : {n // n ∈ Finset.Ico 1 p}, β i • realHeckeMatrix S (i : ℕ) =
        ∑ i : {n // n ∈ Finset.Ico 1 p}, β i • (D * Ttil i * Dinv) := by
      simp_rw [hun]
    rw [heq]
    have hfactor : ∀ i : {n // n ∈ Finset.Ico 1 p},
        β i • (D * Ttil i * Dinv) = D * (β i • Ttil i) * Dinv := by
      intro i
      rw [Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hfactor]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hβrel]
    simp

/-- Every Hecke operator below the level is nonzero on a nonzero module. -/
theorem realHeckeMatrix_ne_zero {H p : ℕ} (S : InvolutedHeckeTower H p) (hH : 0 < H)
    {n : ℕ} (hn : n ∈ Finset.Ico 1 p) : realHeckeMatrix S n ≠ 0 := by
  intro hzero
  obtain ⟨hn1, hnp⟩ := Finset.mem_Ico.mp hn
  have hle : n ≤ p := hnp.le
  have hne : n ≠ p := hnp.ne
  have heig : realHeckeMatrix S n *ᵥ (fun _ => (1 : ℝ)) =
      wavePhotonEigenvalue p n • (fun _ => (1 : ℝ)) :=
    RHClose.InvoluteQToP.wave_photon_eigen_through_level S hn1 hle
  rw [hzero, Matrix.zero_mulVec] at heig
  have hsig : wavePhotonEigenvalue p n = (ArithmeticFunction.sigma 1 n : ℝ) :=
    RHClose.InvoluteQToP.wavePhotonEigenvalue_good hne
  have hpos : (0 : ℕ) < ArithmeticFunction.sigma 1 n :=
    ArithmeticFunction.sigma_pos_iff.mpr hn1
  have hne0 : (ArithmeticFunction.sigma 1 n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hi : (0 : ℝ) = wavePhotonEigenvalue p n := by
    simpa using congrFun heig ⟨0, hH⟩
  rw [hsig] at hi
  exact hne0 hi.symm

/-- The trace square of an assembled operator vanishes only for the zero
operator. -/
theorem completeHeckeOperator_eq_zero_of_trace_sq_eq_zero {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (c : ℕ → ℝ)
    (h0 : Matrix.trace (completeHeckeOperator S support c *
      completeHeckeOperator S support c) = 0) :
    completeHeckeOperator S support c = 0 := by
  classical
  set A := completeHeckeOperator S support c with hAdef
  have hsum : (∑ i, weightedPhotonLoad (fun j => 1 / M.weight j)
      (completeHeckeWave S support c (eichlerCoordinate M i))) = 0 := by
    rw [sum_completeWave_photonLoad_eq_trace_operator_sq S M support c]
    exact h0
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin H)),
      0 ≤ weightedPhotonLoad (fun j => 1 / M.weight j)
        (completeHeckeWave S support c (eichlerCoordinate M i)) := by
    intro i _
    unfold weightedPhotonLoad pointwiseSquare
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (one_div_nonneg.mpr (M.weight_pos j).le) (sq_nonneg _)
  have heach : ∀ i ∈ (Finset.univ : Finset (Fin H)),
      weightedPhotonLoad (fun j => 1 / M.weight j)
        (completeHeckeWave S support c (eichlerCoordinate M i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  ext j i
  have hi := heach i (Finset.mem_univ i)
  have hinnernonneg : ∀ k ∈ (Finset.univ : Finset (Fin H)),
      0 ≤ (1 / M.weight k) *
        pointwiseSquare (completeHeckeWave S support c (eichlerCoordinate M i)) k := by
    intro k _
    unfold pointwiseSquare
    exact mul_nonneg (one_div_nonneg.mpr (M.weight_pos k).le) (sq_nonneg _)
  have hinnereach := (Finset.sum_eq_zero_iff_of_nonneg hinnernonneg).mp hi j (Finset.mem_univ j)
  have hwj : (0 : ℝ) < 1 / M.weight j := one_div_pos.mpr (M.weight_pos j)
  have hsq : (completeHeckeWave S support c (eichlerCoordinate M i) j) ^ 2 = 0 := by
    unfold pointwiseSquare at hinnereach
    rcases mul_eq_zero.mp hinnereach with h1 | h2
    · exact absurd h1 hwj.ne'
    · exact h2
  have hval : completeHeckeWave S support c (eichlerCoordinate M i) j = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hmulvec : completeHeckeWave S support c (eichlerCoordinate M i) =
      A *ᵥ (eichlerCoordinate M i) :=
    (completeHeckeOperator_mulVec S support c (eichlerCoordinate M i)).symm
  rw [hmulvec] at hval
  have hcompute : (A *ᵥ eichlerCoordinate M i) j = A j i * Real.sqrt (M.weight i) := by
    unfold Matrix.mulVec dotProduct eichlerCoordinate
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · simp
  rw [hcompute] at hval
  have hsqrtpos : Real.sqrt (M.weight i) ≠ 0 := (Real.sqrt_pos.mpr (M.weight_pos i)).ne'
  have hAji : A j i = 0 := by
    rcases mul_eq_zero.mp hval with h1 | h2
    · exact h1
    · exact absurd h2 hsqrtpos
  simpa [hAdef] using hAji

/-- The complete lower-shell forward-minus-reflected wave is the complete Hecke
wave of the pointwise difference coefficient.  Mirrors
`CompleteWaveTraceStitch.forward_add_reflected_eq_coherentWave` with subtraction
in place of addition. -/
theorem forward_sub_reflected_eq_diffWave {H p : ℕ}
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) :
    forwardCompleteHorizonWave S coefficient psi -
        reflectedCompleteHorizonWave S coefficient psi =
      completeHeckeWave S (Finset.Ico 1 p)
        (fun n ↦ forwardHorizonCoefficient p coefficient n -
          reflectedHorizonCoefficient p coefficient n) psi := by
  classical
  funext i
  unfold forwardCompleteHorizonWave reflectedCompleteHorizonWave completeHeckeWave
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [smul_eq_mul]
  ring

/-- The orientation energy is half the coherent trace square plus half the trace
square of the forward-minus-reflected operator. -/
theorem horizonOrientationEnergy_eq_half_add_half {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (b : ℕ → ℝ) :
    horizonOrientationEnergy S M b =
      (1 / 2 : ℝ) * coherentHorizonTraceSquare S b +
        (1 / 2 : ℝ) * Matrix.trace
          (completeHeckeOperator S (Finset.Ico 1 p)
              (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n) *
            completeHeckeOperator S (Finset.Ico 1 p)
              (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n)) := by
  classical
  unfold horizonOrientationEnergy
  set w : Fin H → ℝ := fun j ↦ 1 / M.weight j with hw
  set diffCoeff : ℕ → ℝ :=
    fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n
    with hdiffCoeff
  have hsplit :
      (∑ i, (weightedNormSquare w
            (forwardCompleteHorizonWave S b (eichlerCoordinate M i)) +
          weightedNormSquare w
            (reflectedCompleteHorizonWave S b (eichlerCoordinate M i)))) =
      (∑ i, ((1 / 2 : ℝ) * weightedNormSquare w
              (completeHeckeWave S (Finset.Ico 1 p) (coherentHorizonCoefficient p b)
                (eichlerCoordinate M i)) +
            (1 / 2 : ℝ) * weightedNormSquare w
              (completeHeckeWave S (Finset.Ico 1 p) diffCoeff
                (eichlerCoordinate M i)))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [weightedNormSquare_add_sub,
      forward_add_reflected_eq_coherentWave S b (eichlerCoordinate M i),
      forward_sub_reflected_eq_diffWave S b (eichlerCoordinate M i)]
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (∑ i, weightedNormSquare w
        (completeHeckeWave S (Finset.Ico 1 p) (coherentHorizonCoefficient p b)
          (eichlerCoordinate M i))) = coherentHorizonTraceSquare S b := by
    unfold coherentHorizonTraceSquare
    rw [← sum_completeWave_photonLoad_eq_trace_operator_sq
      S M (Finset.Ico 1 p) (coherentHorizonCoefficient p b)]
    apply Finset.sum_congr rfl
    intro i _
    exact (completeWave_photonLoad_eq_normSquare S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p b) w (eichlerCoordinate M i)).symm
  have h2 : (∑ i, weightedNormSquare w
        (completeHeckeWave S (Finset.Ico 1 p) diffCoeff (eichlerCoordinate M i))) =
      Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p) diffCoeff *
        completeHeckeOperator S (Finset.Ico 1 p) diffCoeff) := by
    rw [← sum_completeWave_photonLoad_eq_trace_operator_sq S M (Finset.Ico 1 p) diffCoeff]
    apply Finset.sum_congr rfl
    intro i _
    exact (completeWave_photonLoad_eq_normSquare S (Finset.Ico 1 p) diffCoeff w
      (eichlerCoordinate M i)).symm
  rw [h1, h2]

/-- **A null direction of the coherent form with positive energy.** -/
theorem exists_null_direction {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (hHp : H + 1 < p) :
    ∃ b : ℕ → ℝ, coherentHorizonTraceSquare S b = 0 ∧
      0 < horizonOrientationEnergy S M b := by
  classical
  -- The finite index set of the lower Hecke wave.
  have hf : ∀ i : {n // n ∈ Finset.Ico 1 p}, realHeckeMatrix S (i : ℕ) ≠ 0 :=
    fun i => realHeckeMatrix_ne_zero S hH i.2
  -- Injectivity of the horizon-distance log map on the lower shell.
  have hlog_inj : ∀ {a b : ℕ}, 0 < a → a < p → 0 < b → b < p →
      horizonDistance p a = horizonDistance p b → a = b := by
    intro a b ha hap hb hbp heq
    have hpa : (0 : ℝ) < p := by exact_mod_cast (lt_trans ha hap)
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have hexp : (p : ℝ) / a = (p : ℝ) / b := by
      have h1 := congrArg Real.exp heq
      unfold horizonDistance at h1
      rwa [Real.exp_log (div_pos hpa haR), Real.exp_log (div_pos hpa hbR)] at h1
    have hcross : (p : ℝ) * b = (p : ℝ) * a := (div_eq_div_iff haR.ne' hbR.ne').mp hexp
    have hba : (b : ℝ) = a := mul_left_cancel₀ hpa.ne' hcross
    exact_mod_cast hba.symm
  have ht : Function.Injective
      (fun i : {n // n ∈ Finset.Ico 1 p} => Real.tanh (horizonDistance p (i : ℕ) / 4)) := by
    intro i j hij
    obtain ⟨hi1, hip⟩ := Finset.mem_Ico.mp i.2
    obtain ⟨hj1, hjp⟩ := Finset.mem_Ico.mp j.2
    simp only at hij
    have h4 : horizonDistance p (i : ℕ) / 4 = horizonDistance p (j : ℕ) / 4 :=
      Real.tanh_injective hij
    have heq : horizonDistance p (i : ℕ) = horizonDistance p (j : ℕ) := by linarith
    exact Subtype.ext (hlog_inj hi1 hip hj1 hjp heq)
  -- Positivity of the two horizon amplitudes, everywhere.
  have hFApos : ∀ u : ℝ, 0 < forwardHorizonAmplitude u := by
    intro u
    unfold forwardHorizonAmplitude
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos two_pos (Real.cosh_pos _)))
  have hRApos : ∀ u : ℝ, 0 < reflectedHorizonAmplitude u := by
    intro u
    unfold reflectedHorizonAmplitude
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos two_pos (Real.cosh_pos _)))
  -- The exact quarter-rapidity tanh identity linking the two amplitudes.
  have hTanhIdentity : ∀ u : ℝ,
      Real.tanh (u / 4) * (forwardHorizonAmplitude u + reflectedHorizonAmplitude u) =
        forwardHorizonAmplitude u - reflectedHorizonAmplitude u := by
    intro u
    unfold forwardHorizonAmplitude reflectedHorizonAmplitude
    have hs : Real.sqrt (2 * Real.cosh (u / 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos two_pos (Real.cosh_pos _))).ne'
    rw [Real.tanh_eq, show -(u / 4) = -u / 4 from by ring]
    have hden : Real.exp (u / 4) + Real.exp (-u / 4) ≠ 0 := by positivity
    field_simp
  -- A general conversion from the finite Hecke-tooth sum to the subtype sum.
  have hconvert : ∀ (coeff : ℕ → ℝ) (γ' : {n // n ∈ Finset.Ico 1 p} → ℝ),
      (∀ n (h : n ∈ Finset.Ico 1 p), coeff n = γ' ⟨n, h⟩) →
      completeHeckeOperator S (Finset.Ico 1 p) coeff =
        ∑ i : {n // n ∈ Finset.Ico 1 p}, γ' i • realHeckeMatrix S (i : ℕ) := by
    intro coeff γ' hcoeff
    unfold completeHeckeOperator
    rw [← Finset.sum_coe_sort (Finset.Ico 1 p) (fun n => coeff n • realHeckeMatrix S n)]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcoeff i.1 i.2]
  -- The nonzero relation among Hecke operators below the level.
  obtain ⟨β, ⟨n0, hn0mem, hn0ne⟩, hrel⟩ := exists_nonzero_hecke_relation S M hHp
  have hβι : (fun i : {n // n ∈ Finset.Ico 1 p} => β (i : ℕ)) ≠ 0 := by
    intro hzero
    have hz := congrFun hzero ⟨n0, hn0mem⟩
    simp only [Pi.zero_apply] at hz
    exact hn0ne hz
  have hrelι : (∑ i : {n // n ∈ Finset.Ico 1 p}, β (i : ℕ) • realHeckeMatrix S (i : ℕ)) = 0 := by
    rw [Finset.sum_coe_sort (Finset.Ico 1 p) (fun n => β n • realHeckeMatrix S n)]
    exact hrel
  obtain ⟨γ, hγrel, hγt⟩ :=
    exists_mem_ker_weighted_not_mem (fun i : {n // n ∈ Finset.Ico 1 p} => realHeckeMatrix S (i : ℕ))
      (fun i : {n // n ∈ Finset.Ico 1 p} => Real.tanh (horizonDistance p (i : ℕ) / 4)) ht hf
      (fun i : {n // n ∈ Finset.Ico 1 p} => β (i : ℕ)) hβι hrelι
  -- The candidate null direction.
  set b : ℕ → ℝ := fun n =>
    if h : n ∈ Finset.Ico 1 p then
      γ ⟨n, h⟩ / (forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n))
    else 0
    with hbdef
  have hcoh : ∀ n (h : n ∈ Finset.Ico 1 p), coherentHorizonCoefficient p b n = γ ⟨n, h⟩ := by
    intro n h
    have hbn : b n = γ ⟨n, h⟩ / (forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n)) := by
      simp only [hbdef, dif_pos h]
    have hDpos : 0 < forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n) := add_pos (hFApos _) (hRApos _)
    unfold coherentHorizonCoefficient forwardHorizonCoefficient reflectedHorizonCoefficient
    rw [hbn]
    field_simp
  have hdiff : ∀ n (h : n ∈ Finset.Ico 1 p),
      forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n =
        Real.tanh (horizonDistance p n / 4) * γ ⟨n, h⟩ := by
    intro n h
    have hbn : b n = γ ⟨n, h⟩ / (forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n)) := by
      simp only [hbdef, dif_pos h]
    have hDpos : 0 < forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n) := add_pos (hFApos _) (hRApos _)
    have hident := hTanhIdentity (horizonDistance p n)
    unfold forwardHorizonCoefficient reflectedHorizonCoefficient
    rw [hbn]
    have hfactor : forwardHorizonAmplitude (horizonDistance p n) *
          (γ ⟨n, h⟩ / (forwardHorizonAmplitude (horizonDistance p n) +
            reflectedHorizonAmplitude (horizonDistance p n))) -
        reflectedHorizonAmplitude (horizonDistance p n) *
          (γ ⟨n, h⟩ / (forwardHorizonAmplitude (horizonDistance p n) +
            reflectedHorizonAmplitude (horizonDistance p n))) =
        (forwardHorizonAmplitude (horizonDistance p n) -
            reflectedHorizonAmplitude (horizonDistance p n)) *
          (γ ⟨n, h⟩ / (forwardHorizonAmplitude (horizonDistance p n) +
            reflectedHorizonAmplitude (horizonDistance p n))) := by ring
    rw [hfactor, ← hident, mul_assoc, mul_div_cancel₀ _ hDpos.ne']
  have hAc_eq : completeHeckeOperator S (Finset.Ico 1 p) (coherentHorizonCoefficient p b) =
      ∑ i : {n // n ∈ Finset.Ico 1 p}, γ i • realHeckeMatrix S (i : ℕ) :=
    hconvert (coherentHorizonCoefficient p b) γ hcoh
  have hAc0 : completeHeckeOperator S (Finset.Ico 1 p) (coherentHorizonCoefficient p b) = 0 := by
    rw [hAc_eq]; exact hγrel
  have hAd_eq : completeHeckeOperator S (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n) =
      ∑ i : {n // n ∈ Finset.Ico 1 p},
        (Real.tanh (horizonDistance p (i : ℕ) / 4) * γ i) • realHeckeMatrix S (i : ℕ) :=
    hconvert (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n)
      (fun i => Real.tanh (horizonDistance p (i : ℕ) / 4) * γ i) (fun n h => hdiff n h)
  have hAd_ne : completeHeckeOperator S (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n) ≠ 0 := by
    rw [hAd_eq]; exact hγt
  have hcoherentSq0 : coherentHorizonTraceSquare S b = 0 := by
    unfold coherentHorizonTraceSquare
    rw [hAc0]
    simp
  have htrace_nonneg : 0 ≤ Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n) *
        completeHeckeOperator S (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n)) :=
    trace_completeHeckeOperator_sq_nonneg S M (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n)
  have htrace_pos : 0 < Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n) *
        completeHeckeOperator S (Finset.Ico 1 p)
      (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n)) := by
    rcases htrace_nonneg.lt_or_eq with h | h
    · exact h
    · exact absurd
        (completeHeckeOperator_eq_zero_of_trace_sq_eq_zero S M (Finset.Ico 1 p)
          (fun n ↦ forwardHorizonCoefficient p b n - reflectedHorizonCoefficient p b n) h.symm)
        hAd_ne
  refine ⟨b, hcoherentSq0, ?_⟩
  rw [horizonOrientationEnergy_eq_half_add_half S M b, hcoherentSq0, mul_zero, zero_add]
  exact mul_pos (by norm_num) htrace_pos

/-- **`hnull` along a family with `0 < H` and `H + 1 < p` eventually.** -/
theorem hnull_of_eventually
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hHP : ∀ᶠ k in atTop,
      0 < G.height (rung k) ∧ G.height (rung k) + 1 < G.levelPrime (rung k)) :
    ∀ᶠ k in atTop, ∃ b : ℕ → ℝ,
      coherentHorizonTraceSquare (G.tower (rung k)) b = 0 ∧
        0 < horizonOrientationEnergy (G.tower (rung k)) (metric k) b := by
  filter_upwards [hHP] with k hk
  exact exists_null_direction (G.tower (rung k)) (metric k) hk.1 hk.2

/-- **RH from the octant close: cofinality, `0 < H < p − 1`, and a strict Pólya
gap at every window.** -/
theorem riemannHypothesis_of_octant_strictGap
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hHP : ∀ᶠ k in atTop,
      0 < G.height (rung k) ∧ G.height (rung k) + 1 < G.levelPrime (rung k))
    (hgap : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      variance f polyaMeasure = 0 ∨
        (1 / 8 : ℝ) * variance f polyaMeasure < polyaWeightedEnergy f) :
    RiemannHypothesis.RiemannHypothesis :=
  RHClose.OctantClose.riemannHypothesis_of_octant_null_and_strictGap G rung metric hlevels
    (hHP.mono fun _ h ↦ h.1) (hnull_of_eventually G rung metric hHP) hgap

#print axioms exists_mem_ker_weighted_not_mem
#print axioms exists_nonzero_hecke_relation
#print axioms realHeckeMatrix_ne_zero
#print axioms completeHeckeOperator_eq_zero_of_trace_sq_eq_zero
#print axioms horizonOrientationEnergy_eq_half_add_half
#print axioms exists_null_direction
#print axioms hnull_of_eventually
#print axioms riemannHypothesis_of_octant_strictGap

end

end RHClose.OctantTowerNull
