import RHClose.OctantRealization

/-!
# OctantRealizationConverse -- a strict Pólya gap gives the octant realization

`OctantRealization.sharpGap_window_of_realization` shows that realizing the
Pólya pair at one level forces the window's sharp gap.  This module proves the
converse at the level of the finite quadratic forms.

At one level, a coefficient `b` with zero coherent trace square and positive
orientation energy (a null direction) together with a coefficient `a` whose
ratio `energy/(4·coherent)` is at most the target ratio `E/V` realize the pair
`(E, V)` exactly: the coherent form is positive semidefinite, so `b` lies in its
radical and `a + t b` keeps the coherent value of `a`, while the energy of
`a + t b` is a quadratic in `t` with positive leading coefficient; a scaling
then fixes `V`.

Along the tower, eventual null directions and near-horizon teeth whose ratios
approach `1/8` therefore turn a strict gap `E > Var/8` (or `Var = 0`) at every
window into `PolyaPairRealization`, hence RH.
-/

namespace RHClose.OctantRealizationConverse

open Filter ProbabilityTheory MeasureTheory
open scoped Topology BigOperators
open RiemannHypothesis
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.OctantDoubleCopyKrein
open RHClose.KreinThreeColorClose
open RHClose.OctantRealization

noncomputable section

/-! ## Quadratic-in-`t` helper identities -/

/-- Linearity of the coherent horizon coefficient along an affine line `a + t • b`. -/
theorem coherentHorizonCoefficient_add_smul (p : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    coherentHorizonCoefficient p (fun n ↦ a n + t * b n) =
      fun n ↦ coherentHorizonCoefficient p a n + t * coherentHorizonCoefficient p b n := by
  funext n
  unfold RHClose.CompleteWaveTraceStitch.coherentHorizonCoefficient
    RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient
    RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient
  ring

/-- Scaling of the coherent horizon coefficient. -/
theorem coherentHorizonCoefficient_smul (p : ℕ) (s : ℝ) (c : ℕ → ℝ) :
    coherentHorizonCoefficient p (fun n ↦ s * c n) =
      fun n ↦ s * coherentHorizonCoefficient p c n := by
  funext n
  unfold RHClose.CompleteWaveTraceStitch.coherentHorizonCoefficient
    RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient
    RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient
  ring

/-- Generic sum linearity along an affine line `a + t • b`, valid in any real vector space.
Instantiated below at `Matrix (Fin H) (Fin H) ℝ` and at `Fin H → ℝ`. -/
private theorem sum_smul_add_smul {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : Finset ι) (v : ι → M) (a b : ι → ℝ) (t : ℝ) :
    (∑ n ∈ s, (a n + t * b n) • v n) =
      (∑ n ∈ s, a n • v n) + t • ∑ n ∈ s, b n • v n := by
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [smul_smul, ← add_smul]

/-- Generic sum scaling, valid in any real vector space. -/
private theorem sum_smul_smul {ι M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : Finset ι) (v : ι → M) (c : ι → ℝ) (r : ℝ) :
    (∑ n ∈ s, (r * c n) • v n) = r • ∑ n ∈ s, c n • v n := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [smul_smul]

/-- Linearity of the assembled Hecke operator along an affine line in its coefficient. -/
theorem completeHeckeOperator_add_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (A B : ℕ → ℝ) (t : ℝ) :
    RHClose.CompleteWaveTraceStitch.completeHeckeOperator S support (fun n ↦ A n + t * B n) =
      RHClose.CompleteWaveTraceStitch.completeHeckeOperator S support A +
        t • RHClose.CompleteWaveTraceStitch.completeHeckeOperator S support B := by
  unfold RHClose.CompleteWaveTraceStitch.completeHeckeOperator
  exact sum_smul_add_smul support (RHClose.InvolutedBornWave.realHeckeMatrix S) A B t

/-- Scaling of the assembled Hecke operator. -/
theorem completeHeckeOperator_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (r : ℝ) :
    RHClose.CompleteWaveTraceStitch.completeHeckeOperator S support (fun n ↦ r * c n) =
      r • RHClose.CompleteWaveTraceStitch.completeHeckeOperator S support c := by
  unfold RHClose.CompleteWaveTraceStitch.completeHeckeOperator
  exact sum_smul_smul support (RHClose.InvolutedBornWave.realHeckeMatrix S) c r

/-- Linearity of the complete Hecke wave along an affine line in its coefficient. -/
theorem completeHeckeWave_add_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (A B : ℕ → ℝ) (t : ℝ) (psi : Fin H → ℝ) :
    RHClose.InvolutedBornWave.completeHeckeWave S support (fun n ↦ A n + t * B n) psi =
      RHClose.InvolutedBornWave.completeHeckeWave S support A psi +
        t • RHClose.InvolutedBornWave.completeHeckeWave S support B psi := by
  unfold RHClose.InvolutedBornWave.completeHeckeWave
  exact sum_smul_add_smul support
    (fun n ↦ Matrix.mulVec (RHClose.InvolutedBornWave.realHeckeMatrix S n) psi) A B t

/-- Scaling of the complete Hecke wave. -/
theorem completeHeckeWave_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (r : ℝ) (psi : Fin H → ℝ) :
    RHClose.InvolutedBornWave.completeHeckeWave S support (fun n ↦ r * c n) psi =
      r • RHClose.InvolutedBornWave.completeHeckeWave S support c psi := by
  unfold RHClose.InvolutedBornWave.completeHeckeWave
  exact sum_smul_smul support
    (fun n ↦ Matrix.mulVec (RHClose.InvolutedBornWave.realHeckeMatrix S n) psi) c r

/-- Linearity of the forward horizon coefficient. -/
theorem forwardHorizonCoefficient_add_smul (p : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p (fun n ↦ a n + t * b n) =
      fun n ↦ RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p a n +
        t * RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p b n := by
  funext n
  unfold RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient
  ring

theorem forwardHorizonCoefficient_smul (p : ℕ) (s : ℝ) (c : ℕ → ℝ) :
    RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p (fun n ↦ s * c n) =
      fun n ↦ s * RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p c n := by
  funext n
  unfold RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient
  ring

theorem reflectedHorizonCoefficient_add_smul (p : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p (fun n ↦ a n + t * b n) =
      fun n ↦ RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p a n +
        t * RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p b n := by
  funext n
  unfold RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient
  ring

theorem reflectedHorizonCoefficient_smul (p : ℕ) (s : ℝ) (c : ℕ → ℝ) :
    RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p (fun n ↦ s * c n) =
      fun n ↦ s * RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p c n := by
  funext n
  unfold RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient
  ring

theorem forwardCompleteHorizonWave_add_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (a b : ℕ → ℝ) (t : ℝ) (psi : Fin H → ℝ) :
    RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S (fun n ↦ a n + t * b n) psi =
      RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S a psi +
        t • RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S b psi := by
  unfold RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave
  rw [forwardHorizonCoefficient_add_smul]
  exact completeHeckeWave_add_smul S (Finset.Ico 1 p)
    (RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p a)
    (RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p b) t psi

theorem forwardCompleteHorizonWave_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : ℝ) (c : ℕ → ℝ) (psi : Fin H → ℝ) :
    RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S (fun n ↦ s * c n) psi =
      s • RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S c psi := by
  unfold RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave
  rw [forwardHorizonCoefficient_smul]
  exact completeHeckeWave_smul S (Finset.Ico 1 p)
    (RHClose.GoldenHorizonMirrorBoost.forwardHorizonCoefficient p c) s psi

theorem reflectedCompleteHorizonWave_add_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (a b : ℕ → ℝ) (t : ℝ) (psi : Fin H → ℝ) :
    RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S (fun n ↦ a n + t * b n) psi =
      RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S a psi +
        t • RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S b psi := by
  unfold RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave
  rw [reflectedHorizonCoefficient_add_smul]
  exact completeHeckeWave_add_smul S (Finset.Ico 1 p)
    (RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p a)
    (RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p b) t psi

theorem reflectedCompleteHorizonWave_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : ℝ) (c : ℕ → ℝ) (psi : Fin H → ℝ) :
    RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S (fun n ↦ s * c n) psi =
      s • RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S c psi := by
  unfold RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave
  rw [reflectedHorizonCoefficient_smul]
  exact completeHeckeWave_smul S (Finset.Ico 1 p)
    (RHClose.GoldenHorizonMirrorBoost.reflectedHorizonCoefficient p c) s psi

/-- Weighted bilinear pairing companion to `weightedNormSquare`. -/
noncomputable def weightedInner {ι : Type*} [Fintype ι] (weight X Y : ι → ℝ) : ℝ :=
  ∑ i, weight i * X i * Y i

theorem weightedNormSquare_add_smul {ι : Type*} [Fintype ι] (w X Y : ι → ℝ) (t : ℝ) :
    RHClose.GlobalBornSquareChannel.weightedNormSquare w (X + t • Y) =
      RHClose.GlobalBornSquareChannel.weightedNormSquare w X +
        2 * t * weightedInner w X Y +
        t ^ 2 * RHClose.GlobalBornSquareChannel.weightedNormSquare w Y := by
  unfold RHClose.GlobalBornSquareChannel.weightedNormSquare weightedInner
  have h : ∀ i, w i * (X + t • Y) i ^ 2 =
      w i * X i ^ 2 + 2 * t * (w i * X i * Y i) + t ^ 2 * (w i * Y i ^ 2) := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem weightedNormSquare_smul {ι : Type*} [Fintype ι] (w X : ι → ℝ) (s : ℝ) :
    RHClose.GlobalBornSquareChannel.weightedNormSquare w (s • X) =
      s ^ 2 * RHClose.GlobalBornSquareChannel.weightedNormSquare w X := by
  unfold RHClose.GlobalBornSquareChannel.weightedNormSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The explicit cross term in the quadratic expansion of `horizonOrientationEnergy`. -/
noncomputable def horizonCrossEnergy {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (a b : ℕ → ℝ) : ℝ :=
  ∑ i, (weightedInner (fun j ↦ 1 / M.weight j)
      (RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S a
        (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i))
      (RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S b
        (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i)) +
    weightedInner (fun j ↦ 1 / M.weight j)
      (RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S a
        (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i))
      (RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S b
        (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i)))

theorem horizonOrientationEnergy_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (s : ℝ) (c : ℕ → ℝ) :
    horizonOrientationEnergy S M (fun n ↦ s * c n) = s ^ 2 * horizonOrientationEnergy S M c := by
  unfold RHClose.GoldenHorizonTraceClose.horizonOrientationEnergy
  have hfwd : ∀ i, RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S
        (fun n ↦ s * c n) (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) =
      s • RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S c
          (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) :=
    fun i ↦ forwardCompleteHorizonWave_smul S s c _
  have hrefl : ∀ i, RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S
        (fun n ↦ s * c n) (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) =
      s • RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S c
          (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) :=
    fun i ↦ reflectedCompleteHorizonWave_smul S s c _
  simp_rw [hfwd, hrefl, weightedNormSquare_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem coherentHorizonTraceSquare_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (s : ℝ) (c : ℕ → ℝ) :
    coherentHorizonTraceSquare S (fun n ↦ s * c n) = s ^ 2 * coherentHorizonTraceSquare S c := by
  unfold RHClose.GoldenHorizonTraceClose.coherentHorizonTraceSquare
  rw [coherentHorizonCoefficient_smul, completeHeckeOperator_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem coherentHorizonTraceSquare_add_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (a b : ℕ → ℝ) (t : ℝ) :
    coherentHorizonTraceSquare S (fun n ↦ a n + t * b n) =
      coherentHorizonTraceSquare S a +
        2 * t * Matrix.trace
          (RHClose.CompleteWaveTraceStitch.completeHeckeOperator S (Finset.Ico 1 p)
              (coherentHorizonCoefficient p a) *
            RHClose.CompleteWaveTraceStitch.completeHeckeOperator S (Finset.Ico 1 p)
              (coherentHorizonCoefficient p b)) +
        t ^ 2 * coherentHorizonTraceSquare S b := by
  unfold RHClose.GoldenHorizonTraceClose.coherentHorizonTraceSquare
  rw [coherentHorizonCoefficient_add_smul, completeHeckeOperator_add_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm
    (RHClose.CompleteWaveTraceStitch.completeHeckeOperator S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p b))
    (RHClose.CompleteWaveTraceStitch.completeHeckeOperator S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p a))]
  ring

theorem horizonOrientationEnergy_add_smul {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (a b : ℕ → ℝ) (t : ℝ) :
    horizonOrientationEnergy S M (fun n ↦ a n + t * b n) =
      horizonOrientationEnergy S M a + 2 * t * horizonCrossEnergy S M a b +
        t ^ 2 * horizonOrientationEnergy S M b := by
  unfold RHClose.GoldenHorizonTraceClose.horizonOrientationEnergy horizonCrossEnergy
  have hfwd : ∀ i, RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S
        (fun n ↦ a n + t * b n) (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) =
      RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S a
          (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) +
        t • RHClose.GoldenHorizonMirrorBoost.forwardCompleteHorizonWave S b
          (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) :=
    fun i ↦ forwardCompleteHorizonWave_add_smul S a b t _
  have hrefl : ∀ i, RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S
        (fun n ↦ a n + t * b n) (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) =
      RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S a
          (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) +
        t • RHClose.GoldenHorizonMirrorBoost.reflectedCompleteHorizonWave S b
          (RHClose.GlobalWaveTraceEnergy.eichlerCoordinate M i) :=
    fun i ↦ reflectedCompleteHorizonWave_add_smul S a b t _
  simp_rw [hfwd, hrefl, weightedNormSquare_add_smul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- **Finite realization from a near coefficient and a null direction.** -/
theorem realization_of_near_and_null {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {E V : ℝ} (hV : 0 < V) (a b : ℕ → ℝ)
    (hb0 : coherentHorizonTraceSquare S b = 0)
    (hbE : 0 < horizonOrientationEnergy S M b)
    (ha0 : 0 < coherentHorizonTraceSquare S a)
    (hratio : horizonOrientationEnergy S M a * V ≤
      E * (4 * coherentHorizonTraceSquare S a)) :
    ∃ c : ℕ → ℝ, horizonOrientationEnergy S M c = E ∧
      (1 / 16 : ℝ) * octantCopyMoment S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p c) (fun _ ↦ 1) = V := by
  have hcoh : ∀ t : ℝ, coherentHorizonTraceSquare S (fun n ↦ a n + t * b n) =
      coherentHorizonTraceSquare S a := by
    set Bcoeff := Matrix.trace
      (RHClose.CompleteWaveTraceStitch.completeHeckeOperator S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p a) *
        RHClose.CompleteWaveTraceStitch.completeHeckeOperator S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p b)) with hBcoeff_def
    have hform : ∀ t : ℝ, coherentHorizonTraceSquare S (fun n ↦ a n + t * b n) =
        coherentHorizonTraceSquare S a + 2 * t * Bcoeff := by
      intro t
      rw [coherentHorizonTraceSquare_add_smul, hb0]
      ring
    have hnonneg : ∀ t : ℝ, 0 ≤ coherentHorizonTraceSquare S (fun n ↦ a n + t * b n) := by
      intro t
      have hnn := RHClose.CompleteWaveTraceStitch.trace_completeHeckeOperator_sq_nonneg S M
        (Finset.Ico 1 p) (coherentHorizonCoefficient p (fun n ↦ a n + t * b n))
      simpa [RHClose.GoldenHorizonTraceClose.coherentHorizonTraceSquare] using hnn
    have hBzero : Bcoeff = 0 := by
      by_contra hB
      set t0 : ℝ := -(coherentHorizonTraceSquare S a + 1) / (2 * Bcoeff) with ht0_def
      have heq : coherentHorizonTraceSquare S a + 2 * t0 * Bcoeff = -1 := by
        rw [ht0_def]
        field_simp
        ring
      have hlt : coherentHorizonTraceSquare S (fun n ↦ a n + t0 * b n) < 0 := by
        rw [hform, heq]; norm_num
      exact absurd (hnonneg t0) (not_le.mpr hlt)
    intro t
    rw [hform, hBzero]
    ring
  have hc0ne : coherentHorizonTraceSquare S a ≠ 0 := ha0.ne'
  have hVne : V ≠ 0 := hV.ne'
  set ea := horizonOrientationEnergy S M a with hea_def
  set eb := horizonOrientationEnergy S M b with heb_def
  set c0 := coherentHorizonTraceSquare S a with hc0_def
  set T : ℝ := E * (4 * c0) / V with hT_def
  have heaT : ea ≤ T := by
    rw [hT_def, le_div_iff₀ hV]
    linarith [hratio]
  set Bp := horizonCrossEnergy S M a b with hBp_def
  set D : ℝ := Bp ^ 2 + eb * (T - ea) with hD_def
  have hDnonneg : 0 ≤ D := by
    have h2 : 0 ≤ eb * (T - ea) := mul_nonneg hbE.le (by linarith)
    rw [hD_def]
    nlinarith [sq_nonneg Bp]
  set t1 : ℝ := (-Bp + Real.sqrt D) / eb with ht1_def
  have ht1eb : t1 * eb = -Bp + Real.sqrt D := by
    rw [ht1_def]
    field_simp
  have hsqrtD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDnonneg
  have henergy_t1 : horizonOrientationEnergy S M (fun n ↦ a n + t1 * b n) = T := by
    rw [horizonOrientationEnergy_add_smul]
    have hkey : eb * (ea + 2 * t1 * Bp + t1 ^ 2 * eb) = eb * T := by
      have hexpand : eb * (ea + 2 * t1 * Bp + t1 ^ 2 * eb) =
          ea * eb + 2 * Bp * (t1 * eb) + (t1 * eb) ^ 2 := by ring
      rw [hexpand, ht1eb]
      have hsq2 : (-Bp + Real.sqrt D) ^ 2 =
          Bp ^ 2 - 2 * Bp * Real.sqrt D + Real.sqrt D ^ 2 := by ring
      rw [hsq2, hsqrtD, hD_def]
      ring
    exact mul_left_cancel₀ hbE.ne' hkey
  have hcoh_t1 : coherentHorizonTraceSquare S (fun n ↦ a n + t1 * b n) = c0 := hcoh t1
  set s : ℝ := Real.sqrt (V / (4 * c0)) with hs_def
  have hsSq : s ^ 2 = V / (4 * c0) := Real.sq_sqrt (div_nonneg hV.le (by linarith))
  refine ⟨fun n ↦ s * (a n + t1 * b n), ?_, ?_⟩
  · rw [horizonOrientationEnergy_smul, henergy_t1, hsSq, hT_def]
    field_simp
  · rw [RHClose.KreinThreeColorClose.octantCopyMoment_coherent_eq,
      coherentHorizonTraceSquare_smul, hcoh_t1, hsSq]
    field_simp
    ring

/-- **Finite realization with zero variance** along a null direction, for any
nonnegative energy. -/
theorem realization_of_null {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    {E : ℝ} (hE : 0 ≤ E) (b : ℕ → ℝ)
    (hb0 : coherentHorizonTraceSquare S b = 0)
    (hbE : 0 < horizonOrientationEnergy S M b) :
    ∃ c : ℕ → ℝ, horizonOrientationEnergy S M c = E ∧
      (1 / 16 : ℝ) * octantCopyMoment S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p c) (fun _ ↦ 1) = 0 := by
  set e := horizonOrientationEnergy S M b with he_def
  set s := Real.sqrt (E / e) with hs_def
  refine ⟨fun n ↦ s * b n, ?_, ?_⟩
  · rw [horizonOrientationEnergy_smul, hs_def, Real.sq_sqrt (div_nonneg hE hbE.le)]
    exact div_mul_cancel₀ E hbE.ne'
  · rw [RHClose.KreinThreeColorClose.octantCopyMoment_coherent_eq,
      coherentHorizonTraceSquare_smul, hb0]
    ring

/-- The full Pólya weighted energy of a window is nonnegative. -/
theorem polyaWeightedEnergy_nonneg {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ}
    (hf : IsWindow x f) : 0 ≤ polyaWeightedEnergy f :=
  RHClose.PolyaWeightedIdentity.polyaWeightedEnergy_nonneg f

/-- **Realization along the tower from a strict gap or zero variance.** -/
theorem exists_polyaPairRealization
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hnull : ∀ᶠ k in atTop, ∃ b : ℕ → ℝ,
      coherentHorizonTraceSquare (G.tower (rung k)) b = 0 ∧
        0 < horizonOrientationEnergy (G.tower (rung k)) (metric k) b)
    (hnear : ∀ r : ℝ, 1 / 8 < r → ∀ᶠ k in atTop, ∃ a : ℕ → ℝ,
      0 < coherentHorizonTraceSquare (G.tower (rung k)) a ∧
        horizonOrientationEnergy (G.tower (rung k)) (metric k) a ≤
          r * (4 * coherentHorizonTraceSquare (G.tower (rung k)) a))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hgap : variance f polyaMeasure = 0 ∨
      (1 / 8 : ℝ) * variance f polyaMeasure < polyaWeightedEnergy f) :
    ∃ coefficient : ℕ → ℕ → ℝ, PolyaPairRealization G rung metric coefficient f := by
  classical
  have hE : 0 ≤ polyaWeightedEnergy f := polyaWeightedEnergy_nonneg hx hf
  have hev : ∀ᶠ k in atTop, ∃ c : ℕ → ℝ,
      horizonOrientationEnergy (G.tower (rung k)) (metric k) c = polyaWeightedEnergy f ∧
        (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
            (Finset.Ico 1 (G.levelPrime (rung k)))
            (coherentHorizonCoefficient (G.levelPrime (rung k)) c) (fun _ ↦ 1) =
          variance f polyaMeasure := by
    by_cases hV0 : variance f polyaMeasure = 0
    · filter_upwards [hnull] with k hk
      obtain ⟨b, hb0, hbE⟩ := hk
      obtain ⟨c, hcE, hcV⟩ := realization_of_null (G.tower (rung k)) (metric k) hE b hb0 hbE
      exact ⟨c, hcE, by rw [hcV, hV0]⟩
    · have hVpos : 0 < variance f polyaMeasure :=
        lt_of_le_of_ne (variance_nonneg f polyaMeasure) (Ne.symm hV0)
      have hgt : (1 / 8 : ℝ) * variance f polyaMeasure < polyaWeightedEnergy f := by
        rcases hgap with h0 | hg
        · exact absurd h0 hV0
        · exact hg
      set r := polyaWeightedEnergy f / variance f polyaMeasure with hr_def
      have hr18 : (1 / 8 : ℝ) < r := by
        rw [hr_def, lt_div_iff₀ hVpos]
        linarith [hgt]
      filter_upwards [hnull, hnear r hr18] with k hkn hka
      obtain ⟨b, hb0, hbE⟩ := hkn
      obtain ⟨a, ha0, haratio⟩ := hka
      have hratio' : horizonOrientationEnergy (G.tower (rung k)) (metric k) a *
          variance f polyaMeasure ≤
          polyaWeightedEnergy f * (4 * coherentHorizonTraceSquare (G.tower (rung k)) a) := by
        rw [hr_def, div_mul_eq_mul_div, le_div_iff₀ hVpos] at haratio
        linarith [haratio]
      obtain ⟨c, hcE, hcV⟩ :=
        realization_of_near_and_null (G.tower (rung k)) (metric k) hVpos a b hb0 hbE ha0 hratio'
      exact ⟨c, hcE, hcV⟩
  let coefficient : ℕ → ℕ → ℝ := fun k ↦
    if h : ∃ c : ℕ → ℝ,
        horizonOrientationEnergy (G.tower (rung k)) (metric k) c = polyaWeightedEnergy f ∧
          (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
              (Finset.Ico 1 (G.levelPrime (rung k)))
              (coherentHorizonCoefficient (G.levelPrime (rung k)) c) (fun _ ↦ 1) =
            variance f polyaMeasure
      then Classical.choose h else fun _ ↦ 0
  refine ⟨coefficient, ?_⟩
  filter_upwards [hev] with k hk
  simp only [coefficient, dif_pos hk]
  exact Classical.choose_spec hk

/-- **RH from the octant close and a strict Pólya gap at every window.**  The
tower inputs are eventual null directions and near-horizon teeth. -/
theorem riemannHypothesis_of_octantStrictGap
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hnull : ∀ᶠ k in atTop, ∃ b : ℕ → ℝ,
      coherentHorizonTraceSquare (G.tower (rung k)) b = 0 ∧
        0 < horizonOrientationEnergy (G.tower (rung k)) (metric k) b)
    (hnear : ∀ r : ℝ, 1 / 8 < r → ∀ᶠ k in atTop, ∃ a : ℕ → ℝ,
      0 < coherentHorizonTraceSquare (G.tower (rung k)) a ∧
        horizonOrientationEnergy (G.tower (rung k)) (metric k) a ≤
          r * (4 * coherentHorizonTraceSquare (G.tower (rung k)) a))
    (hgap : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      variance f polyaMeasure = 0 ∨
        (1 / 8 : ℝ) * variance f polyaMeasure < polyaWeightedEnergy f) :
    RiemannHypothesis.RiemannHypothesis := by
  classical
  let window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ := fun x f ↦
    if h : 1 < x ∧ IsWindow x f then
      Classical.choose
        (exists_polyaPairRealization G rung metric hnull hnear h.1 h.2 (hgap x h.1 f h.2))
    else fun _ _ ↦ 0
  apply riemannHypothesis_of_octantRealization G rung metric window e0 e1 chi0 chi1 hlevels
  intro x hx f hf
  simp only [window, dif_pos (And.intro hx hf)]
  exact Classical.choose_spec
    (exists_polyaPairRealization G rung metric hnull hnear hx hf (hgap x hx f hf))

#print axioms realization_of_near_and_null
#print axioms realization_of_null
#print axioms polyaWeightedEnergy_nonneg
#print axioms exists_polyaPairRealization
#print axioms riemannHypothesis_of_octantStrictGap

end

end RHClose.OctantRealizationConverse
