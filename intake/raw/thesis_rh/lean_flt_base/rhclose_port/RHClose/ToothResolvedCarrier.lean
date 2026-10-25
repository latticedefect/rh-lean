import RHClose.GoldenDiagonalPencil
import RHClose.GoldenEnergyAdapter

/-!
# Prime-power-resolved Hecke carrier

The through-level carrier applies every prime-power Hecke Laplacian to one
common Brandt vector before summing.  This module keeps a separate vector for
every arithmetic tooth.  The old carrier is exactly the diagonal subspace
where all tooth vectors agree.

This removes the previously identified *structural* scalar-collapse argument:
the large scalar degree masses are no longer forced to act on the same vector.
It does not construct the all-level window lift or prove either analytic limit.
-/

namespace RHClose.ToothResolvedCarrier

noncomputable section

open Matrix Filter ProbabilityTheory RiemannHypothesis
open scoped BigOperators Topology
open RHClose.InvoluteQToP
open RHClose.GoldenDiagonalPencil
open RHClose.PolyaProbability
open RHClose.PolyaWeightedIdentity

variable {H p : ℕ}

/-- The orthogonal direct-sum energy with one Brandt vector at every tooth. -/
def toothResolvedPrimeEnergy (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (u : ℕ → Fin H → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p,
    vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M (u n) n

/-- A direct-sum Eichler norm with a fixed arithmetic weight at every tooth. -/
def toothResolvedWeightedNormSq {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (tau : ℕ → ℝ)
    (u : ℕ → Fin H → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, tau n * eichlerNormSq M (u n)

/-- The unweighted direct-sum Eichler norm. -/
def toothResolvedNormSq {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (u : ℕ → Fin H → ℝ) : ℝ :=
  toothResolvedWeightedNormSq M (fun _ => 1) u

/-- Every prime-power-resolved energy is nonnegative.  This uses only Ward
row sums, nonnegative Hecke entries, Eichler reversibility, and nonnegative
von Mangoldt weights; it uses no Ramanujan or Deligne bound. -/
theorem toothResolvedPrimeEnergy_nonneg (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (u : ℕ → Fin H → ℝ) :
    0 ≤ toothResolvedPrimeEnergy S M u := by
  unfold toothResolvedPrimeEnergy
  apply Finset.sum_nonneg
  intro n hn
  exact mul_nonneg (vonMangoldtSqrtCoefficient_nonneg n)
    (waveLaplacianQuadratic_nonneg_through_level S M (u n)
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)

/-- The old through-level carrier is precisely the diagonal subspace of the
tooth-resolved carrier. -/
theorem toothResolvedPrimeEnergy_const (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) :
    toothResolvedPrimeEnergy S M (fun _ => v) =
      primePowerWaveEnergy S M v := by
  rfl

/-- Toothwise lower bounds add without mixing the arithmetic teeth.  In
particular, taking `lambda = 1/8` and choosing `tau n` from the least positive
energy eigenvalue gives the exact finite shifted inequality needed by a
non-scalar tooth normalization. -/
theorem weightedNorm_le_toothResolvedPrimeEnergy
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (tau : ℕ → ℝ) (u : ℕ → Fin H → ℝ) (lambda : ℝ)
    (hgap : ∀ n ∈ Finset.Icc 1 p,
      lambda * (tau n * eichlerNormSq M (u n)) ≤
        vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M (u n) n) :
    lambda * toothResolvedWeightedNormSq M tau u ≤
      toothResolvedPrimeEnergy S M u := by
  unfold toothResolvedWeightedNormSq toothResolvedPrimeEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => hgap n hn

/-- Realizing every prime tooth separately against the Pólya translated square. -/
def ToothResolvedPrimeJumpRealization (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (u : ℕ → Fin H → ℝ)
    (f : ℝ → ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 1 p,
    waveLaplacianQuadratic S M (u n) n =
      RHClose.WeightedJumpIdentity.weightedJump
        RiemannHypothesis.PolyaKernel.Phi f (Real.log (n : ℝ))

/-- Toothwise realization identifies the direct-sum graph energy with the
literal finite Pólya prime energy. -/
theorem toothResolvedPrimeEnergy_eq_fullWeightedPrimeEnergyTo
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (u : ℕ → Fin H → ℝ) (f : ℝ → ℝ)
    (hreal : ToothResolvedPrimeJumpRealization S M u f) :
    toothResolvedPrimeEnergy S M u =
      RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo p f := by
  rw [RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo_eq_Icc]
  unfold toothResolvedPrimeEnergy
    RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm
    vonMangoldtSqrtCoefficient
  apply Finset.sum_congr rfl
  intro n hn
  rw [hreal n hn]

/-! ## The cofinal golden-level close in tooth-resolved coordinates -/

/-- The direct-sum analogue of `GoldenPrimeWaveDirichletMatch`.  Its last
field remains the RH-strength graph-to-analytic limit. -/
def GoldenToothResolvedDirichletMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Tendsto (fun k => G.levelPrime (rung k)) atTop atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    ∃ metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)),
    ∃ u : (k : ℕ) → ℕ → Fin (G.height (rung k)) → ℝ,
      Tendsto
        (fun k => toothResolvedPrimeEnergy (G.tower (rung k))
          (metric k) (u k) - goldenPolyaLevelResidual G rung f k)
        atTop (nhds 0)

/-- Nonnegativity of every tooth, the existing analytic limit, and a vanishing
tooth-resolved discrepancy imply RH. -/
theorem rh_of_golden_toothResolvedDirichletMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hmatch : GoldenToothResolvedDirichletMatch G rung) :
    RiemannHypothesis.RiemannHypothesis := by
  rcases hmatch with ⟨_, hlevels, hmatch⟩
  apply (RHClose.GoldenEighth.goldenFamilyGap_iff_rh F p₀ i₀).mp
  intro P i x hx f hf
  rw [F.orbitTraceCosSq_eq_eighth P i]
  obtain ⟨metric, u, hdiff⟩ := hmatch x hx f hf
  have hresidual := goldenPolyaLevelResidual_tendsto G rung hlevels hx hf
  have hconv := hdiff.add hresidual
  have hconv' : Tendsto
      (fun k => toothResolvedPrimeEnergy (G.tower (rung k))
        (metric k) (u k)) atTop
      (nhds (polyaWeightedEnergy f -
        (1 / 8 : ℝ) * variance f polyaMeasure)) := by
    simpa only [sub_add_cancel, zero_add] using hconv
  have hnonneg : ∀ k, 0 ≤ toothResolvedPrimeEnergy
      (G.tower (rung k)) (metric k) (u k) := by
    intro k
    exact toothResolvedPrimeEnergy_nonneg _ _ _
  have hlimit : 0 ≤ polyaWeightedEnergy f -
      (1 / 8 : ℝ) * variance f polyaMeasure :=
    ge_of_tendsto hconv' (Eventually.of_forall hnonneg)
  linarith

/-! ## Finite tooth-resolved adapter blocks -/

/-- Finite coordinates for a positive block of the tooth-resolved carrier.
The embedding may distribute one coordinate vector among arbitrarily many
prime-power teeth.  The representation equalities are finite algebraic data;
they make no analytic convergence assertion. -/
structure ToothEnergyBlock {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (tau : ℕ → ℝ) where
  dimension : ℕ
  embedding : (Fin dimension → ℝ) →ₗ[ℝ] (ℕ → Fin H → ℝ)
  energyGram : Matrix (Fin dimension) (Fin dimension) ℝ
  normGram : Matrix (Fin dimension) (Fin dimension) ℝ
  energy_posDef : energyGram.PosDef
  norm_posSemidef : normGram.PosSemidef
  energy_eq : ∀ u,
    toothResolvedPrimeEnergy S M (embedding u) =
      u ⬝ᵥ energyGram *ᵥ u
  norm_eq : ∀ u,
    toothResolvedWeightedNormSq M tau (embedding u) =
      u ⬝ᵥ normGram *ᵥ u

/-- A quadratic one-eighth gap on every block coordinate is exactly the
shifted matrix positivity required by the canonical adapter. -/
theorem ToothEnergyBlock.shift_posSemidef_of_gap {H p : ℕ}
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {tau : ℕ → ℝ} (b : ToothEnergyBlock S M tau) (alpha : ℝ)
    (hgap : ∀ u,
      (1 / 8 : ℝ) * toothResolvedWeightedNormSq M tau (b.embedding u) ≤
        alpha * toothResolvedPrimeEnergy S M (b.embedding u)) :
    (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram).PosSemidef := by
  have hHerm :
      (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram).IsHermitian := by
    show (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram)ᴴ = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, star_trivial, star_trivial,
      b.energy_posDef.isHermitian.eq, b.norm_posSemidef.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun u => ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul]
  rw [← b.energy_eq, ← b.norm_eq]
  simpa only [smul_eq_mul] using sub_nonneg.mpr (hgap u)

/-- On any represented positive tooth block, the canonical square-root
adapter realizes the one-eighth subtraction exactly. -/
theorem tooth_block_adapter_identity {H p : ℕ}
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {tau : ℕ → ℝ} (b : ToothEnergyBlock S M tau) (alpha : ℝ)
    (hshift :
      (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram).PosSemidef)
    (U : (ℝ → ℝ) →ₗ[ℝ] (Fin b.dimension → ℝ)) (f : ℝ → ℝ) :
    toothResolvedPrimeEnergy S M
        (b.embedding (GoldenEnergyAdapter.adaptedLift b.energyGram
          (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram) U f)) =
      alpha * toothResolvedPrimeEnergy S M (b.embedding (U f)) -
        (1 / 8 : ℝ) *
          toothResolvedWeightedNormSq M tau (b.embedding (U f)) := by
  rw [b.energy_eq, b.energy_eq, b.norm_eq]
  exact GoldenEnergyAdapter.adaptedLift_energy b.energyGram b.normGram
    alpha b.energy_posDef hshift U f

/-- Linear window-lift interface for the tooth-resolved carrier.  Unlike the
old interface, the lift may assign a different Brandt vector to every
prime-power tooth while remaining one fixed linear map at each level. -/
structure GoldenToothResolvedWindowLiftEstimates {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) where
  metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k))
  scale : ℕ → ℝ
  normWeight : (k : ℕ) → ℕ → ℝ
  unshiftedLift : (k : ℕ) →
    (ℝ → ℝ) →ₗ[ℝ] (ℕ → Fin (G.height (rung k)) → ℝ)
  adaptedLift : (k : ℕ) →
    (ℝ → ℝ) →ₗ[ℝ] (ℕ → Fin (G.height (rung k)) → ℝ)
  adapter_identity : ∀ k f,
    toothResolvedPrimeEnergy (G.tower (rung k)) (metric k)
        (adaptedLift k f) =
      scale k * toothResolvedPrimeEnergy (G.tower (rung k)) (metric k)
          (unshiftedLift k f) -
        (1 / 8 : ℝ) * toothResolvedWeightedNormSq (metric k)
          (normWeight k) (unshiftedLift k f)
  energy_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    Tendsto
      (fun k => scale k * toothResolvedPrimeEnergy (G.tower (rung k))
          (metric k) (unshiftedLift k f) - goldenPolyaLevelEnergy G rung f k)
      atTop (nhds 0)
  norm_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
    Tendsto
      (fun k => toothResolvedWeightedNormSq (metric k) (normWeight k)
          (unshiftedLift k f) -
        variance f polyaMeasure)
      atTop (nhds 0)

/-- Construct the full tooth-resolved lift interface from finite positive
blocks.  The adapted map and its identity are generated by matrix square
roots; only the actual block data and the two analytic limits are inputs. -/
noncomputable def GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (normWeight : (k : ℕ) → ℕ → ℝ)
    (block : (k : ℕ) → ToothEnergyBlock
      (G.tower (rung k)) (metric k) (normWeight k))
    (scale : ℕ → ℝ)
    (hgap : ∀ k u,
      (1 / 8 : ℝ) * toothResolvedWeightedNormSq (metric k) (normWeight k)
          ((block k).embedding u) ≤
        scale k * toothResolvedPrimeEnergy (G.tower (rung k)) (metric k)
          ((block k).embedding u))
    (U : (k : ℕ) →
      (ℝ → ℝ) →ₗ[ℝ] (Fin (block k).dimension → ℝ))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => scale k *
            toothResolvedPrimeEnergy (G.tower (rung k)) (metric k)
              ((block k).embedding (U k f)) -
          goldenPolyaLevelEnergy G rung f k)
        atTop (nhds 0))
    (hnorm : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => toothResolvedWeightedNormSq (metric k) (normWeight k)
            ((block k).embedding (U k f)) -
          variance f polyaMeasure)
        atTop (nhds 0)) :
    GoldenToothResolvedWindowLiftEstimates G rung where
  metric := metric
  scale := scale
  normWeight := normWeight
  unshiftedLift k := (block k).embedding.comp (U k)
  adaptedLift k := (block k).embedding.comp
    (GoldenEnergyAdapter.adaptedLift (block k).energyGram
      (scale k • (block k).energyGram -
        (1 / 8 : ℝ) • (block k).normGram) (U k))
  adapter_identity k f :=
    tooth_block_adapter_identity (block k) (scale k)
      ((block k).shift_posSemidef_of_gap (scale k) (hgap k)) (U k) f
  energy_tendsto := henergy
  norm_tendsto := hnorm

/-- The two tooth-resolved lift limits produce the direct-sum discrepancy. -/
theorem goldenToothResolvedDirichletMatch_of_windowLiftEstimates
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hrung : Function.Surjective rung)
    (hlevels : Tendsto (fun k => G.levelPrime (rung k)) atTop atTop)
    (hlift : GoldenToothResolvedWindowLiftEstimates G rung) :
    GoldenToothResolvedDirichletMatch G rung := by
  refine ⟨hrung, hlevels, ?_⟩
  intro x hx f hf
  refine ⟨hlift.metric, (fun k => hlift.adaptedLift k f), ?_⟩
  have henergy := hlift.energy_tendsto x hx f hf
  have hnorm := hlift.norm_tendsto x hx f hf
  have hscaled : Tendsto
      (fun k => (1 / 8 : ℝ) *
        (toothResolvedWeightedNormSq (hlift.metric k) (hlift.normWeight k)
            (hlift.unshiftedLift k f) -
          variance f polyaMeasure))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hnorm)
  have hdiff := henergy.sub hscaled
  have hpoint :
      (fun k => toothResolvedPrimeEnergy (G.tower (rung k))
          (hlift.metric k) (hlift.adaptedLift k f) -
          goldenPolyaLevelResidual G rung f k) =
        (fun k =>
          (hlift.scale k * toothResolvedPrimeEnergy (G.tower (rung k))
              (hlift.metric k) (hlift.unshiftedLift k f) -
            goldenPolyaLevelEnergy G rung f k) -
          (1 / 8 : ℝ) *
            (toothResolvedWeightedNormSq (hlift.metric k) (hlift.normWeight k)
                (hlift.unshiftedLift k f) -
              variance f polyaMeasure)) := by
    funext k
    rw [hlift.adapter_identity k f,
      goldenPolyaLevelResidual_eq_energy_sub_variance]
    ring
  rw [hpoint]
  simpa only [sub_zero] using hdiff

/-- Connected tooth-resolved close.  The two analytic limits remain explicit
hypotheses; the theorem does not assert them. -/
theorem rh_of_golden_toothResolvedWindowLiftEstimates
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hrung : Function.Surjective rung)
    (hlevels : Tendsto (fun k => G.levelPrime (rung k)) atTop atTop)
    (hlift : GoldenToothResolvedWindowLiftEstimates G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_toothResolvedDirichletMatch G rung p₀ i₀
    (goldenToothResolvedDirichletMatch_of_windowLiftEstimates
      G rung hrung hlevels hlift)

#print axioms toothResolvedPrimeEnergy_nonneg
#print axioms toothResolvedPrimeEnergy_const
#print axioms weightedNorm_le_toothResolvedPrimeEnergy
#print axioms toothResolvedPrimeEnergy_eq_fullWeightedPrimeEnergyTo
#print axioms rh_of_golden_toothResolvedDirichletMatch
#print axioms ToothEnergyBlock.shift_posSemidef_of_gap
#print axioms tooth_block_adapter_identity
#print axioms GoldenToothResolvedWindowLiftEstimates.ofEnergyBlocks
#print axioms goldenToothResolvedDirichletMatch_of_windowLiftEstimates
#print axioms rh_of_golden_toothResolvedWindowLiftEstimates

end

end RHClose.ToothResolvedCarrier
