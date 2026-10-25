import RHClose.GoldenEnergyAdapter
import RHClose.GoldenDiagonalPencil
import RHClose.HeckeEnergyGram

/-!
# Constructing the adapter field of the golden window interface

The finite carrier matrices and embedding fix actual energies and Eichler norms.
Mathlib's square roots construct the adapted linear lift. Consequently the
adapter identity is proved by the constructor, rather than supplied by its caller.
The two analytic convergence estimates remain explicit hypotheses.
-/

namespace RHClose.GoldenWindowAdapter

noncomputable section

open Matrix Filter ProbabilityTheory RiemannHypothesis
open RHClose.InvoluteQToP RHClose.GoldenDiagonalPencil RHClose.PolyaProbability

/-- Finite coordinates for a positive block of the actual Hecke carrier.
The representation equalities concern every finite vector, independently
of windows and of any analytic convergence assertion. -/
structure EnergyBlock {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) where
  dimension : ℕ
  embedding : (Fin dimension → ℝ) →ₗ[ℝ] (Fin H → ℝ)
  energyGram : Matrix (Fin dimension) (Fin dimension) ℝ
  normGram : Matrix (Fin dimension) (Fin dimension) ℝ
  energy_posDef : energyGram.PosDef
  energy_eq : ∀ u,
    primePowerWaveEnergy S M (embedding u) = u ⬝ᵥ energyGram *ᵥ u
  norm_eq : ∀ u,
    eichlerNormSq M (embedding u) = u ⬝ᵥ normGram *ᵥ u

/-- Canonical block data: both representation equalities are derived from
the existing Hecke matrices and the chosen finite embedding. -/
def EnergyBlock.ofEmbedding {H p : ℕ}
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) {d : ℕ}
    (J : Matrix (Fin H) (Fin d) ℝ)
    (hK : (J.transpose * HeckeEnergyGram.energyGram S M * J).PosDef) :
    EnergyBlock S M where
  dimension := d
  embedding := J.mulVecLin
  energyGram := J.transpose * HeckeEnergyGram.energyGram S M * J
  normGram := J.transpose * HeckeEnergyGram.normGram M * J
  energy_posDef := hK
  energy_eq := HeckeEnergyGram.embedded_energy S M J
  norm_eq := HeckeEnergyGram.embedded_norm M J

/-- Any admissible finite block supplies the exact adapter identity.
The adapted vector is explicitly defined by positive matrix square roots. -/
theorem block_adapter_identity {H p : ℕ}
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    (b : EnergyBlock S M) (alpha : ℝ)
    (hshift : (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram).PosSemidef)
    (U : (ℝ → ℝ) →ₗ[ℝ] (Fin b.dimension → ℝ)) (f : ℝ → ℝ) :
    primePowerWaveEnergy S M
        (b.embedding (GoldenEnergyAdapter.adaptedLift b.energyGram
          (alpha • b.energyGram - (1 / 8 : ℝ) • b.normGram) U f)) =
      alpha * primePowerWaveEnergy S M (b.embedding (U f)) -
        (1 / 8 : ℝ) * eichlerNormSq M (b.embedding (U f)) := by
  rw [b.energy_eq, b.energy_eq, b.norm_eq]
  exact GoldenEnergyAdapter.adaptedLift_energy b.energyGram b.normGram
    alpha b.energy_posDef hshift U f

/-- The golden weighted carrier discharges both finite positivity obligations
needed by the square-root adapter. -/
theorem golden_carrier_admissible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B G R : Matrix ι ι ℝ)
    (hgold : B * B + B = 1) (hself : G * B = B.transpose * G)
    (hG : G.PosDef) (beta : ℝ) (hbeta : 1 / 4 ≤ beta)
    (hR : R.PosSemidef) :
    let K := beta • (G * goldenLaplacian B) + R
    K.PosDef ∧ (K - (1 / 8 : ℝ) • G).PosSemidef := by
  dsimp
  have hs := golden_weighted_carrier_shift_posDef B G R
    hgold hself hG beta hbeta hR
  refine ⟨?_, hs.posSemidef⟩
  have hg : ((1 / 8 : ℝ) • G).PosSemidef :=
    hG.posSemidef.smul (by norm_num)
  have h := hs.add_posSemidef hg
  simpa only [sub_add_cancel] using h

/-- A constructor with no adapter-equality hypothesis.

The metrics, scales, block embeddings and unshifted linear maps are fixed for
the whole tower. The two remaining hypotheses refer to their actual Hecke
energies and Eichler norms. -/
noncomputable def ofEnergyBlocks
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (block : (k : ℕ) → EnergyBlock (G.tower (rung k)) (metric k))
    (scale : ℕ → ℝ)
    (hshift : ∀ k,
      (scale k • (block k).energyGram - (1 / 8 : ℝ) • (block k).normGram).PosSemidef)
    (U : (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (Fin (block k).dimension → ℝ))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => scale k * primePowerWaveEnergy (G.tower (rung k)) (metric k)
          ((block k).embedding (U k f)) - goldenPolyaLevelEnergy G rung f k)
        atTop (nhds 0))
    (hnorm : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k => eichlerNormSq (metric k) ((block k).embedding (U k f)) -
          variance f polyaMeasure) atTop (nhds 0)) :
    GoldenWindowLiftEstimates G rung where
  metric := metric
  scale := scale
  unshiftedLift k := (block k).embedding.comp (U k)
  adaptedLift k := (block k).embedding.comp
    (GoldenEnergyAdapter.adaptedLift (block k).energyGram
      (scale k • (block k).energyGram - (1 / 8 : ℝ) • (block k).normGram) (U k))
  adapter_identity k f := block_adapter_identity (block k) (scale k) (hshift k) (U k) f
  energy_tendsto := henergy
  norm_tendsto := hnorm

#print axioms block_adapter_identity
#print axioms EnergyBlock.ofEmbedding
#print axioms golden_carrier_admissible
#print axioms ofEnergyBlocks

end

end RHClose.GoldenWindowAdapter
