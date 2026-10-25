import RHClose.KreinThreeColorClose
import RHClose.ThreeColorGoldenConstructor
import RHClose.OctantDoubleCopyKrein

/-!
# OctantHeckeBridge -- Ward + Born + Krein + complex time + φ-scalar → RH

Five bricks compose the chain from the octant double copy to the Riemann
hypothesis:

1. **Ward identity** (`n ∈ Finset.Ico 1 p`): the photon coefficient vanishes.
   The complete Hecke operator sums from `n = 1`, not `n = 0`.

2. **Born rule** (`coherentHorizonTraceSquare = trace(A²)`): the physical
   probability is the squared amplitude of the coherent wave.

3. **Complex time** (`coherentHorizonCoefficient = forward + reflected`):
   the real axis of the involution carries the forward wave; the reflected
   wave is its complex-time partner.  Their coherent sum is the Ward-centered
   coefficient.

4. **Krein cancellation** (sector-exchange involutions on the double copy):
   the octant face-flip involutions kill all seven nontrivial character moments
   (`octantCopyMoment_eq_eighth`).  On the Hecke carrier, each color halving
   needs two conditions: the twisted moment vanishes (from the involution) and
   the cross-class identity holds (from equidistribution).

5. **φ-scalar field** (`GoldenPrimeWaveFamily`, `orbitTraceCosSq = 1/8`):
   the golden prime wave family at each level, with the orbit trace phase
   `cos²(θ) = 1/8 = (1/2)³` at `q = 2`.

The resulting chain: Ward removes the photon → Born squares the centered wave →
complex time adds the reflected partner → Krein kills the twisted moments via
sector-exchange involutions → two color halvings + one orientation halving give
`(1/2)³ = 1/8` → the sharp Pólya gap → RH.

## Remaining obligations

The theorem `riemannHypothesis_of_wardBornKrein` is conditional on:

* **Two twisted-moment conditions** (`htwist₂`, `htwist₃`): the one-sided
  character moments vanish at each level.  Discharged by sector-exchange swaps
  σ : ℕ → ℕ on the Hecke index (`twistedTraceMoment_eq_zero_of_swap`).

* **Two cross-class identities** (`hcross₂`, `hcross₃`): the chi-twisted
  trace square equals the untwisted one.  Follows from equidistribution of
  Hecke eigenvalues across residue classes (PNT in arithmetic progressions).

* **Born continuum limit** (`hfull`): the full coherent trace square tends
  to Pólya variance along the tower.

* **Orientation energy limit** (`henergy`): the orientation energy tends to
  Pólya weighted energy along the tower.

* **A concrete `GoldenPrimeWaveFamily` inhabitant** from the Brandt tower.
-/

namespace RHClose.OctantHeckeBridge

open Filter ProbabilityTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.KreinHeckeTwistedMoment
open RHClose.ThreeColorGoldenConstructor
open RHClose.KreinThreeColorClose
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.CanonicalHeckePacketTrace

noncomputable section

variable {H p : ℕ}

/-! ## Brick 4: Krein color halving on the Hecke carrier -/

/-- Two exact Krein color halvings compose to a factor of `1/4`. -/
theorem quarterTrace_of_two_halvings (S : InvolutedHeckeTower H p)
    (c chi₂ chi₃ : ℕ → ℝ) (eps₂ eps₃ : ℝ)
    (heps₂ : eps₂ ^ 2 = 1) (heps₃ : eps₃ ^ 2 = 1)
    (htwist₂ : twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p c) chi₂ = 0)
    (hcross₂ : twistedTraceMoment S (Finset.Ico 1 p)
      (fun n ↦ chi₂ n * coherentHorizonCoefficient p c n) (fun _ ↦ 1) =
      twistedTraceMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p c) (fun _ ↦ 1))
    (htwist₃ : twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p (colorSelect eps₂ chi₂ c)) chi₃ = 0)
    (hcross₃ : twistedTraceMoment S (Finset.Ico 1 p)
      (fun n ↦ chi₃ n * coherentHorizonCoefficient p
        (colorSelect eps₂ chi₂ c) n) (fun _ ↦ 1) =
      twistedTraceMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p (colorSelect eps₂ chi₂ c)) (fun _ ↦ 1)) :
    coherentHorizonTraceSquare S
        (colorSelect eps₃ chi₃ (colorSelect eps₂ chi₂ c)) =
      (1 / 4 : ℝ) * coherentHorizonTraceSquare S c := by
  rw [coherentHorizonTraceSquare_colorSelect_eq_half S
      (colorSelect eps₂ chi₂ c) heps₃ htwist₃ hcross₃,
    coherentHorizonTraceSquare_colorSelect_eq_half S c heps₂ htwist₂ hcross₂]
  ring

/-! ## Brick 4 + octant double copy: swap on ℕ discharges the twist -/

/-- A sector-exchange swap on the Hecke index discharges the twisted-moment
condition.  The swap `σ` reverses the character `chi`, preserves the coherent
coefficient, and preserves the Hecke trace Gram. -/
theorem twist_zero_of_swap (S : InvolutedHeckeTower H p)
    (c chi : ℕ → ℝ) (σ : ℕ → ℕ)
    (hmem : ∀ n ∈ Finset.Ico 1 p, σ n ∈ Finset.Ico 1 p)
    (hinv : ∀ n ∈ Finset.Ico 1 p, σ (σ n) = n)
    (hchi : ∀ n ∈ Finset.Ico 1 p, chi (σ n) = -chi n)
    (hcoef : ∀ n ∈ Finset.Ico 1 p,
      coherentHorizonCoefficient p c (σ n) = coherentHorizonCoefficient p c n)
    (hgram : ∀ m ∈ Finset.Ico 1 p, ∀ n ∈ Finset.Ico 1 p,
      waveTraceProduct S (σ m) (σ n) = waveTraceProduct S m n) :
    twistedTraceMoment S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p c) chi = 0 :=
  twistedTraceMoment_eq_zero_of_swap S hmem hinv hchi hcoef hgram

/-! ## Assembly: all five bricks → RH -/

/-- **RH from Ward + Born + Krein + complex time + φ-scalar.**

The five bricks:
- **φ-scalar**: the golden prime wave family `G` (Brick 5)
- **Ward + complex time**: `coherentHorizonCoefficient` (Bricks 1 + 3)
- **Krein**: two color halvings via `htwist` + `hcross` (Brick 4)
- **Born**: `hfull` — coherent trace → Pólya variance (Brick 2)
- **Orientation**: `henergy` — energy → Pólya energy

Two Krein color halvings give `1/4`; the parallelogram orientation halving
gives the third `1/2`; total `(1/2)³ = 1/8` times variance ≤ Pólya energy →
sharp gap → RH. -/
theorem riemannHypothesis_of_wardBornKrein
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (chi₂ chi₃ : ℕ → ℝ) {eps₂ eps₃ : ℝ}
    (heps₂ : eps₂ ^ 2 = 1) (heps₃ : eps₃ ^ 2 = 1)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    -- Krein: twisted moments vanish (sector-exchange involutions)
    (htwist₂ : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f → ∀ k : ℕ,
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        chi₂ = 0)
    -- Krein: cross-class identities (equidistribution)
    (hcross₂ : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f → ∀ k : ℕ,
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (fun n ↦ chi₂ n * coherentHorizonCoefficient
          (G.levelPrime (rung k)) (window x f k) n)
        (fun _ ↦ 1) =
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
        (fun _ ↦ 1))
    (htwist₃ : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f → ∀ k : ℕ,
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps₂ chi₂ (window x f k)))
        chi₃ = 0)
    (hcross₃ : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f → ∀ k : ℕ,
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (fun n ↦ chi₃ n * coherentHorizonCoefficient
          (G.levelPrime (rung k))
          (colorSelect eps₂ chi₂ (window x f k)) n)
        (fun _ ↦ 1) =
      twistedTraceMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (colorSelect eps₂ chi₂ (window x f k)))
        (fun _ ↦ 1))
    -- Born: full coherent trace → Pólya variance
    (hfull : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (window x f k)) atTop (nhds (variance f polyaMeasure)))
    -- Orientation: energy → Pólya weighted energy
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k))
        (metric k)
        (colorSelect eps₃ chi₃ (colorSelect eps₂ chi₂ (window x f k))))
        atTop (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis := by
  apply riemannHypothesis_of_quarterTrace_and_energy G rung metric
    (fun x f k ↦ colorSelect eps₃ chi₃ (colorSelect eps₂ chi₂ (window x f k)))
    hlevels
  · intro x hx f hf
    have hq : ∀ k, coherentHorizonTraceSquare (G.tower (rung k))
        (colorSelect eps₃ chi₃ (colorSelect eps₂ chi₂ (window x f k))) =
        (1 / 4 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
          (window x f k) := fun k ↦
      quarterTrace_of_two_halvings (G.tower (rung k)) (window x f k)
        chi₂ chi₃ eps₂ eps₃ heps₂ heps₃
        (htwist₂ x hx f hf k) (hcross₂ x hx f hf k)
        (htwist₃ x hx f hf k) (hcross₃ x hx f hf k)
    simp_rw [hq]
    exact (hfull x hx f hf).const_mul (1 / 4 : ℝ)
  · exact henergy

#print axioms quarterTrace_of_two_halvings
#print axioms twist_zero_of_swap
#print axioms riemannHypothesis_of_wardBornKrein

end

end RHClose.OctantHeckeBridge
