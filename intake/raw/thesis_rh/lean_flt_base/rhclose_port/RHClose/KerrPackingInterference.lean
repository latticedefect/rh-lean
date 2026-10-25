import RHClose.InvolutedBornWave

/-!
# KerrPackingInterference -- the packing walk is the complete Hecke wave

This module records the exact interface isolated by Tom Blackburn's construction.
At a golden level `P`, the operators indexed by `Q^e ≤ P` are not independent
scalar coefficients: they are the successive shell actions on a selected sector
of the packed Kerr-cell geometry.  A single projection intertwines every packing
shell with the corresponding Hecke operator, and the terminal packing flip is
the level operator `T_P = W_P`.

The central result is `project_packingCompleteWave`: summing the physical shell
amplitudes first and then projecting is exactly the complete Hecke wave already
used by `InvolutedBornWave`.  Thus its square retains every cross-`Q` term.  If
the packing seed has endpoint sign `epsilon`, the complete physical wave has
the same sign, its endpoint interference is `epsilon` times its full norm, and
the sign-corrected golden orbit normalization supplies the exact factor `1/8`.

The structure below is the precise all-level realization obligation.  Receipt
`golden_kerr_packing_walk_2026_09_12` checks an exact three-mode algebraic
pullback at `P=167` for every prime and prime-power tooth through the level.
There the operators `K_n` are defined by pulling the already computed `T_n`
back through the selected basis; the receipt does not independently derive
those `K_n` from Kerr dynamics.  This file does not construct that physical
shell action, the cofinal family, or the analytic Pólya limits.
-/

namespace RHClose.KerrPackingInterference

open Matrix
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.GlobalBornSquareChannel
open RHClose.GoldenEighth

noncomputable section

variable {G H p : ℕ}

/-- A selected Kerr-packing sector carrying the complete Hecke shell action.

`packingStep n` is the physical action of the `n`-th shell on the selected
packing modes. `toBrandt` is one fixed projection to the Brandt cells.  The
intertwining law is required at every index, not only at `2` and the endpoint.
The last two fields say that the terminal shell is the packing involution and
organizes every preceding shell.
-/
structure KerrPackingHeckeRealization
    (S : InvolutedHeckeTower H p) (G : ℕ) where
  packingStep : ℕ → Matrix (Fin G) (Fin G) ℝ
  toBrandt : Matrix (Fin H) (Fin G) ℝ
  intertwines : ∀ n,
    toBrandt * packingStep n = realHeckeMatrix S n * toBrandt
  endpoint_involution : packingStep p * packingStep p = 1
  endpoint_commutes : ∀ n,
    packingStep p * packingStep n = packingStep n * packingStep p

/-- The physical coherent wave: all packing-shell amplitudes are added before
any norm or Born square is taken. -/
def packingCompleteWave {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (seed : Fin G → ℝ) : Fin G → ℝ :=
  ∑ n ∈ support, coefficient n • (R.packingStep n *ᵥ seed)

/-- The terminal packing shell is an involution. -/
theorem packing_endpoint_involution {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) :
    R.packingStep p * R.packingStep p = 1 :=
  R.endpoint_involution

/-- Every shell generated from a terminal-odd packing seed remains odd. -/
theorem packingTooth_odd {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (seed : Fin G → ℝ)
    (hodd : R.packingStep p *ᵥ seed = -seed) (n : ℕ) :
    R.packingStep p *ᵥ (R.packingStep n *ᵥ seed) =
      -(R.packingStep n *ᵥ seed) := by
  calc
    R.packingStep p *ᵥ (R.packingStep n *ᵥ seed) =
        (R.packingStep p * R.packingStep n) *ᵥ seed :=
      Matrix.mulVec_mulVec seed (R.packingStep p) (R.packingStep n)
    _ = (R.packingStep n * R.packingStep p) *ᵥ seed := by
      rw [R.endpoint_commutes]
    _ = R.packingStep n *ᵥ (R.packingStep p *ᵥ seed) := by
      rw [Matrix.mulVec_mulVec]
    _ = -(R.packingStep n *ᵥ seed) := by
      rw [hodd, Matrix.mulVec_neg]

/-- Every shell preserves an arbitrary terminal endpoint eigenvalue.  This is
the all-sign version needed by the measured golden family, whose endpoint
sign is not constant across levels. -/
theorem packingTooth_endpoint_eigen {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (seed : Fin G → ℝ)
    (epsilon : ℝ) (hendpoint : R.packingStep p *ᵥ seed = epsilon • seed)
    (n : ℕ) :
    R.packingStep p *ᵥ (R.packingStep n *ᵥ seed) =
      epsilon • (R.packingStep n *ᵥ seed) := by
  calc
    R.packingStep p *ᵥ (R.packingStep n *ᵥ seed) =
        (R.packingStep p * R.packingStep n) *ᵥ seed :=
      Matrix.mulVec_mulVec seed (R.packingStep p) (R.packingStep n)
    _ = (R.packingStep n * R.packingStep p) *ᵥ seed := by
      rw [R.endpoint_commutes]
    _ = R.packingStep n *ᵥ (R.packingStep p *ᵥ seed) := by
      rw [Matrix.mulVec_mulVec]
    _ = epsilon • (R.packingStep n *ᵥ seed) := by
      rw [hendpoint, Matrix.mulVec_smul]

/-- Walking through all `Q^e ≤ P` keeps the whole coherent packing wave in the
odd sector of the terminal flip. -/
theorem packingCompleteWave_odd {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (seed : Fin G → ℝ)
    (hodd : R.packingStep p *ᵥ seed = -seed) :
    R.packingStep p *ᵥ packingCompleteWave R support coefficient seed =
      -packingCompleteWave R support coefficient seed := by
  classical
  change (R.packingStep p).mulVecLin
      (∑ n ∈ support, coefficient n • (R.packingStep n *ᵥ seed)) =
    -(∑ n ∈ support, coefficient n • (R.packingStep n *ᵥ seed))
  simp only [map_sum, map_smul, Matrix.mulVecLin_apply,
    packingTooth_odd R seed hodd, smul_neg, Finset.sum_neg_distrib]

/-- Walking through all `Q^e ≤ P` preserves the terminal endpoint sign of the
seed, uniformly for both branches of the golden family. -/
theorem packingCompleteWave_endpoint_eigen {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (seed : Fin G → ℝ) (epsilon : ℝ)
    (hendpoint : R.packingStep p *ᵥ seed = epsilon • seed) :
    R.packingStep p *ᵥ packingCompleteWave R support coefficient seed =
      epsilon • packingCompleteWave R support coefficient seed := by
  classical
  change (R.packingStep p).mulVecLin
      (∑ n ∈ support, coefficient n • (R.packingStep n *ᵥ seed)) =
    epsilon • (∑ n ∈ support,
      coefficient n • (R.packingStep n *ᵥ seed))
  simp only [map_sum, map_smul, Matrix.mulVecLin_apply,
    packingTooth_endpoint_eigen R seed epsilon hendpoint, smul_smul,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comm]

/-- The exact all-shell bridge.  Projection after the physical coherent sum is
the same vector as the complete Hecke wave; no cross-shell term is discarded. -/
theorem project_packingCompleteWave {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (seed : Fin G → ℝ) :
    R.toBrandt *ᵥ packingCompleteWave R support coefficient seed =
      completeHeckeWave S support coefficient (R.toBrandt *ᵥ seed) := by
  classical
  unfold packingCompleteWave completeHeckeWave
  change R.toBrandt.mulVecLin
      (∑ n ∈ support, coefficient n • (R.packingStep n *ᵥ seed)) =
    ∑ n ∈ support, coefficient n •
      (realHeckeMatrix S n *ᵥ (R.toBrandt *ᵥ seed))
  simp only [map_sum, map_smul, Matrix.mulVecLin_apply]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  calc
    R.toBrandt *ᵥ (R.packingStep n *ᵥ seed) =
        (R.toBrandt * R.packingStep n) *ᵥ seed :=
      Matrix.mulVec_mulVec seed R.toBrandt (R.packingStep n)
    _ = (realHeckeMatrix S n * R.toBrandt) *ᵥ seed := by
      rw [R.intertwines]
    _ = realHeckeMatrix S n *ᵥ (R.toBrandt *ᵥ seed) := by
      rw [Matrix.mulVec_mulVec]

/-- Terminal oddness of a physical packing seed is carried to Fricke oddness
of its Brandt image by the endpoint case of the same intertwiner. -/
theorem projectedSeed_odd {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (seed : Fin G → ℝ)
    (hodd : R.packingStep p *ᵥ seed = -seed) :
    realHeckeMatrix S p *ᵥ (R.toBrandt *ᵥ seed) =
      -(R.toBrandt *ᵥ seed) := by
  calc
    realHeckeMatrix S p *ᵥ (R.toBrandt *ᵥ seed) =
        (realHeckeMatrix S p * R.toBrandt) *ᵥ seed :=
      Matrix.mulVec_mulVec seed (realHeckeMatrix S p) R.toBrandt
    _ = (R.toBrandt * R.packingStep p) *ᵥ seed := by
      rw [R.intertwines]
    _ = R.toBrandt *ᵥ (R.packingStep p *ᵥ seed) := by
      rw [Matrix.mulVec_mulVec]
    _ = -(R.toBrandt *ᵥ seed) := by
      rw [hodd, Matrix.mulVec_neg]

/-- The endpoint eigenvalue of a physical packing seed is carried unchanged
to its Brandt image by the endpoint case of the intertwiner. -/
theorem projectedSeed_endpoint_eigen {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (seed : Fin G → ℝ)
    (epsilon : ℝ) (hendpoint : R.packingStep p *ᵥ seed = epsilon • seed) :
    realHeckeMatrix S p *ᵥ (R.toBrandt *ᵥ seed) =
      epsilon • (R.toBrandt *ᵥ seed) := by
  calc
    realHeckeMatrix S p *ᵥ (R.toBrandt *ᵥ seed) =
        (realHeckeMatrix S p * R.toBrandt) *ᵥ seed :=
      Matrix.mulVec_mulVec seed (realHeckeMatrix S p) R.toBrandt
    _ = (R.toBrandt * R.packingStep p) *ᵥ seed := by
      rw [R.intertwines]
    _ = R.toBrandt *ᵥ (R.packingStep p *ᵥ seed) := by
      rw [Matrix.mulVec_mulVec]
    _ = epsilon • (R.toBrandt *ᵥ seed) := by
      rw [hendpoint, Matrix.mulVec_smul]

/-- The physical endpoint organizes the complete packing interference pattern:
its pairing with the coherent wave is exactly minus the complete norm. -/
theorem packingWave_endpoint_interference {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin G → ℝ) (seed : Fin G → ℝ)
    (hodd : R.packingStep p *ᵥ seed = -seed) :
    weightedPairing weight (packingCompleteWave R support coefficient seed)
        (R.packingStep p *ᵥ packingCompleteWave R support coefficient seed) =
      -weightedNormSquare weight
        (packingCompleteWave R support coefficient seed) := by
  rw [packingCompleteWave_odd R support coefficient seed hodd]
  unfold weightedPairing weightedNormSquare
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  ring

/-- Sign-aware physical endpoint interference.  The complete packing wave
retains every cross-shell term and pairs with its endpoint image as
`epsilon` times its full norm. -/
theorem packingWave_endpoint_interference_eigen
    {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin G → ℝ) (seed : Fin G → ℝ)
    (epsilon : ℝ)
    (hendpoint : R.packingStep p *ᵥ seed = epsilon • seed) :
    weightedPairing weight (packingCompleteWave R support coefficient seed)
        (R.packingStep p *ᵥ packingCompleteWave R support coefficient seed) =
      epsilon * weightedNormSquare weight
        (packingCompleteWave R support coefficient seed) := by
  rw [packingCompleteWave_endpoint_eigen
    R support coefficient seed epsilon hendpoint]
  unfold weightedPairing weightedNormSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The complete packing square is even under a terminal flip represented by
a permutation of the selected packing modes. -/
theorem packingWave_bornSquare_even {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (seed : Fin G → ℝ) (tau : Fin G → Fin G)
    (hperm : ∀ v i, (R.packingStep p *ᵥ v) i = v (tau i))
    (hodd : R.packingStep p *ᵥ seed = -seed) :
    ∀ i, pointwiseSquare (packingCompleteWave R support coefficient seed) (tau i) =
      pointwiseSquare (packingCompleteWave R support coefficient seed) i := by
  apply pointwiseSquare_invariant_of_odd
  intro i
  rw [← hperm (packingCompleteWave R support coefficient seed) i]
  exact congrFun (packingCompleteWave_odd R support coefficient seed hodd) i

/-- The golden `1/8` is the normalization of the photon load regenerated by
the complete physical interference pattern. -/
theorem goldenPackingPhotonLoad_eq_neg_eighth_interference
    {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin G → ℝ) (seed : Fin G → ℝ)
    (hodd : R.packingStep p *ᵥ seed = -seed)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 *
        weightedPhotonLoad weight
          (packingCompleteWave R support coefficient seed) =
      -(1 / 8 : ℝ) *
        weightedPairing weight
          (packingCompleteWave R support coefficient seed)
          (R.packingStep p *ᵥ packingCompleteWave R support coefficient seed) := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    weightedPhotonLoad_eq_weightedNormSquare,
    packingWave_endpoint_interference R support coefficient weight seed hodd]
  ring

/-- All-sign golden normalization for the physical packing wave.  Multiplying
the endpoint interference by its own sign retains both golden branches and
recovers the same positive `1/8` photon load. -/
theorem goldenPackingPhotonLoad_eq_signed_eighth_interference
    {S : InvolutedHeckeTower H p}
    (R : KerrPackingHeckeRealization S G) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin G → ℝ) (seed : Fin G → ℝ)
    (epsilon : ℝ)
    (hendpoint : R.packingStep p *ᵥ seed = epsilon • seed)
    (hepsilon : epsilon ^ 2 = 1)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 *
        weightedPhotonLoad weight
          (packingCompleteWave R support coefficient seed) =
      (epsilon / 8) *
        weightedPairing weight
          (packingCompleteWave R support coefficient seed)
          (R.packingStep p *ᵥ packingCompleteWave R support coefficient seed) := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    weightedPhotonLoad_eq_weightedNormSquare,
    packingWave_endpoint_interference_eigen
      R support coefficient weight seed epsilon hendpoint]
  calc
    (1 / 8 : ℝ) * weightedNormSquare weight
        (packingCompleteWave R support coefficient seed) =
      (epsilon ^ 2 / 8) * weightedNormSquare weight
        (packingCompleteWave R support coefficient seed) := by rw [hepsilon]
    _ = (epsilon / 8) *
        (epsilon * weightedNormSquare weight
          (packingCompleteWave R support coefficient seed)) := by ring

#print axioms packing_endpoint_involution
#print axioms packingTooth_odd
#print axioms packingTooth_endpoint_eigen
#print axioms packingCompleteWave_odd
#print axioms packingCompleteWave_endpoint_eigen
#print axioms project_packingCompleteWave
#print axioms projectedSeed_odd
#print axioms projectedSeed_endpoint_eigen
#print axioms packingWave_endpoint_interference
#print axioms packingWave_endpoint_interference_eigen
#print axioms packingWave_bornSquare_even
#print axioms goldenPackingPhotonLoad_eq_neg_eighth_interference
#print axioms goldenPackingPhotonLoad_eq_signed_eighth_interference

end

end RHClose.KerrPackingInterference
