import RHClose.InvoluteQToP
import RHClose.GlobalBornSquareChannel

/-!
# InvolutedBornWave -- the endpoint acts on the complete squared Hecke wave

This module records the finite algebra in Tom Blackburn's proposed global
mechanism.  The ramified endpoint `T_P = W_P` is applied to the complete
all-tooth amplitude, not to one moving endpoint term.  Since it commutes with
every Hecke operator, a Fricke-odd seed makes the complete wave odd.  Its
interference with its involuted copy is therefore exactly a negative norm,
while its componentwise Born square is Fricke-even and has photon load equal
to the original norm square.

The final section formalizes the unequal-embedding positive-square identity
used in `GOLDEN_CROSS_PRIME_INTERFERENCE_2026-09-12.md`.  These are finite
identities.  They do not identify the photon load with Pólya variance, supply
the all-level arithmetic tower, or prove RH.
-/

namespace RHClose.InvolutedBornWave

open Matrix
open RHClose.HeckeLOperator RHClose.InvoluteQToP
open RHClose.GlobalBornSquareChannel
open RHClose.GoldenEighth

noncomputable section

variable {H p : ℕ}

/-- The real matrix underlying one index of an involuted integral Hecke tower. -/
def realHeckeMatrix (S : InvolutedHeckeTower H p) (n : ℕ) :
    Matrix (Fin H) (Fin H) ℝ :=
  (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)

/-- The complete finite Hecke amplitude.  The support may be the literal
prime-power set `Q^e ≤ P`; no diagonal/incoherent replacement is made before
the sum is squared. -/
def completeHeckeWave (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) : Fin H → ℝ :=
  ∑ n ∈ support, coefficient n • (realHeckeMatrix S n *ᵥ psi)

/-- The self-pairing of the complete coherent wave is exactly the full height
Gram contraction.  This exports the equality already used internally by the
older Gram-positivity proof and keeps every cross-index term. -/
theorem completeHeckeWave_ip_self_eq_heightGram
    (S : InvolutedHeckeTower H p)
    (P : RHClose.DeBruijnBudget.HeckeInnerProduct S.toHeckeTower)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) :
    P.ip (completeHeckeWave S support coefficient psi)
        (completeHeckeWave S support coefficient psi) =
      ∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n *
        RHClose.DeBruijnBudget.heightGram P psi m n := by
  classical
  let tooth : ℕ → (Fin H → ℝ) := fun n =>
    coefficient n • (realHeckeMatrix S n *ᵥ psi)
  have hsumLeft : ∀ (s : Finset ℕ) (w : Fin H → ℝ),
      P.ip (∑ n ∈ s, tooth n) w = ∑ n ∈ s, P.ip (tooth n) w := by
    intro s w
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        have h := P.smul_left 0 w w
        simpa using h
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, P.add_left, ih]
  have hsmulRight : ∀ (c : ℝ) (u v : Fin H → ℝ),
      P.ip u (c • v) = c * P.ip u v := by
    intro c u v
    rw [P.symm u (c • v), P.smul_left c v u, P.symm v u]
  have hsumRight : ∀ (s : Finset ℕ) (u : Fin H → ℝ),
      P.ip u (∑ n ∈ s, tooth n) = ∑ n ∈ s, P.ip u (tooth n) := by
    intro s u
    rw [P.symm u, hsumLeft s]
    apply Finset.sum_congr rfl
    intro n _
    exact P.symm (tooth n) u
  unfold completeHeckeWave
  rw [hsumLeft support,
    Finset.sum_congr rfl (fun m _ => hsumRight support (tooth m))]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  dsimp [tooth]
  rw [P.smul_left, hsmulRight]
  unfold RHClose.DeBruijnBudget.heightGram realHeckeMatrix
  ring

/-- The literal through-level wave.  With a von-Mangoldt coefficient the
non-prime-powers vanish automatically, so this one range contains exactly all
`Q^e ≤ P` teeth without relabeling the powers as base primes. -/
def completeThroughLevelWave (S : InvolutedHeckeTower H p)
    (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) : Fin H → ℝ :=
  completeHeckeWave S (Finset.Icc 1 p) coefficient psi

/-- Casting preserves the all-index commutation with the ramified endpoint. -/
theorem realHeckeMatrix_endpoint_commutes (S : InvolutedHeckeTower H p) (n : ℕ) :
    realHeckeMatrix S p * realHeckeMatrix S n =
      realHeckeMatrix S n * realHeckeMatrix S p := by
  have hcast := congrArg (Int.castRingHom ℝ).mapMatrix
    (level_operator_commutes S n)
  simp only [RingHom.mapMatrix_apply] at hcast
  rw [Matrix.map_mul, Matrix.map_mul] at hcast
  simpa [realHeckeMatrix] using hcast

/-- Every Hecke tooth generated from an odd seed remains odd under the
endpoint involution. -/
theorem heckeTooth_odd (S : InvolutedHeckeTower H p) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) (n : ℕ) :
    realHeckeMatrix S p *ᵥ (realHeckeMatrix S n *ᵥ psi) =
      -(realHeckeMatrix S n *ᵥ psi) := by
  calc
    realHeckeMatrix S p *ᵥ (realHeckeMatrix S n *ᵥ psi) =
        (realHeckeMatrix S p * realHeckeMatrix S n) *ᵥ psi :=
      Matrix.mulVec_mulVec psi (realHeckeMatrix S p) (realHeckeMatrix S n)
    _ = (realHeckeMatrix S n * realHeckeMatrix S p) *ᵥ psi := by
      rw [realHeckeMatrix_endpoint_commutes]
    _ = realHeckeMatrix S n *ᵥ (realHeckeMatrix S p *ᵥ psi) := by
      rw [Matrix.mulVec_mulVec]
    _ = -(realHeckeMatrix S n *ᵥ psi) := by rw [hodd, Matrix.mulVec_neg]

/-- The endpoint organizes the entire coherent wave: all cross-prime terms
remain inside one Fricke-odd vector. -/
theorem completeHeckeWave_odd (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi =
      -completeHeckeWave S support coefficient psi := by
  classical
  change (realHeckeMatrix S p).mulVecLin
      (∑ n ∈ support, coefficient n • (realHeckeMatrix S n *ᵥ psi)) =
    -(∑ n ∈ support, coefficient n • (realHeckeMatrix S n *ᵥ psi))
  simp only [map_sum, map_smul, Matrix.mulVecLin_apply,
    heckeTooth_odd S psi hodd, smul_neg, Finset.sum_neg_distrib]

/-- Every Hecke tooth preserves an arbitrary endpoint eigenvalue.  The odd
case above is `epsilon = -1`; keeping the sign explicit is needed for the
global golden family, whose Fricke signs are not uniform across levels. -/
theorem heckeTooth_endpoint_eigen (S : InvolutedHeckeTower H p)
    (psi : Fin H → ℝ) (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi) (n : ℕ) :
    realHeckeMatrix S p *ᵥ (realHeckeMatrix S n *ᵥ psi) =
      epsilon • (realHeckeMatrix S n *ᵥ psi) := by
  calc
    realHeckeMatrix S p *ᵥ (realHeckeMatrix S n *ᵥ psi) =
        (realHeckeMatrix S p * realHeckeMatrix S n) *ᵥ psi :=
      Matrix.mulVec_mulVec psi (realHeckeMatrix S p) (realHeckeMatrix S n)
    _ = (realHeckeMatrix S n * realHeckeMatrix S p) *ᵥ psi := by
      rw [realHeckeMatrix_endpoint_commutes]
    _ = realHeckeMatrix S n *ᵥ (realHeckeMatrix S p *ᵥ psi) := by
      rw [Matrix.mulVec_mulVec]
    _ = epsilon • (realHeckeMatrix S n *ᵥ psi) := by
      rw [hendpoint, Matrix.mulVec_smul]

/-- The endpoint eigenvalue acts on the complete coherent wave, not merely
on its terminal tooth. -/
theorem completeHeckeWave_endpoint_eigen (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ)
    (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi =
      epsilon • completeHeckeWave S support coefficient psi := by
  classical
  change (realHeckeMatrix S p).mulVecLin
      (∑ n ∈ support, coefficient n • (realHeckeMatrix S n *ᵥ psi)) =
    epsilon • (∑ n ∈ support,
      coefficient n • (realHeckeMatrix S n *ᵥ psi))
  simp only [map_sum, map_smul, Matrix.mulVecLin_apply,
    heckeTooth_endpoint_eigen S psi epsilon hendpoint, smul_smul,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comm]

/-- Diagonal weighted pairing; its self-pairing is `weightedNormSquare`. -/
def weightedPairing {ι : Type*} [Fintype ι]
    (weight u v : ι → ℝ) : ℝ :=
  ∑ i, weight i * u i * v i

/-- An odd complete wave interferes with its endpoint image by exactly the
negative of its full norm.  The norm contains every cross-prime term because
the Hecke sum was formed before this pairing. -/
theorem completeWave_endpoint_interference (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (weight : Fin H → ℝ)
    (psi : Fin H → ℝ) (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    weightedPairing weight (completeHeckeWave S support coefficient psi)
        (realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi) =
      -weightedNormSquare weight (completeHeckeWave S support coefficient psi) := by
  rw [completeHeckeWave_odd S support coefficient psi hodd]
  unfold weightedPairing weightedNormSquare
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply]
  ring

/-- Sign-aware endpoint interference for the whole golden family.  An
endpoint eigenpacket of sign `epsilon` has interference `epsilon` times its
complete norm; the old negative-norm theorem is the `epsilon = -1` branch. -/
theorem completeWave_endpoint_interference_eigen
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    weightedPairing weight (completeHeckeWave S support coefficient psi)
        (realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi) =
      epsilon * weightedNormSquare weight
        (completeHeckeWave S support coefficient psi) := by
  rw [completeHeckeWave_endpoint_eigen S support coefficient psi epsilon hendpoint]
  unfold weightedPairing weightedNormSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- If the endpoint matrix is the permutation `tau`, its complete odd wave
squares into the Fricke-even sector. -/
theorem completeWave_bornSquare_even (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ)
    (tau : Fin H → Fin H)
    (hperm : ∀ v i, (realHeckeMatrix S p *ᵥ v) i = v (tau i))
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    ∀ i, pointwiseSquare (completeHeckeWave S support coefficient psi) (tau i) =
      pointwiseSquare (completeHeckeWave S support coefficient psi) i := by
  apply pointwiseSquare_invariant_of_odd
  intro i
  rw [← hperm (completeHeckeWave S support coefficient psi) i]
  exact congrFun (completeHeckeWave_odd S support coefficient psi hodd) i

/-- The Fricke-even Born square's photon load is the norm square of the
complete coherent wave, with no loss of its cross-prime interference. -/
theorem completeWave_photonLoad_eq_normSquare (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (weight : Fin H → ℝ)
    (psi : Fin H → ℝ) :
    weightedPhotonLoad weight (completeHeckeWave S support coefficient psi) =
      weightedNormSquare weight (completeHeckeWave S support coefficient psi) :=
  weightedPhotonLoad_eq_weightedNormSquare _ _

/-- **The complete Born photon load is the full height Gram.**  With the
reciprocal Eichler metric, squaring the coherent Hecke wave and projecting its
componentwise square onto the constant mode retains every cross-index term
`m,n`; it is exactly the Gram contraction of the Hecke translates of `psi`.

This is the finite algebraic cusp-square-to-photon stitch.  Calling the right
side a Neron--Tate height still requires an arithmetic realization of `psi`,
and identifying its cofinal limit with the Polya variance remains separate. -/
theorem completeWave_photonLoad_eq_heightGram
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) (psi : Fin H → ℝ) :
    weightedPhotonLoad (fun i => 1 / M.weight i)
        (completeHeckeWave S support coefficient psi) =
      ∑ m ∈ support, ∑ n ∈ support, coefficient m * coefficient n *
        RHClose.DeBruijnBudget.heightGram M.toHeckeInnerProduct psi m n := by
  rw [completeWave_photonLoad_eq_normSquare]
  rw [← completeHeckeWave_ip_self_eq_heightGram
    S M.toHeckeInnerProduct support coefficient psi]
  unfold weightedNormSquare HeckeEichlerMetric.toHeckeInnerProduct
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- On a simultaneous Hecke eigenline the regenerated photon load is one
perfect square times the positive Eichler height.  This composes the complete
Born-wave identity with `heightGram_eigen_sq`; it adds no arithmetic or
analytic realization hypothesis. -/
theorem completeWave_photonLoad_eigen_sq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient lambda : ℕ → ℝ) (psi : Fin H → ℝ)
    (heigen : ∀ n ∈ support,
      realHeckeMatrix S n *ᵥ psi = lambda n • psi) :
    weightedPhotonLoad (fun i => 1 / M.weight i)
        (completeHeckeWave S support coefficient psi) =
      (∑ n ∈ support, coefficient n * lambda n) ^ 2 *
        M.toHeckeInnerProduct.ip psi psi := by
  rw [completeWave_photonLoad_eq_heightGram S M support coefficient psi]
  exact RHClose.DeBruijnBudget.heightGram_eigen_sq
    M.toHeckeInnerProduct psi support coefficient lambda heigen

/-- **Kohnen-height specialization of the complete Born wave.**  Suppose a
chosen arithmetic packet has reciprocal-Eichler norm
`heightScale * kohnenCoefficient^2`.  Then every Hecke tooth and every
cross-tooth term assemble into the single square predicted by
Gross--Kohnen--Zagier:

`heightScale * (kohnenCoefficient * sum_n coefficient_n lambda_n)^2`.

At level 167, thesis receipt 110 supplies the signed Kohnen coefficients and
receipt 104 supplies the two real-place height scales.  This theorem performs
their finite algebraic composition once that arithmetic norm identity is
provided; it does not assert the identity or a cofinal Pólya limit. -/
theorem completeWave_photonLoad_of_kohnen_height
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (support : Finset ℕ) (coefficient lambda : ℕ → ℝ) (psi : Fin H → ℝ)
    (heigen : ∀ n ∈ support,
      realHeckeMatrix S n *ᵥ psi = lambda n • psi)
    (heightScale kohnenCoefficient : ℝ)
    (hheight : M.toHeckeInnerProduct.ip psi psi =
      heightScale * kohnenCoefficient ^ 2) :
    weightedPhotonLoad (fun i => 1 / M.weight i)
        (completeHeckeWave S support coefficient psi) =
      heightScale *
        (kohnenCoefficient * (∑ n ∈ support, coefficient n * lambda n)) ^ 2 := by
  rw [completeWave_photonLoad_eigen_sq
    S M support coefficient lambda psi heigen, hheight]
  ring

/-- The complete through-level version of the endpoint interference identity.
This is the direct `all Q^e ≤ P` specialization. -/
theorem completeThroughLevelWave_endpoint_interference
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ)
    (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    weightedPairing weight (completeThroughLevelWave S coefficient psi)
        (realHeckeMatrix S p *ᵥ completeThroughLevelWave S coefficient psi) =
      -weightedNormSquare weight (completeThroughLevelWave S coefficient psi) := by
  exact completeWave_endpoint_interference S (Finset.Icc 1 p) coefficient weight psi hodd

/-- The fixed-`q=2` golden orbit trace supplies exactly `1/8` to the photon
load regenerated by the whole involuted wave.  This is a finite normalization
identity; calling that load the continuum Pólya variance still requires the
window realization and its norm limit. -/
theorem goldenOrbitPhase_photonLoad_eq_neg_eighth_endpointInterference
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 *
        weightedPhotonLoad weight (completeHeckeWave S support coefficient psi) =
      -(1 / 8 : ℝ) *
        weightedPairing weight (completeHeckeWave S support coefficient psi)
          (realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi) := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    completeWave_photonLoad_eq_normSquare,
    completeWave_endpoint_interference S support coefficient weight psi hodd]
  ring

/-- **All-sign golden endpoint formula.**  If the golden packet has Fricke
sign `epsilon` with `epsilon^2 = 1`, the sign-corrected endpoint interference
always regenerates the same positive `1/8` photon load.  Hence the construction
does not require every golden level to lie in the Fricke-odd branch. -/
theorem goldenOrbitPhase_photonLoad_eq_signed_eighth_endpointInterference
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) (weight : Fin H → ℝ) (psi : Fin H → ℝ)
    (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi)
    (hepsilon : epsilon ^ 2 = 1)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 *
        weightedPhotonLoad weight (completeHeckeWave S support coefficient psi) =
      (epsilon / 8) *
        weightedPairing weight (completeHeckeWave S support coefficient psi)
          (realHeckeMatrix S p *ᵥ completeHeckeWave S support coefficient psi) := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    completeWave_photonLoad_eq_normSquare,
    completeWave_endpoint_interference_eigen
      S support coefficient weight psi epsilon hendpoint]
  calc
    (1 / 8 : ℝ) * weightedNormSquare weight
        (completeHeckeWave S support coefficient psi) =
      (epsilon ^ 2 / 8) * weightedNormSquare weight
        (completeHeckeWave S support coefficient psi) := by rw [hepsilon]
    _ = (epsilon / 8) *
        (epsilon * weightedNormSquare weight
          (completeHeckeWave S support coefficient psi)) := by ring

/-! ## The actual vector-valued window wave

The scalar wave above is useful algebraically but a fixed eigenline alone
cannot carry every window variance.  The required object keeps a separate
window vector `v_n` at each tooth.  The endpoint acts only on the Brandt-cell
factor, while the complete square retains all `m,n` inner products in the
window factor.
-/

/-- Complete cell-by-window amplitude
`sum_n (T_n psi)(i) * v_n(t)`. -/
def fiberedCompleteHeckeWave {κ : Type*} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (windowTooth : ℕ → κ → ℝ)
    (psi : Fin H → ℝ) : Fin H × κ → ℝ :=
  fun z => completeHeckeWave S support (fun n => windowTooth n z.2) psi z.1

/-- The endpoint acts on the Brandt-cell coordinate and leaves the window
coordinate untouched. -/
def endpointOnCell {κ : Type*} (S : InvolutedHeckeTower H p)
    (wave : Fin H × κ → ℝ) : Fin H × κ → ℝ :=
  fun z => (realHeckeMatrix S p *ᵥ (fun j => wave (j, z.2))) z.1

/-- A Fricke-odd cell seed makes the entire vector-valued, cross-prime window
wave odd.  No relation between the separate `windowTooth n` vectors is used. -/
theorem fiberedCompleteHeckeWave_odd {κ : Type*}
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (windowTooth : ℕ → κ → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    endpointOnCell S (fiberedCompleteHeckeWave S support windowTooth psi) =
      -fiberedCompleteHeckeWave S support windowTooth psi := by
  funext z
  exact congrFun
    (completeHeckeWave_odd S support (fun n => windowTooth n z.2) psi hodd) z.1

/-- Sign-aware endpoint action on the cell-by-window wave.  This is the form
used across golden levels with either Fricke sign. -/
theorem fiberedCompleteHeckeWave_endpoint_eigen {κ : Type*}
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (windowTooth : ℕ → κ → ℝ) (psi : Fin H → ℝ) (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    endpointOnCell S (fiberedCompleteHeckeWave S support windowTooth psi) =
      epsilon • fiberedCompleteHeckeWave S support windowTooth psi := by
  funext z
  exact congrFun
    (completeHeckeWave_endpoint_eigen S support
      (fun n => windowTooth n z.2) psi epsilon hendpoint) z.1

/-- Product-weight pairing on the finite cell-by-window carrier. -/
def fiberedWeightedPairing {κ : Type*} [Fintype κ]
    (cellWeight : Fin H → ℝ) (windowWeight : κ → ℝ)
    (u v : Fin H × κ → ℝ) : ℝ :=
  ∑ i, ∑ t, cellWeight i * windowWeight t * u (i, t) * v (i, t)

/-- Product-weight norm square on the same carrier. -/
def fiberedWeightedNormSquare {κ : Type*} [Fintype κ]
    (cellWeight : Fin H → ℝ) (windowWeight : κ → ℝ)
    (wave : Fin H × κ → ℝ) : ℝ :=
  ∑ i, ∑ t, cellWeight i * windowWeight t * wave (i, t) ^ 2

/-- The endpoint interference of the actual vector-valued window wave is the
negative complete norm.  Expanding that norm produces every cross-prime
window inner product. -/
theorem fiberedWave_endpoint_interference {κ : Type*} [Fintype κ]
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (windowTooth : ℕ → κ → ℝ) (cellWeight : Fin H → ℝ)
    (windowWeight : κ → ℝ) (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    fiberedWeightedPairing cellWeight windowWeight
        (fiberedCompleteHeckeWave S support windowTooth psi)
        (endpointOnCell S (fiberedCompleteHeckeWave S support windowTooth psi)) =
      -fiberedWeightedNormSquare cellWeight windowWeight
        (fiberedCompleteHeckeWave S support windowTooth psi) := by
  rw [fiberedCompleteHeckeWave_odd S support windowTooth psi hodd]
  unfold fiberedWeightedPairing fiberedWeightedNormSquare
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.neg_apply]
  ring

/-- The endpoint interference of the vector-valued wave with arbitrary
Fricke sign.  Every cross-tooth window inner product is retained. -/
theorem fiberedWave_endpoint_interference_eigen {κ : Type*} [Fintype κ]
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (windowTooth : ℕ → κ → ℝ) (cellWeight : Fin H → ℝ)
    (windowWeight : κ → ℝ) (psi : Fin H → ℝ) (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi) :
    fiberedWeightedPairing cellWeight windowWeight
        (fiberedCompleteHeckeWave S support windowTooth psi)
        (endpointOnCell S (fiberedCompleteHeckeWave S support windowTooth psi)) =
      epsilon * fiberedWeightedNormSquare cellWeight windowWeight
        (fiberedCompleteHeckeWave S support windowTooth psi) := by
  rw [fiberedCompleteHeckeWave_endpoint_eigen
    S support windowTooth psi epsilon hendpoint]
  unfold fiberedWeightedPairing fiberedWeightedNormSquare
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The photon load of the fiberwise Born square. -/
def fiberedPhotonLoad {κ : Type*} [Fintype κ]
    (cellWeight : Fin H → ℝ) (windowWeight : κ → ℝ)
    (wave : Fin H × κ → ℝ) : ℝ :=
  ∑ i, ∑ t, cellWeight i * windowWeight t * pointwiseSquare wave (i, t)

/-- The vector-valued Born photon load is exactly the complete wave norm. -/
theorem fiberedPhotonLoad_eq_normSquare {κ : Type*} [Fintype κ]
    (cellWeight : Fin H → ℝ) (windowWeight : κ → ℝ)
    (wave : Fin H × κ → ℝ) :
    fiberedPhotonLoad cellWeight windowWeight wave =
      fiberedWeightedNormSquare cellWeight windowWeight wave := by
  rfl

/-- The golden orbit phase normalizes the vector-valued photon load by the
same exact `1/8` as the negative complete-wave endpoint interference. -/
theorem goldenOrbitPhase_fiberedPhotonLoad_eq_neg_eighth_interference
    {κ : Type*} [Fintype κ] (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (windowTooth : ℕ → κ → ℝ)
    (cellWeight : Fin H → ℝ) (windowWeight : κ → ℝ)
    (psi : Fin H → ℝ) (hodd : realHeckeMatrix S p *ᵥ psi = -psi)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 *
        fiberedPhotonLoad cellWeight windowWeight
          (fiberedCompleteHeckeWave S support windowTooth psi) =
      -(1 / 8 : ℝ) *
        fiberedWeightedPairing cellWeight windowWeight
          (fiberedCompleteHeckeWave S support windowTooth psi)
          (endpointOnCell S (fiberedCompleteHeckeWave S support windowTooth psi)) := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    fiberedPhotonLoad_eq_normSquare,
    fiberedWave_endpoint_interference S support windowTooth cellWeight windowWeight psi hodd]
  ring

/-- All-sign golden normalization for the actual vector-valued window wave.
The factor `epsilon` removes the varying Fricke sign without deleting either
branch of the golden family. -/
theorem goldenOrbitPhase_fiberedPhotonLoad_eq_signed_eighth_interference
    {κ : Type*} [Fintype κ] (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (windowTooth : ℕ → κ → ℝ)
    (cellWeight : Fin H → ℝ) (windowWeight : κ → ℝ)
    (psi : Fin H → ℝ) (epsilon : ℝ)
    (hendpoint : realHeckeMatrix S p *ᵥ psi = epsilon • psi)
    (hepsilon : epsilon ^ 2 = 1)
    (a b : ℝ) (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    orbitTraceCosSq (a + b) 2 *
        fiberedPhotonLoad cellWeight windowWeight
          (fiberedCompleteHeckeWave S support windowTooth psi) =
      (epsilon / 8) *
        fiberedWeightedPairing cellWeight windowWeight
          (fiberedCompleteHeckeWave S support windowTooth psi)
          (endpointOnCell S (fiberedCompleteHeckeWave S support windowTooth psi)) := by
  rw [goldenOrbitTraceCosSq_eq_eighth a b ha hb hab,
    fiberedPhotonLoad_eq_normSquare,
    fiberedWave_endpoint_interference_eigen S support windowTooth
      cellWeight windowWeight psi epsilon hendpoint]
  calc
    (1 / 8 : ℝ) * fiberedWeightedNormSquare cellWeight windowWeight
        (fiberedCompleteHeckeWave S support windowTooth psi) =
      (epsilon ^ 2 / 8) * fiberedWeightedNormSquare cellWeight windowWeight
        (fiberedCompleteHeckeWave S support windowTooth psi) := by rw [hepsilon]
    _ = (epsilon / 8) *
        (epsilon * fiberedWeightedNormSquare cellWeight windowWeight
          (fiberedCompleteHeckeWave S support windowTooth psi)) := by ring

/-! ## The midpoint window reflection and the diagonal involution

The analytic reflection need not be identified with Fricke.  They act on the
two factors of the cell-by-window wave.  Midpoint-aligned jump vectors are odd
under window reflection, while a Fricke-odd seed makes every arithmetic tooth
odd under the endpoint.  Hence the complete amplitude is fixed by the product
of the two involutions and its Born square is even under each one separately.
-/

/-- Reflection on the window coordinate of a fibered wave. -/
def windowReflection {κ : Type*} (tau : κ → κ)
    (wave : Fin H × κ → ℝ) : Fin H × κ → ℝ :=
  fun z => wave (z.1, tau z.2)

/-- The endpoint and window reflections act on separate tensor factors. -/
def diagonalEndpointReflection {κ : Type*} (S : InvolutedHeckeTower H p)
    (tau : κ → κ) (wave : Fin H × κ → ℝ) : Fin H × κ → ℝ :=
  endpointOnCell S (windowReflection tau wave)

/-- A common odd reflection law for every window tooth makes the complete
window factor odd without deleting any cross-tooth term. -/
theorem fiberedCompleteHeckeWave_window_odd {κ : Type*}
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (windowTooth : ℕ → κ → ℝ) (psi : Fin H → ℝ) (tau : κ → κ)
    (hwindow : ∀ n ∈ support, ∀ t, windowTooth n (tau t) = -windowTooth n t) :
    windowReflection tau (fiberedCompleteHeckeWave S support windowTooth psi) =
      -fiberedCompleteHeckeWave S support windowTooth psi := by
  funext z
  unfold windowReflection fiberedCompleteHeckeWave completeHeckeWave
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hwindow n hn z.2]
  simp

/-- The endpoint action is linear under negation. -/
theorem endpointOnCell_neg {κ : Type*} (S : InvolutedHeckeTower H p)
    (wave : Fin H × κ → ℝ) :
    endpointOnCell S (-wave) = -endpointOnCell S wave := by
  funext z
  unfold endpointOnCell
  change (realHeckeMatrix S p *ᵥ -(fun j => wave (j, z.2))) z.1 =
    -(realHeckeMatrix S p *ᵥ (fun j => wave (j, z.2))) z.1
  rw [Matrix.mulVec_neg]
  rfl

/-- The complete wave is odd under each factor and therefore even under their
diagonal product `W_P ⊗ R`.  This supplies the canonical joint involution; no
identification of the arithmetic and analytic reflections is assumed. -/
theorem fiberedCompleteHeckeWave_diagonal_even {κ : Type*}
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (windowTooth : ℕ → κ → ℝ) (psi : Fin H → ℝ) (tau : κ → κ)
    (hcell : realHeckeMatrix S p *ᵥ psi = -psi)
    (hwindow : ∀ n ∈ support, ∀ t, windowTooth n (tau t) = -windowTooth n t) :
    diagonalEndpointReflection S tau
        (fiberedCompleteHeckeWave S support windowTooth psi) =
      fiberedCompleteHeckeWave S support windowTooth psi := by
  unfold diagonalEndpointReflection
  rw [fiberedCompleteHeckeWave_window_odd S support windowTooth psi tau hwindow,
    endpointOnCell_neg,
    fiberedCompleteHeckeWave_odd S support windowTooth psi hcell]
  simp

/-- The literal midpoint-aligned weighted jump vector. -/
def midpointJump (phi f : ℝ → ℝ) (u t : ℝ) : ℝ :=
  Real.sqrt (phi (t - u / 2) * phi (t + u / 2)) *
    (f (t + u / 2) - f (t - u / 2))

/-- Even ground state and window make every midpoint-aligned jump odd under
the same reflection `t ↦ -t`, independently of its displacement `u`. -/
theorem midpointJump_odd (phi f : ℝ → ℝ) (hphi : Function.Even phi)
    (hf : Function.Even f) (u t : ℝ) :
    midpointJump phi f u (-t) = -midpointJump phi f u t := by
  rw [midpointJump, midpointJump]
  have hminus : -t - u / 2 = -(t + u / 2) := by ring
  have hplus : -t + u / 2 = -(t - u / 2) := by ring
  rw [hminus, hplus, hphi (t + u / 2), hphi (t - u / 2),
    hf (t + u / 2), hf (t - u / 2)]
  rw [mul_comm (phi (t + u / 2)) (phi (t - u / 2))]
  ring

/-- The four-endpoint identity behind the exact half-ratio/half-product
decomposition of a negative centered cross term. -/
theorem negative_cross_eq_halfRatio_sub_halfProduct (u v x y : ℝ) :
    -2 * (u - v) * (x - y) =
      (u - x) ^ 2 + (v - y) ^ 2 - (u - y) ^ 2 - (v - x) ^ 2 := by
  ring

/-- Weighted form of the same four-endpoint identity. -/
theorem weighted_negative_cross_eq_halfRatio_sub_halfProduct
    (weight u v x y : ℝ) :
    weight * (-2 * (u - v) * (x - y)) =
      weight * ((u - x) ^ 2 + (v - y) ^ 2 -
        (u - y) ^ 2 - (v - x) ^ 2) := by
  rw [negative_cross_eq_halfRatio_sub_halfProduct]

/-! ## Unequal golden embeddings leave a manifestly nonnegative remainder -/

/-- Relative imbalance of the two positive embedding weights. -/
def embeddingImbalance (weightPlus weightMinus : ℝ) : ℝ :=
  (weightPlus - weightMinus) / (weightPlus + weightMinus)

/-- Pointwise form of the exact two-embedding Born decomposition.  Summing
this identity against any nonnegative cell metric gives the vector-valued
formula in the cross-prime note. -/
theorem unequalEmbedding_square_decomposition
    (weightPlus weightMinus r x y : ℝ)
    (hsum : weightPlus + weightMinus ≠ 0) :
    (weightPlus * (x + r * y) ^ 2 + weightMinus * (x - r * y) ^ 2) /
        (weightPlus + weightMinus) =
      (x + embeddingImbalance weightPlus weightMinus * r * y) ^ 2 +
        (4 * weightPlus * weightMinus / (weightPlus + weightMinus) ^ 2) *
          (r * y) ^ 2 := by
  unfold embeddingImbalance
  field_simp [hsum]
  ring

/-- Positive embedding weights make the residual coefficient in the preceding
decomposition nonnegative. -/
theorem unequalEmbedding_remainder_nonneg
    {weightPlus weightMinus : ℝ} (hplus : 0 < weightPlus)
    (hminus : 0 < weightMinus) :
    0 ≤ 4 * weightPlus * weightMinus / (weightPlus + weightMinus) ^ 2 := by
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hplus.le) hminus.le)
    (sq_nonneg _)

/-- The part of the complete two-embedding square left after extracting the
golden-normalized photon channel. -/
def goldenEmbeddingRemainder
    (weightPlus weightMinus r x y : ℝ) : ℝ :=
  (7 / 8 : ℝ) *
      (x + embeddingImbalance weightPlus weightMinus * r * y) ^ 2 +
    (4 * weightPlus * weightMinus / (weightPlus + weightMinus) ^ 2) *
      (r * y) ^ 2

/-- **Golden photon plus nonnegative remainder.**  The complete weighted
two-embedding Born square is the photon square with the orbit-trace `1/8`
normalization, plus an explicit residual sum of squares. -/
theorem unequalEmbedding_square_eq_goldenPhoton_add_remainder
    (weightPlus weightMinus r x y a b : ℝ)
    (hsum : weightPlus + weightMinus ≠ 0)
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (weightPlus * (x + r * y) ^ 2 + weightMinus * (x - r * y) ^ 2) /
        (weightPlus + weightMinus) =
      orbitTraceCosSq (a + b) 2 *
          (x + embeddingImbalance weightPlus weightMinus * r * y) ^ 2 +
        goldenEmbeddingRemainder weightPlus weightMinus r x y := by
  rw [unequalEmbedding_square_decomposition weightPlus weightMinus r x y hsum,
    goldenOrbitTraceCosSq_eq_eighth a b ha hb hab]
  unfold goldenEmbeddingRemainder
  ring

/-- Positive embedding weights make the entire post-photon remainder
nonnegative. -/
theorem goldenEmbeddingRemainder_nonneg
    {weightPlus weightMinus r x y : ℝ}
    (hplus : 0 < weightPlus) (hminus : 0 < weightMinus) :
    0 ≤ goldenEmbeddingRemainder weightPlus weightMinus r x y := by
  unfold goldenEmbeddingRemainder
  exact add_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (unequalEmbedding_remainder_nonneg hplus hminus) (sq_nonneg _))

/-- Endpoint-interference form of the same identity.  If the coherent photon
wave is odd, its negative endpoint interference is its norm square, so the
golden photon term is literally `-1/8` times that interference. -/
theorem unequalEmbedding_square_eq_neg_goldenInterference_add_remainder
    (weightPlus weightMinus r x y endpoint a b : ℝ)
    (hsum : weightPlus + weightMinus ≠ 0)
    (hodd : endpoint =
      -(x + embeddingImbalance weightPlus weightMinus * r * y))
    (ha : a ^ 2 + a - 1 = 0) (hb : b ^ 2 + b - 1 = 0)
    (hab : a ≠ b) :
    (weightPlus * (x + r * y) ^ 2 + weightMinus * (x - r * y) ^ 2) /
        (weightPlus + weightMinus) =
      -orbitTraceCosSq (a + b) 2 *
          (x + embeddingImbalance weightPlus weightMinus * r * y) * endpoint +
        goldenEmbeddingRemainder weightPlus weightMinus r x y := by
  rw [hodd, unequalEmbedding_square_eq_goldenPhoton_add_remainder
    weightPlus weightMinus r x y a b hsum ha hb hab]
  ring

#print axioms realHeckeMatrix_endpoint_commutes
#print axioms completeHeckeWave_ip_self_eq_heightGram
#print axioms heckeTooth_odd
#print axioms completeHeckeWave_odd
#print axioms heckeTooth_endpoint_eigen
#print axioms completeHeckeWave_endpoint_eigen
#print axioms completeWave_endpoint_interference
#print axioms completeWave_endpoint_interference_eigen
#print axioms completeWave_bornSquare_even
#print axioms completeWave_photonLoad_eq_normSquare
#print axioms completeWave_photonLoad_eq_heightGram
#print axioms completeWave_photonLoad_eigen_sq
#print axioms completeWave_photonLoad_of_kohnen_height
#print axioms completeThroughLevelWave_endpoint_interference
#print axioms goldenOrbitPhase_photonLoad_eq_neg_eighth_endpointInterference
#print axioms goldenOrbitPhase_photonLoad_eq_signed_eighth_endpointInterference
#print axioms fiberedCompleteHeckeWave_odd
#print axioms fiberedCompleteHeckeWave_endpoint_eigen
#print axioms fiberedWave_endpoint_interference
#print axioms fiberedWave_endpoint_interference_eigen
#print axioms fiberedPhotonLoad_eq_normSquare
#print axioms goldenOrbitPhase_fiberedPhotonLoad_eq_neg_eighth_interference
#print axioms goldenOrbitPhase_fiberedPhotonLoad_eq_signed_eighth_interference
#print axioms fiberedCompleteHeckeWave_window_odd
#print axioms endpointOnCell_neg
#print axioms fiberedCompleteHeckeWave_diagonal_even
#print axioms midpointJump_odd
#print axioms negative_cross_eq_halfRatio_sub_halfProduct
#print axioms weighted_negative_cross_eq_halfRatio_sub_halfProduct
#print axioms unequalEmbedding_square_decomposition
#print axioms unequalEmbedding_remainder_nonneg
#print axioms unequalEmbedding_square_eq_goldenPhoton_add_remainder
#print axioms goldenEmbeddingRemainder_nonneg
#print axioms unequalEmbedding_square_eq_neg_goldenInterference_add_remainder

end

end RHClose.InvolutedBornWave
