import RHClose.GoldenPrimeToothWeight
import Mathlib.Tactic.Ring

/-!
# Degeneracy-map factorization for tooth-resolved theta coefficients

The selected supersingular-level results in the Anthropic FLT source provide
two degeneracy maps `D₀,D₁`, their weighted adjoints `A₀,A₁`, and the
composition laws

`Dᵢ Aᵢ = degree * I`, `D₀ A₁ = D₁ A₀ = T`.

This module records exactly the real finite-dimensional consequence needed by
the existing tooth-resolved carrier.  A proposed theta/Eichler--Selberg
coefficient map lands first in the vertex width coordinates.  Multiplication
by the width vector converts those coordinates to `HeckeEichlerMetric`'s
reciprocal convention.  The odd degeneracy branch then factors the actual
single-tooth Hecke Laplacian, and summing gives the current
`toothResolvedPrimeEnergy`.

No coefficient map is manufactured here.  In particular this module does not
prove the comb/archimedean/pole unfolding, either Pólya limit, or a bound
uniform in the golden level.
-/

namespace RHClose.ThetaDegeneracyTooth

noncomputable section

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.GoldenDiagonalPencil
open RHClose.ToothResolvedCarrier
open RHClose.GoldenPrimeToothWeight

variable {H p : ℕ}

/-- The finite weighted pairing used by the supersingular width and Petersson
models. -/
def widthPair {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) : ℝ :=
  ∑ i, w i * x i * y i

/-- Convert width coordinates `fᵢ` to the reciprocal Eichler coordinates
`vᵢ = wᵢ fᵢ` used by `waveLaplacianQuadratic`. -/
def eichlerMassScale {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) :
    (Fin H → ℝ) →ₗ[ℝ] (Fin H → ℝ) where
  toFun f i := M.weight i * f i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

@[simp]
theorem eichlerMassScale_apply {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (f : Fin H → ℝ) (i : Fin H) :
    eichlerMassScale M f i = M.weight i * f i :=
  rfl

/-- The reciprocal Eichler norm becomes the ordinary width/Petersson norm
after mass scaling. -/
theorem eichlerNormSq_massScale {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (f : Fin H → ℝ) :
    eichlerNormSq M (eichlerMassScale M f) =
      widthPair M.weight f f := by
  unfold eichlerNormSq widthPair
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_eq_iff (M.weight_pos i).ne']
  simp only [eichlerMassScale_apply]
  ring

/-! ## The photon/cuspidal split in the two coordinate conventions -/

/-- The degree functional in the width coordinates used by the supersingular
character lattice.  The source-side `characterLattice` is exactly its kernel. -/
def widthDegree {iota : Type*} [Fintype iota] (x : iota → ℝ) : ℝ :=
  ∑ i, x i

/-- The (unnormalized) coefficient of the all-ones photon in the reciprocal
Eichler metric.  Its kernel is the cuspidal/character-lattice hyperplane. -/
def eichlerPhotonMoment {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) : ℝ :=
  ∑ i, v i / M.weight i

/-- The explicit non-photon support predicate: reciprocal-Eichler orthogonality
to the all-ones Ward vector. -/
def eichlerCuspidalSupport {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) : Prop :=
  eichlerPhotonMoment M v = 0

/-- Squared norm of the all-ones photon in the reciprocal Eichler metric. -/
def eichlerPhotonMass {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) : ℝ :=
  ∑ i, 1 / M.weight i

/-- The reciprocal-Eichler coefficient of a vector on the all-ones photon. -/
def eichlerPhotonCoefficient {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) : ℝ :=
  eichlerPhotonMoment M v / eichlerPhotonMass M

/-- The explicit rank-one photon projection. -/
def eichlerPhotonProjection {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) : Fin H → ℝ :=
  fun _ => eichlerPhotonCoefficient M v

/-- What remains after the explicit photon projection. -/
def eichlerCuspidalRemainder {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) : Fin H → ℝ :=
  v - eichlerPhotonProjection M v

/-- The photon has strictly positive reciprocal-Eichler mass whenever the
Brandt space is nonempty. -/
theorem eichlerPhotonMass_pos {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (hH : 0 < H) :
    0 < eichlerPhotonMass M := by
  unfold eichlerPhotonMass
  apply Finset.sum_pos
  · intro i hi
    exact one_div_pos.mpr (M.weight_pos i)
  · exact Finset.univ_nonempty_iff.mpr ⟨0, hH⟩

/-- The all-ones photon is not in the explicit cuspidal support. -/
theorem realPhoton_not_eichlerCuspidalSupport
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) (hH : 0 < H) :
    ¬ eichlerCuspidalSupport M (fun _ => (1 : ℝ)) := by
  simpa [eichlerCuspidalSupport, eichlerPhotonMoment, eichlerPhotonMass,
    one_div] using (eichlerPhotonMass_pos M hH).ne'

/-- The rank-one photon projection has the same photon moment as the original
vector. -/
theorem eichlerPhotonMoment_projection
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (hH : 0 < H) (v : Fin H → ℝ) :
    eichlerPhotonMoment M (eichlerPhotonProjection M v) =
      eichlerPhotonMoment M v := by
  have hmass : eichlerPhotonMass M ≠ 0 := (eichlerPhotonMass_pos M hH).ne'
  unfold eichlerPhotonMoment eichlerPhotonProjection eichlerPhotonCoefficient
  calc
    (∑ i, (eichlerPhotonMoment M v / eichlerPhotonMass M) / M.weight i) =
        ∑ i, (eichlerPhotonMoment M v / eichlerPhotonMass M) *
          (1 / M.weight i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ =
        (eichlerPhotonMoment M v / eichlerPhotonMass M) *
          eichlerPhotonMass M := by
            unfold eichlerPhotonMass
            rw [Finset.mul_sum]
    _ = eichlerPhotonMoment M v := by
      exact div_mul_cancel₀ _ hmass

/-- Every vector splits exactly into its photon projection and a cuspidal
remainder. -/
theorem eichler_photon_cuspidal_decomposition
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (v : Fin H → ℝ) :
    v = eichlerPhotonProjection M v + eichlerCuspidalRemainder M v := by
  unfold eichlerCuspidalRemainder
  abel

/-- The explicit remainder has zero photon moment. -/
theorem eichlerCuspidalRemainder_mem_support
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (hH : 0 < H) (v : Fin H → ℝ) :
    eichlerCuspidalSupport M (eichlerCuspidalRemainder M v) := by
  unfold eichlerCuspidalSupport eichlerCuspidalRemainder eichlerPhotonMoment
  simp only [Pi.sub_apply, sub_div, Finset.sum_sub_distrib]
  have hproj := eichlerPhotonMoment_projection M hH v
  unfold eichlerPhotonMoment at hproj
  rw [hproj]
  ring

/-- Mass scaling identifies the source character-lattice equation with
reciprocal-Eichler orthogonality to the photon, with no spectral estimate and
no Deligne/Ramanujan input. -/
theorem eichlerPhotonMoment_massScale {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) (x : Fin H → ℝ) :
    eichlerPhotonMoment M (eichlerMassScale M x) = widthDegree x := by
  unfold eichlerPhotonMoment widthDegree
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_eq_iff (M.weight_pos i).ne']
  simp only [eichlerMassScale_apply]
  ring

/-- Consequently, a theta coefficient is in explicit cuspidal support after
mass scaling exactly when its original width coordinates have degree zero. -/
theorem eichlerCuspidalSupport_massScale_iff
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (x : Fin H → ℝ) :
    eichlerCuspidalSupport M (eichlerMassScale M x) ↔ widthDegree x = 0 := by
  unfold eichlerCuspidalSupport
  rw [eichlerPhotonMoment_massScale]

/-- Package a spectral lower bound stated on the explicit non-photon
hyperplane as the support-bearing floor expected by the `1/8` adapter.  This
removes the formerly opaque support predicate; positivity of the floor itself
remains a separate finite spectral input. -/
def eichlerCuspidalSpectralFloors
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n) :
    PrimeToothSpectralFloors S M where
  kappa := kappa
  support := fun _ v => eichlerCuspidalSupport M v
  kappa_nonneg := hkappa
  lower_bound := hlower

@[simp]
theorem eichlerCuspidalSpectralFloors_support
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n)
    (n : ℕ) (v : Fin H → ℝ) :
    (eichlerCuspidalSpectralFloors S M kappa hkappa hlower).support n v ↔
      eichlerCuspidalSupport M v :=
  Iff.rfl

/-- Real adjoint-pair data for one arithmetic tooth.

The FLT theorem's Hecke matrix has weighted symmetry and row sums after the
orientation used there.  Our carrier uses its transpose `B`; consequently the
cross compositions below are stated as `B.transpose`.  This prevents a silent
matrix-orientation identification.
-/
structure ThetaDegeneracyToothData
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (n : ℕ) where
  edgeDim : ℕ
  edgeWeight : Fin edgeDim → ℝ
  edgeWeight_pos : ∀ e, 0 < edgeWeight e
  down : Fin 2 → Matrix (Fin H) (Fin edgeDim) ℝ
  up : Fin 2 → Matrix (Fin edgeDim) (Fin H) ℝ
  weighted_adjoint : ∀ i (x : Fin H → ℝ) (y : Fin edgeDim → ℝ),
    widthPair M.weight (down i *ᵥ y) x =
      widthPair edgeWeight y (up i *ᵥ x)
  diagonal_comp : ∀ i,
    down i * up i = wavePhotonEigenvalue p n • (1 : Matrix (Fin H) (Fin H) ℝ)
  cross_zero_one :
    down 0 * up 1 =
      ((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose
  cross_one_zero :
    down 1 * up 0 =
      ((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose

/-- The unnormalized odd degeneracy branch `A₀-A₁`.  Its squared edge norm is
twice the Hecke Laplacian; division by `sqrt 2` gives the usual normalized
`J₋`. -/
def oddDegeneracyLift {S : InvolutedHeckeTower H p}
    {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) :
    (Fin H → ℝ) →ₗ[ℝ] (Fin D.edgeDim → ℝ) :=
  (D.up 0).mulVecLin - (D.up 1).mulVecLin

/-- The unnormalized even branch `A₀+A₁`. -/
def evenDegeneracyLift {S : InvolutedHeckeTower H p}
    {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) :
    (Fin H → ℝ) →ₗ[ℝ] (Fin D.edgeDim → ℝ) :=
  (D.up 0).mulVecLin + (D.up 1).mulVecLin

private theorem widthPair_sub_self {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) :
    widthPair w (x - y) (x - y) =
      widthPair w x x - widthPair w x y - widthPair w y x +
        widthPair w y y := by
  unfold widthPair
  simp only [Pi.sub_apply]
  calc
    (∑ i, w i * (x i - y i) * (x i - y i)) =
        ∑ i, (w i * x i * x i - w i * x i * y i -
          w i * y i * x i + w i * y i * y i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
    _ = (∑ i, w i * x i * x i) - (∑ i, w i * x i * y i) -
          (∑ i, w i * y i * x i) + (∑ i, w i * y i * y i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem widthPair_smul_left {ι : Type*} [Fintype ι]
    (w x y : ι → ℝ) (c : ℝ) :
    widthPair w (c • x) y = c * widthPair w x y := by
  unfold widthPair
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The FLT adjoint and companion composition laws give the exact odd-branch
factorization in width coordinates. -/
theorem oddDegeneracyLift_normSq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) (x : Fin H → ℝ) :
    widthPair D.edgeWeight (oddDegeneracyLift D x)
        (oddDegeneracyLift D x) =
      2 * (wavePhotonEigenvalue p n * widthPair M.weight x x -
        widthPair M.weight
          (((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x) x) := by
  let A0 := D.up 0 *ᵥ x
  let A1 := D.up 1 *ᵥ x
  have hdiag (i : Fin 2) :
      widthPair D.edgeWeight (D.up i *ᵥ x) (D.up i *ᵥ x) =
        wavePhotonEigenvalue p n * widthPair M.weight x x := by
    have hadj := D.weighted_adjoint i x (D.up i *ᵥ x)
    have hcomp : D.down i *ᵥ (D.up i *ᵥ x) =
        wavePhotonEigenvalue p n • x := by
      rw [Matrix.mulVec_mulVec, D.diagonal_comp i,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hcomp] at hadj
    rw [← hadj, widthPair_smul_left]
  have hcross01 :
      widthPair D.edgeWeight (D.up 1 *ᵥ x) (D.up 0 *ᵥ x) =
        widthPair M.weight
          (((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x) x := by
    have hadj := D.weighted_adjoint 0 x (D.up 1 *ᵥ x)
    have hcomp : D.down 0 *ᵥ (D.up 1 *ᵥ x) =
        ((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x := by
      rw [Matrix.mulVec_mulVec, D.cross_zero_one]
    rw [hcomp] at hadj
    exact hadj.symm
  have hcross10 :
      widthPair D.edgeWeight (D.up 0 *ᵥ x) (D.up 1 *ᵥ x) =
        widthPair M.weight
          (((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x) x := by
    have hadj := D.weighted_adjoint 1 x (D.up 0 *ᵥ x)
    have hcomp : D.down 1 *ᵥ (D.up 0 *ᵥ x) =
        ((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x := by
      rw [Matrix.mulVec_mulVec, D.cross_one_zero]
    rw [hcomp] at hadj
    exact hadj.symm
  change widthPair D.edgeWeight (A0 - A1) (A0 - A1) = _
  rw [widthPair_sub_self, hdiag 0, hdiag 1, hcross01, hcross10]
  ring

/-- The transpose/width dictionary: after `vᵢ=wᵢxᵢ`, the existing reciprocal
Eichler Hecke Laplacian is the width pairing of `degree*I-Bᵀ`. -/
theorem waveLaplacianQuadratic_massScale
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (x : Fin H → ℝ) (n : ℕ) :
    waveLaplacianQuadratic S M (eichlerMassScale M x) n =
      wavePhotonEigenvalue p n * widthPair M.weight x x -
        widthPair M.weight
          (((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x) x := by
  have hnorm :
      (∑ i, (eichlerMassScale M x i) ^ 2 / M.weight i) =
        widthPair M.weight x x := by
    unfold widthPair
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_eq_iff (M.weight_pos i).ne']
    simp only [eichlerMassScale_apply]
    ring
  have hhecke :
      (∑ i, ∑ j, (((S.toHeckeTower.T n i j : ℤ) : ℝ)) *
          (eichlerMassScale M x i * eichlerMassScale M x j) / M.weight i) =
        widthPair M.weight
          (((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x) x := by
    calc
      (∑ i, ∑ j, (((S.toHeckeTower.T n i j : ℤ) : ℝ)) *
          (eichlerMassScale M x i * eichlerMassScale M x j) / M.weight i) =
          ∑ i, ∑ j, (((S.toHeckeTower.T n i j : ℤ) : ℝ)) *
            (M.weight j * x j * x i) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              rw [div_eq_iff (M.weight_pos i).ne']
              simp only [eichlerMassScale_apply]
              ring
      _ = ∑ j, ∑ i, (((S.toHeckeTower.T n i j : ℤ) : ℝ)) *
            (M.weight j * x j * x i) := Finset.sum_comm
      _ = widthPair M.weight
          (((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ)).transpose *ᵥ x) x := by
            unfold widthPair Matrix.mulVec dotProduct
            simp only [Matrix.transpose_apply, Matrix.map_apply]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  unfold waveLaplacianQuadratic
  rw [hnorm, hhecke]

/-- For any proposed theta coefficient vector, the odd degeneracy branch is a
prescribed arithmetic factorization of the current tooth energy. -/
theorem waveLaplacianQuadratic_eq_half_odd_normSq
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) (x : Fin H → ℝ) :
    waveLaplacianQuadratic S M (eichlerMassScale M x) n =
      (1 / 2 : ℝ) * widthPair D.edgeWeight
        (oddDegeneracyLift D x) (oddDegeneracyLift D x) := by
  rw [waveLaplacianQuadratic_massScale,
    oddDegeneracyLift_normSq]
  ring

/-- Assemble one linear theta/Eichler--Selberg coefficient map per tooth into
the existing direct-sum carrier, with the width-to-Eichler conversion fixed. -/
def thetaCoefficientCarrier {S : InvolutedHeckeTower H p}
    (M : HeckeEichlerMetric S) {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ)) :
    W →ₗ[ℝ] (ℕ → Fin H → ℝ) where
  toFun f n := eichlerMassScale M (coeff n f)
  map_add' f g := by
    funext n i
    simp only [map_add, Pi.add_apply, eichlerMassScale_apply]
    ring
  map_smul' c f := by
    funext n i
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      eichlerMassScale_apply]
    ring

@[simp]
theorem thetaCoefficientCarrier_apply
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ)) (f : W) (n : ℕ) :
    thetaCoefficientCarrier M coeff f n = eichlerMassScale M (coeff n f) :=
  rfl

/-- The full tooth-resolved energy of a theta coefficient map is the sum of
the explicit odd degeneracy norms.  This is the finite-place part of the
desired unfolding; it does not identify the coefficients with Pólya windows. -/
theorem toothResolvedPrimeEnergy_thetaCoefficientCarrier
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W) :
    toothResolvedPrimeEnergy S M (thetaCoefficientCarrier M coeff f) =
      ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
        ((1 / 2 : ℝ) * widthPair (data n).edgeWeight
          (oddDegeneracyLift (data n) (coeff n f))
          (oddDegeneracyLift (data n) (coeff n f))) := by
  unfold toothResolvedPrimeEnergy
  apply Finset.sum_congr rfl
  intro n hn
  rw [thetaCoefficientCarrier_apply,
    waveLaplacianQuadratic_eq_half_odd_normSq]

/-- The norm side of the same coefficient map is exactly the weighted sum of
vertex Petersson/width norms.  Thus `norm_tendsto` becomes a concrete statement
about these coefficients rather than about an unspecified carrier vector. -/
theorem toothResolvedWeightedNormSq_thetaCoefficientCarrier
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (tau : ℕ → ℝ) (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ)) (f : W) :
    toothResolvedWeightedNormSq M tau (thetaCoefficientCarrier M coeff f) =
      ∑ n ∈ Finset.Icc 1 p,
        tau n * widthPair M.weight (coeff n f) (coeff n f) := by
  unfold toothResolvedWeightedNormSq
  apply Finset.sum_congr rfl
  intro n hn
  rw [thetaCoefficientCarrier_apply, eichlerNormSq_massScale]

/-- The selected `16 κ/q` trial weights and the FLT-style odd degeneracy
factorization meet in one finite inequality.  The explicit support premise is
where the theta coefficients must be shown to lie in the positive (cuspidal)
block; it cannot be dropped because the photon is a zero mode. -/
theorem eighth_primeWeight_widthNorm_le_oddEnergy
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (floors : PrimeToothSpectralFloors S M)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hsupport : ∀ n ∈ Finset.Icc 1 p,
      floors.support n (eichlerMassScale M (coeff n f))) :
    (1 / 8 : ℝ) *
        (∑ n ∈ Finset.Icc 1 p, primeToothNormWeight floors n *
          widthPair M.weight (coeff n f) (coeff n f)) ≤
      ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
        ((1 / 2 : ℝ) * widthPair (data n).edgeWeight
          (oddDegeneracyLift (data n) (coeff n f))
          (oddDegeneracyLift (data n) (coeff n f))) := by
  have h := eighth_weightedNorm_le_toothResolvedPrimeEnergy floors
    (thetaCoefficientCarrier M coeff f) (by
      intro n hn
      exact hsupport n hn)
  rw [toothResolvedWeightedNormSq_thetaCoefficientCarrier,
    toothResolvedPrimeEnergy_thetaCoefficientCarrier] at h
  exact h

/-- The same finite `1/8` inequality with the support obligation discharged by
the source-side character-lattice equation.  In particular the coefficient
construction now has to prove the concrete statement `sum_i coeff_i = 0`, not
membership in an unspecified positive block. -/
theorem eighth_primeWeight_widthNorm_le_oddEnergy_of_degreeZero
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S}
    {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (kappa : ℕ → ℝ)
    (hkappa : ∀ n ∈ Finset.Icc 1 p, 0 ≤ kappa n)
    (hlower : ∀ n ∈ Finset.Icc 1 p, ∀ v : Fin H → ℝ,
      eichlerCuspidalSupport M v →
        kappa n * eichlerNormSq M v ≤
          vonMangoldtSqrtCoefficient n * waveLaplacianQuadratic S M v n)
    (coeff : ℕ → W →ₗ[ℝ] (Fin H → ℝ))
    (data : ∀ n, ThetaDegeneracyToothData S M n) (f : W)
    (hdegree : ∀ n ∈ Finset.Icc 1 p, widthDegree (coeff n f) = 0) :
    (1 / 8 : ℝ) *
        (∑ n ∈ Finset.Icc 1 p,
          primeToothNormWeight
              (eichlerCuspidalSpectralFloors S M kappa hkappa hlower) n *
            widthPair M.weight (coeff n f) (coeff n f)) ≤
      ∑ n ∈ Finset.Icc 1 p, vonMangoldtSqrtCoefficient n *
        ((1 / 2 : ℝ) * widthPair (data n).edgeWeight
          (oddDegeneracyLift (data n) (coeff n f))
          (oddDegeneracyLift (data n) (coeff n f))) := by
  apply eighth_primeWeight_widthNorm_le_oddEnergy
    (eichlerCuspidalSpectralFloors S M kappa hkappa hlower) coeff data f
  intro n hn
  rw [eichlerCuspidalSpectralFloors_support,
    eichlerCuspidalSupport_massScale_iff]
  exact hdegree n hn

/-- Optional Atkin--Lehner swap data for the two lifted branches. -/
structure AtkinLehnerSwap
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) where
  operator : Matrix (Fin D.edgeDim) (Fin D.edgeDim) ℝ
  swap_zero : operator * D.up 0 = D.up 1
  swap_one : operator * D.up 1 = D.up 0

/-- The difference lift is Atkin--Lehner odd. -/
theorem oddDegeneracyLift_antiInvariant
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) (W : AtkinLehnerSwap D)
    (x : Fin H → ℝ) :
    W.operator *ᵥ oddDegeneracyLift D x = -oddDegeneracyLift D x := by
  change W.operator *ᵥ (D.up 0 *ᵥ x - D.up 1 *ᵥ x) =
    -(D.up 0 *ᵥ x - D.up 1 *ᵥ x)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    W.swap_zero, W.swap_one]
  abel

/-- The sum lift is Atkin--Lehner even. -/
theorem evenDegeneracyLift_invariant
    {S : InvolutedHeckeTower H p} {M : HeckeEichlerMetric S} {n : ℕ}
    (D : ThetaDegeneracyToothData S M n) (W : AtkinLehnerSwap D)
    (x : Fin H → ℝ) :
    W.operator *ᵥ evenDegeneracyLift D x = evenDegeneracyLift D x := by
  change W.operator *ᵥ (D.up 0 *ᵥ x + D.up 1 *ᵥ x) =
    D.up 0 *ᵥ x + D.up 1 *ᵥ x
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    W.swap_zero, W.swap_one]
  abel

#print axioms eichlerNormSq_massScale
#print axioms eichlerPhotonMass_pos
#print axioms realPhoton_not_eichlerCuspidalSupport
#print axioms eichlerPhotonMoment_projection
#print axioms eichler_photon_cuspidal_decomposition
#print axioms eichlerCuspidalRemainder_mem_support
#print axioms eichlerPhotonMoment_massScale
#print axioms eichlerCuspidalSupport_massScale_iff
#print axioms eichlerCuspidalSpectralFloors
#print axioms oddDegeneracyLift_normSq
#print axioms waveLaplacianQuadratic_massScale
#print axioms waveLaplacianQuadratic_eq_half_odd_normSq
#print axioms thetaCoefficientCarrier
#print axioms toothResolvedPrimeEnergy_thetaCoefficientCarrier
#print axioms toothResolvedWeightedNormSq_thetaCoefficientCarrier
#print axioms eighth_primeWeight_widthNorm_le_oddEnergy
#print axioms eighth_primeWeight_widthNorm_le_oddEnergy_of_degreeZero
#print axioms oddDegeneracyLift_antiInvariant
#print axioms evenDegeneracyLift_invariant

end

end RHClose.ThetaDegeneracyTooth
