import RHClose.BrandtClassRemainder
import RHClose.GoldenHorizonCovarianceQuadrature

/-!
# CoherentShellMatch -- the coherent trace square is NOT the double-shell covariance

`PROOF-PATH` names the remaining step on the strongest connected route as

> the arithmetic identification of the coherent Hecke trace square with that explicit
> double-shell sum, plus exhaustion of the compact cutoff.

This module examines that identification directly and reports a **documented negative**:
the two objects are of different quadratic type, and no choice of density `rho` or profile
`g` makes them the same object.  The mismatch is stated exactly, in the kernel.

## The two objects

* `GoldenHorizonTraceClose.coherentHorizonTraceSquare S c = tr(A²)` with
  `A = ∑_{n ∈ Ico 1 p} (a₊+a₋)(uₙ) cₙ · Tₙ`.  By `trace_completeHeckeOperator_sq` this is
  the double sum `∑_m ∑_n b_m b_n · tr(T_m T_n)`: a **Gram form** of the Brandt trace
  pairing.  For the lattice window
  `LatticeWindowHorizonExcess.coherentHorizonTraceSquare_latticeWindow` splits it as
  `packing + horizonExcess + coherentOffDiagonal`.
* `GoldenHorizonCovarianceQuadrature.compactHorizonPairCovariance R P rho g`
  `= ½ ∑_n ∑_m w_n w_m (g(uₙ) − g(u_m))²`.  In Mathlib's nomenclature this is a
  **graph-Laplacian quadratic form** (`SimpleGraph.lapMatrix_toLinearMap₂'`,
  `Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean`) for the rank-one edge weight `w_n w_m`.

## The mismatch, in three invariants

1. **Diagonal.**  The pair covariance is carried entirely by *distinct* shell pairs:
   its `n = m` summand is `w_n w_n (g_n − g_n)² = 0` identically
   (`compactHorizonPairCovariance_eq_sum_erase`).  The coherent trace square's tooth
   diagonal is `packing + horizonExcess`, which is a sum of nonnegative Pólya weights.
   So a match must make the *entire* tooth diagonal be supplied by off-diagonal Brandt
   interference (`match_forces_diagonal`, `match_forces_packing_le`).
2. **Constants.**  A Laplacian form annihilates constants: for every constant profile the
   pair covariance is `0` (`compactHorizonPairCovariance_const`).  A Gram form does not:
   `coherentHorizonTraceSquare` vanishes only when the assembled operator does
   (`constantProfile_match_forces_operator_zero`).
3. **Separability / arithmetic.**  The covariance's pair weight factors as `w_n · w_m` and
   the whole object collapses to three one-dimensional moments
   (`compactHorizonPairCovariance_eq_moments`).  The trace square's pair weight is
   `tr(T_m T_n)`, which on distinct squarefree teeth is the class-number sum
   `∑_{d ∣ gcd} d · classTerm p (mn/d²)` (`BrandtSquarefreeWindow`), a function of the
   *product* `mn`, not of `n` and `m` separately.
   `match_forces_classRemainder_eq_moments_sub_diagonal` states the exact arithmetic
   content a match would demand: the Brandt class layer must
   equal the three-moment determinant minus the entire Pólya packing plus excess.

Consequently the pair covariance cannot be the coherent trace square as an identity of
objects; at best the two agree numerically at particular levels.  This is exactly the
status the corpus already gives the statement: `AnthropicFLTTraceAdapter.BrandtCovarianceWeld`
carries it as the unproved field `packetSum_eq_covariance`, and
`JacquetLanglandsAdelicLift.CutTraceMatch.toBrandtCovarianceWeld` takes it as a hypothesis
`hcovariance`.  Nothing here weakens or removes those interfaces.

## The positive by-product

The diagonal that the covariance cannot see is nevertheless inside the covariance file's
*one-dimensional* machinery.  The radial tooth weight and the horizon excess are literal
`horizonLebesgueTerm`s, i.e. `Λ(n)/n` against a profile of `u = log(P/n)`
(`compactRadialPacking_eq_lebesgueSum`, `compactRadialExcess_eq_lebesgueSum`).  Hence the
proved compact quadrature `compactHorizonLebesgueSum_tendsto_of_natCofinal` applies to them
verbatim, and the compact horizon excess acquires a continuum limit
(`compactRadialExcess_tendsto_of_natCofinal`) — a quantity `LatticeWindowHorizonExcess`
left unanalyzed.  Note the scope: these are the *compact shell* radial analogues, summed
over `compactHorizonShells R P`, not the `Ico 1 p` sums `horizonExcess p f`; and the prime
part `fullWeightedPrimeTerm f n = Λ(n)/√n · J(log n)` is NOT of shell-mass shape at all
(weight `Λ/√n`, argument `log n`, versus `Λ/n`, argument `log(P/n)`).

NOT proved here, and not claimed: any match between the two objects; any continuum limit of
the coherent trace square; anything about the class remainder tending to zero.  Every
regularity input is an explicitly named hypothesis.  No `sorry`, no new axiom.
-/

namespace RHClose.CoherentShellMatch

open Filter
open scoped BigOperators Topology
open RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonVarianceQuadrature
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.PolyaKernelComparisonObstruction
open RHClose.WeightedJumpIdentity
open RHClose.BrandtEichlerTrace
open RHClose.BrandtClassRemainder
open RHClose.LatticeWindow
open RHClose.LatticeWindowHorizonExcess
open RHClose.OctantTowerNull

noncomputable section

variable {H p : ℕ}

/-! ## Invariant 1 -- the pair covariance has no diagonal -/

/-- Every diagonal summand of the double-shell covariance vanishes identically: the pair
kernel is a squared *difference*, so it cannot see a shell against itself. -/
theorem compactHorizonPairCovariance_diagonal_term (P n : ℕ) (rho f : ℝ → ℝ) :
    compactHorizonMass P n rho * compactHorizonMass P n rho *
        (f (horizonDistance P n) - f (horizonDistance P n)) ^ 2 = 0 := by
  simp

/-- **The covariance is carried entirely by distinct shell pairs.**  This is the exact
counterpart of `BrandtClassRemainder.offDiagonalTraceSquare_eq_sum_erase` for the trace
square -- except that there the diagonal was removed by hand, while here it is absent. -/
theorem compactHorizonPairCovariance_eq_sum_erase (R : ℝ) (P : ℕ) (rho f : ℝ → ℝ) :
    compactHorizonPairCovariance R P rho f =
      (1 / 2 : ℝ) * ∑ n ∈ compactHorizonShells R P,
        ∑ m ∈ (compactHorizonShells R P).erase n,
          compactHorizonMass P n rho * compactHorizonMass P m rho *
            (f (horizonDistance P n) - f (horizonDistance P m)) ^ 2 := by
  classical
  unfold compactHorizonPairCovariance
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.add_sum_erase _
    (fun m => compactHorizonMass P n rho * compactHorizonMass P m rho *
      (f (horizonDistance P n) - f (horizonDistance P m)) ^ 2) hn]
  simp

/-! ## Invariant 2 -- the covariance annihilates constants, the trace square does not -/

/-- **The Laplacian invariant.**  For a constant profile the double-shell covariance is
zero, whatever the density and whatever the level. -/
theorem compactHorizonPairCovariance_const (R : ℝ) (P : ℕ) (rho : ℝ → ℝ) (c : ℝ) :
    compactHorizonPairCovariance R P rho (fun _ => c) = 0 := by
  unfold compactHorizonPairCovariance
  simp

/-- **The Gram invariant.**  The coherent trace square is a squared norm, hence
nonnegative, for every coefficient. -/
theorem coherentHorizonTraceSquare_nonneg (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (c : ℕ → ℝ) :
    0 ≤ coherentHorizonTraceSquare S c := by
  simpa [coherentHorizonTraceSquare] using
    trace_completeHeckeOperator_sq_nonneg S M (Finset.Ico 1 p) (coherentHorizonCoefficient p c)

/-- **A constant-profile match is degenerate.**  If the coherent trace square equalled the
double-shell covariance of any constant profile, the whole assembled all-tooth Hecke
operator would have to vanish.  No arithmetic input and no sign hypothesis is used. -/
theorem constantProfile_match_forces_operator_zero
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (coefficient : ℕ → ℝ)
    (R : ℝ) (P : ℕ) (rho : ℝ → ℝ) (c : ℝ)
    (hmatch : coherentHorizonTraceSquare S coefficient =
      compactHorizonPairCovariance R P rho (fun _ => c)) :
    completeHeckeOperator S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p coefficient) = 0 := by
  have h0 : Matrix.trace
      (completeHeckeOperator S (Finset.Ico 1 p) (coherentHorizonCoefficient p coefficient) *
        completeHeckeOperator S (Finset.Ico 1 p)
          (coherentHorizonCoefficient p coefficient)) = 0 := by
    have hz : coherentHorizonTraceSquare S coefficient = 0 := by
      rw [hmatch, compactHorizonPairCovariance_const]
    exact hz
  exact completeHeckeOperator_eq_zero_of_trace_sq_eq_zero S M (Finset.Ico 1 p)
    (coherentHorizonCoefficient p coefficient) h0

/-! ## Invariant 3 -- what a match would force on the arithmetic -/

/-- **The forced diagonal.**  A match makes the entire tooth diagonal of the lattice
window -- the finite Pólya packing plus the horizon excess -- be supplied by the
off-diagonal Brandt interference alone.  The covariance contributes nothing on the
diagonal (`compactHorizonPairCovariance_eq_sum_erase`). -/
theorem match_forces_diagonal
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ)
    (R : ℝ) (P : ℕ) (rho g : ℝ → ℝ)
    (hmatch : coherentHorizonTraceSquare S (latticeWindow S f) =
      compactHorizonPairCovariance R P rho g) :
    (∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f =
      compactHorizonPairCovariance R P rho g -
        coherentOffDiagonal S (latticeWindow S f) := by
  have hsq := coherentHorizonTraceSquare_latticeWindow S M hH f
  rw [hmatch] at hsq
  linarith

/-- The same statement with the excess discharged by its own nonnegativity: a match
requires the off-diagonal to undercut the covariance by at least the whole packing. -/
theorem match_forces_packing_le
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ)
    (R : ℝ) (P : ℕ) (rho g : ℝ → ℝ)
    (hmatch : coherentHorizonTraceSquare S (latticeWindow S f) =
      compactHorizonPairCovariance R P rho g) :
    (∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) ≤
      compactHorizonPairCovariance R P rho g -
        coherentOffDiagonal S (latticeWindow S f) := by
  have hdiag := match_forces_diagonal S M hH f R P rho g hmatch
  have hex := horizonExcess_nonneg p f
  linarith

/-- **The exact arithmetic content of the claimed identification.**  On a window supported
on squarefree teeth the off-diagonal is purely class numbers
(`BrandtClassRemainder.offDiagonalTraceSquare_eq_classRemainder`), and the covariance is
the determinant of three one-dimensional shell moments
(`compactHorizonPairCovariance_eq_moments`).  A match therefore demands that the Brandt
class layer equal that three-moment determinant minus the entire Pólya packing and horizon
excess.  This is the precise statement of which term of one object has no counterpart in
the other. -/
theorem match_forces_classRemainder_eq_moments_sub_diagonal
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hE : EichlerTraceTower S)
    (hH : 0 < H) (f : ℝ → ℝ) (R : ℝ) (P : ℕ) (rho g : ℝ → ℝ)
    (hsuppc : ∀ n, ¬ Squarefree n →
      coherentHorizonCoefficient p (latticeWindow S f) n = 0)
    (hmatch : coherentHorizonTraceSquare S (latticeWindow S f) =
      compactHorizonPairCovariance R P rho g) :
    classRemainder p (coherentHorizonCoefficient p (latticeWindow S f)) =
      (compactHorizonLebesgueSum R P (fun u => rho u * g u ^ 2) *
            compactHorizonLebesgueSum R P rho -
          compactHorizonLebesgueSum R P (fun u => rho u * g u) ^ 2) -
        ((∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f) := by
  have hdiag := match_forces_diagonal S M hH f R P rho g hmatch
  have hcls : coherentOffDiagonal S (latticeWindow S f) =
      classRemainder p (coherentHorizonCoefficient p (latticeWindow S f)) := by
    unfold coherentOffDiagonal
    exact offDiagonalTraceSquare_eq_classRemainder S hE _ hsuppc
  have hmom := compactHorizonPairCovariance_eq_moments R P rho g
  rw [hcls, hmom] at hdiag
  linarith

/-! ## The positive by-product -- the diagonal is a one-dimensional shell moment -/

/-- The radial profile already carried by every horizon tooth. -/
def radialProfile (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  candidateKernel u * weightedJump Phi f u

/-- The same profile under the archimedean damping of the horizon excess. -/
def excessProfile (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  radialProfile f u / Real.cosh (u / 2)

/-- The radial tooth weight summed over the compact shells used by the covariance. -/
def compactRadialPacking (R : ℝ) (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ compactHorizonShells R P, horizonRelativeRadialTerm P n f

/-- The horizon excess of the radial tooth weight over the same compact shells. -/
def compactRadialExcess (R : ℝ) (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ compactHorizonShells R P,
    horizonRelativeRadialTerm P n f / Real.cosh (horizonDistance P n / 2)

/-- **The radial packing is a shell moment.**  Exactly `Λ(n)/n` against `radialProfile`. -/
theorem compactRadialPacking_eq_lebesgueSum (R : ℝ) (P : ℕ) (f : ℝ → ℝ) :
    compactRadialPacking R P f = compactHorizonLebesgueSum R P (radialProfile f) := by
  unfold compactRadialPacking compactHorizonLebesgueSum compactHorizonShells
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold horizonRelativeRadialTerm horizonRelativeWeight horizonLebesgueTerm radialProfile
  ring

/-- **The horizon excess is a shell moment too.**  The archimedean damping `1/cosh(u/2)`
is absorbed into the profile, not into the weight. -/
theorem compactRadialExcess_eq_lebesgueSum (R : ℝ) (P : ℕ) (f : ℝ → ℝ) :
    compactRadialExcess R P f = compactHorizonLebesgueSum R P (excessProfile f) := by
  unfold compactRadialExcess compactHorizonLebesgueSum compactHorizonShells
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold horizonRelativeRadialTerm horizonRelativeWeight horizonLebesgueTerm
    excessProfile radialProfile
  ring

/-- **The compact radial packing inherits the proved quadrature limit.**  The four
regularity inputs are the same compact-profile conditions the corpus uses everywhere; they
are hypotheses here, not results. -/
theorem compactRadialPacking_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ)
    (hprofile : ContDiff ℝ 1 (horizonLebesgueProfile (radialProfile f)))
    (hsupp : Function.support (horizonLebesgueProfile (radialProfile f)) ⊆ Set.Icc (-R) R)
    (hlo : horizonLebesgueProfile (radialProfile f) (-R) = 0)
    (hhi : horizonLebesgueProfile (radialProfile f) R = 0) :
    Tendsto (fun i => compactRadialPacking R (P i) f) l
      (nhds (∫ u in Set.Ioc (-R) R, radialProfile f u)) := by
  have h := compactHorizonLebesgueSum_tendsto_of_natCofinal hlevels hR (radialProfile f)
    hprofile hsupp hlo hhi
  exact Tendsto.congr (fun i => (compactRadialPacking_eq_lebesgueSum R (P i) f).symm) h

/-- **The compact horizon excess has a continuum limit.**  `LatticeWindowHorizonExcess`
needed `lim horizonExcess` and left it open; on the compact shells it is now the ordinary
Lebesgue integral of the damped radial profile. -/
theorem compactRadialExcess_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ)
    (hprofile : ContDiff ℝ 1 (horizonLebesgueProfile (excessProfile f)))
    (hsupp : Function.support (horizonLebesgueProfile (excessProfile f)) ⊆ Set.Icc (-R) R)
    (hlo : horizonLebesgueProfile (excessProfile f) (-R) = 0)
    (hhi : horizonLebesgueProfile (excessProfile f) R = 0) :
    Tendsto (fun i => compactRadialExcess R (P i) f) l
      (nhds (∫ u in Set.Ioc (-R) R, excessProfile f u)) := by
  have h := compactHorizonLebesgueSum_tendsto_of_natCofinal hlevels hR (excessProfile f)
    hprofile hsupp hlo hhi
  exact Tendsto.congr (fun i => (compactRadialExcess_eq_lebesgueSum R (P i) f).symm) h

/-! ## The worked small case -/

/-- Two shells, unit masses, profile values `0` and `1`: the pair form has value `1` ... -/
theorem smallCase_pairForm_value :
    (1 / 2 : ℝ) * ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        (1 : ℝ) * 1 * ((i : ℝ) - (j : ℝ)) ^ 2 = 1 := by
  norm_num [Finset.sum_range_succ]

/-- ... and every bit of that value comes from the two distinct pairs: the diagonal of the
pair form is zero, on the same index set with the same weights. -/
theorem smallCase_pairForm_diagonal_zero :
    ∑ i ∈ Finset.range 2, (1 : ℝ) * 1 * ((i : ℝ) - (i : ℝ)) ^ 2 = 0 := by
  norm_num [Finset.sum_range_succ]

/-- The Gram form with the identity trace kernel, same index set and same weights, has
value `2` carried entirely by its diagonal.  No pair-difference form reproduces it: this is
invariant 1 in two numbers. -/
theorem smallCase_gramForm_diagonal_value :
    ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
        (1 : ℝ) * 1 * (if i = j then (1 : ℝ) else 0) = 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

#print axioms compactHorizonPairCovariance_diagonal_term
#print axioms compactHorizonPairCovariance_eq_sum_erase
#print axioms compactHorizonPairCovariance_const
#print axioms coherentHorizonTraceSquare_nonneg
#print axioms constantProfile_match_forces_operator_zero
#print axioms match_forces_diagonal
#print axioms match_forces_packing_le
#print axioms match_forces_classRemainder_eq_moments_sub_diagonal
#print axioms radialProfile
#print axioms excessProfile
#print axioms compactRadialPacking
#print axioms compactRadialExcess
#print axioms compactRadialPacking_eq_lebesgueSum
#print axioms compactRadialExcess_eq_lebesgueSum
#print axioms compactRadialPacking_tendsto_of_natCofinal
#print axioms compactRadialExcess_tendsto_of_natCofinal
#print axioms smallCase_pairForm_value
#print axioms smallCase_pairForm_diagonal_zero
#print axioms smallCase_gramForm_diagonal_value

end

end RHClose.CoherentShellMatch
