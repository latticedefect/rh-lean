import RHClose.OctantTowerNull

/-!
# LatticeWindow -- the octant window fixed by the norm-form lattice

`OctantRealizationConverse` and `OctantTowerNull` show that with a FREE window
coefficient the octant close is equivalent to the strict Pólya gap: any free
coefficient can be tuned to the targets.  This module fixes the coefficient.

At level `p`, tooth `n ∈ Ico 1 p` carries the Pólya weight
`toothPolyaWeight p f n = fullWeightedPrimeTerm f n + horizonRelativeRadialTerm p n f`
and the lattice norm `tr(T_n²) = waveTraceProduct S n n` (by
`HomShellArithmetic167.quaternionShell_card_eq_brandt` the Brandt entries are
reduced-norm shell counts of the quaternion norm-form lattices, so this trace
is a lattice representation sum).  The lattice window is
`latticeWindow S f n = √(toothPolyaWeight p f n / tr(T_n²))`.

Proved here: nonnegativity of the weight, positivity of `tr(T_n²)`, and the
exact diagonal identity: the tooth-diagonal energy of the lattice window is the
finite Pólya packing `∑_{n<p} toothPolyaWeight p f n`.  The two limits of the
octant close are then stated for this fixed window; they are statements about
the lattice (off-diagonal interference and the coherent/variance match), no
longer free to be met by choice of coefficient.
-/

namespace RHClose.LatticeWindow

open Filter ProbabilityTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.WeightedJumpIdentity
open RHClose.PolyaPrimeEnergyLimit
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.OctantDoubleCopyKrein
open RHClose.OctantTowerNear
open RHClose.OctantTowerNull
open RHClose.InvolutedBornWave

noncomputable section

/-- The Pólya weight carried by tooth `n` below the level `P`. -/
def toothPolyaWeight (P : ℕ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  fullWeightedPrimeTerm f n + horizonRelativeRadialTerm P n f

/-- The tooth weight is nonnegative below the level. -/
theorem toothPolyaWeight_nonneg {P n : ℕ} (f : ℝ → ℝ) (hn : n ∈ Finset.Ico 1 P) :
    0 ≤ toothPolyaWeight P f n := by
  obtain ⟨hn1, hnP⟩ := Finset.mem_Ico.mp hn
  unfold toothPolyaWeight
  exact add_nonneg (fullWeightedPrimeTerm_nonneg f n)
    (horizonRelativeRadialTerm_nonneg f hn1 hnP)

/-- The lattice norm of a tooth below the level is positive on a nonzero module. -/
theorem waveTraceProduct_self_pos {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) {n : ℕ} (hn : n ∈ Finset.Ico 1 p) :
    0 < waveTraceProduct S n n := by
  have hcollapse : completeHeckeOperator S (Finset.Ico 1 p) (toothCoefficient n) =
      realHeckeMatrix S n := by
    unfold completeHeckeOperator
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp [toothCoefficient]
    · intro k _ hkn
      simp [toothCoefficient, hkn]
  have htrace_eq : Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p) (toothCoefficient n) *
      completeHeckeOperator S (Finset.Ico 1 p) (toothCoefficient n)) =
      waveTraceProduct S n n := by
    rw [hcollapse]; rfl
  have hnonneg : 0 ≤ waveTraceProduct S n n := by
    rw [← htrace_eq]
    exact trace_completeHeckeOperator_sq_nonneg S M (Finset.Ico 1 p) (toothCoefficient n)
  refine lt_of_le_of_ne hnonneg (fun heq => ?_)
  have h0 : Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p) (toothCoefficient n) *
      completeHeckeOperator S (Finset.Ico 1 p) (toothCoefficient n)) = 0 := by
    rw [htrace_eq]; exact heq.symm
  have hzero := completeHeckeOperator_eq_zero_of_trace_sq_eq_zero S M (Finset.Ico 1 p)
    (toothCoefficient n) h0
  rw [hcollapse] at hzero
  exact realHeckeMatrix_ne_zero S hH hn hzero

/-- **The lattice window.** -/
def latticeWindow {H p : ℕ} (S : InvolutedHeckeTower H p) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  if n ∈ Finset.Ico 1 p then
    Real.sqrt (toothPolyaWeight p f n / waveTraceProduct S n n)
  else 0

/-- The tooth-diagonal part of the orientation energy of a coefficient. -/
def diagonalEnergy {H p : ℕ} (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 p,
    (forwardHorizonAmplitude (horizonDistance p n) ^ 2 +
        reflectedHorizonAmplitude (horizonDistance p n) ^ 2) *
      c n ^ 2 * waveTraceProduct S n n

/-- **Diagonal identity.**  The diagonal energy of the lattice window is the
finite Pólya packing below the level. -/
theorem diagonalEnergy_latticeWindow {H p : ℕ} (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    diagonalEnergy S (latticeWindow S f) =
      ∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n := by
  unfold diagonalEnergy
  apply Finset.sum_congr rfl
  intro n hn
  have hpos : 0 < waveTraceProduct S n n := waveTraceProduct_self_pos S M hH hn
  have hnonneg : 0 ≤ toothPolyaWeight p f n / waveTraceProduct S n n :=
    div_nonneg (toothPolyaWeight_nonneg f hn) hpos.le
  have hwin : latticeWindow S f n =
      Real.sqrt (toothPolyaWeight p f n / waveTraceProduct S n n) := by
    unfold latticeWindow
    rw [if_pos hn]
  rw [hwin, Real.sq_sqrt hnonneg, horizonAmplitude_sq_add, one_mul,
    div_mul_cancel₀ _ hpos.ne']

/-- **RH from the octant close with the lattice window.**  The two inputs are
limits of lattice quantities along the tower. -/
theorem riemannHypothesis_of_latticeWindow
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hvar : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k))
            (latticeWindow (G.tower (rung k)) f))
          (fun _ ↦ 1))
        atTop (nhds (variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (latticeWindow (G.tower (rung k)) f))
        atTop (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis :=
  RHClose.KreinThreeColorClose.riemannHypothesis_of_octantDoubleCopy G rung metric
    (fun _ f k ↦ latticeWindow (G.tower (rung k)) f) 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
    hlevels hvar henergy

#print axioms toothPolyaWeight_nonneg
#print axioms waveTraceProduct_self_pos
#print axioms diagonalEnergy_latticeWindow
#print axioms riemannHypothesis_of_latticeWindow

end

end RHClose.LatticeWindow
