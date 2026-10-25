import RHClose.LatticeWindow

/-!
# LatticeWindowHorizonExcess -- what the lattice window must supply at the horizon

`LatticeWindow.riemannHypothesis_of_latticeWindow` derives RH from two limits for
the fixed window `latticeWindow S f = √(toothPolyaWeight / tr(T_n²))`: the copy
moment over sixteen tends to the Pólya variance, and the horizon orientation
energy tends to the Pólya weighted energy.  `LatticeWindow.diagonalEnergy_latticeWindow`
already computes the tooth-diagonal part of the second: it is exactly the finite
Pólya packing `∑_{n<p} toothPolyaWeight`.

This module computes the tooth-diagonal part of the FIRST, and subtracts.  With
`a₊² + a₋² = 1` and `(a₊ ± a₋)² = 1 ± 1/cosh(u/2)` (`OctantTowerNear`), the coherent
diagonal exceeds the energy diagonal, and the difference diagonal falls short of it,
by the same explicit nonnegative

`horizonExcess P f = ∑_{n ∈ Ico 1 P} toothPolyaWeight P f n / cosh (horizonDistance P n / 2)`.

That damping factor is archimedean, not a tail: `1/cosh(u/2) = 2 e^{−u/2}/(1 + e^{−u})`,
and `e^{−u/2}` is exactly the weight of `poleMoment`, four times whose `Φ f²` moment IS
the Pólya variance (`PolyaProbability.variance_eq_polyaVarianceCorrection`).  On the
horizon-relative teeth `toothPolyaWeight` already carries
`candidateKernel u = e^{−u/2}/(1 − e^{−2u})` against `weightedJump Φ f u`
(`GoldenHorizonRelativeKernel`), so the excess is that same Φ-jump packing with kernel
`candidateKernel u / cosh (u/2)`.

Two exact finite facts, no limits and no arithmetic input:

* `(1/16)·copyMoment − 4·orientationEnergy = 4·horizonExcess + 2·(coherentOff − differenceOff)`;
* `horizonExcess P f ≤ ∑_{n < P} toothPolyaWeight P f n`, termwise, because `cosh ≥ 1`.

Consequently, if the window's limits hold with vanishing coherent off-diagonal, then
`variance = 4·(polyaWeightedEnergy + lim horizonExcess)` and `lim horizonExcess ≤
polyaWeightedEnergy`, so `variance ≤ 8·polyaWeightedEnergy` — RH in Pólya form
(`PolyaSpectralGap.sharpGap_iff_rh`).  The one-eighth is the `cosh ≥ 1` of the diagonal,
and the nonnegativity of the excess is the matching lower bound `4E ≤ V`.

NOT established here: the two lattice-window limits, and the vanishing of the
off-diagonal Brandt interference.  Those remain the open inputs.
-/

namespace RHClose.LatticeWindowHorizonExcess

open Filter ProbabilityTheory
open scoped Topology BigOperators
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.OctantDoubleCopyKrein
open RHClose.OctantTowerNear
open RHClose.OctantTowerNull
open RHClose.LatticeWindow

noncomputable section

variable {H p : ℕ}

/-! ## The two amplitude products -/

/-- `a₊(u) · a₋(u) = 1 / (2 cosh (u/2))`. -/
theorem horizonAmplitude_mul (u : ℝ) :
    forwardHorizonAmplitude u * reflectedHorizonAmplitude u =
      1 / (2 * Real.cosh (u / 2)) := by
  have hc : (0 : ℝ) ≤ 2 * Real.cosh (u / 2) := by positivity
  unfold forwardHorizonAmplitude reflectedHorizonAmplitude
  rw [div_mul_div_comm, ← Real.exp_add, show u / 4 + -u / 4 = 0 by ring, Real.exp_zero,
    Real.mul_self_sqrt hc]

/-- `(a₊(u) − a₋(u))² = 1 − 1/cosh (u/2)`: the difference orientation loses at the
horizon exactly what the coherent orientation gains. -/
theorem horizonAmplitude_sub_sq (u : ℝ) :
    (forwardHorizonAmplitude u - reflectedHorizonAmplitude u) ^ 2 =
      1 - 1 / Real.cosh (u / 2) := by
  have hsq := horizonAmplitude_sq_add u
  have hab := horizonAmplitude_mul u
  have hcpos : (0 : ℝ) < Real.cosh (u / 2) := Real.cosh_pos _
  have hexpand : (forwardHorizonAmplitude u - reflectedHorizonAmplitude u) ^ 2 =
      forwardHorizonAmplitude u ^ 2 + reflectedHorizonAmplitude u ^ 2 -
        2 * (forwardHorizonAmplitude u * reflectedHorizonAmplitude u) := by ring
  rw [hexpand, hsq, hab]
  field_simp

/-! ## Diagonal and off-diagonal parts of a trace square -/

/-- The tooth-diagonal part of the coherent trace square. -/
def coherentDiagonal (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 p,
    (forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
      c n ^ 2 * waveTraceProduct S n n

/-- The off-diagonal remainder of a trace square over the shell `Ico 1 p`. -/
def offDiagonalTraceSquare (S : InvolutedHeckeTower H p) (coeff : ℕ → ℝ) : ℝ :=
  Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p) coeff *
      completeHeckeOperator S (Finset.Ico 1 p) coeff) -
    ∑ n ∈ Finset.Ico 1 p, coeff n ^ 2 * waveTraceProduct S n n

/-- Off-diagonal remainder of the coherent orientation. -/
def coherentOffDiagonal (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) : ℝ :=
  offDiagonalTraceSquare S (coherentHorizonCoefficient p c)

/-- Off-diagonal remainder of the difference orientation. -/
def differenceOffDiagonal (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) : ℝ :=
  offDiagonalTraceSquare S
    (fun n ↦ forwardHorizonCoefficient p c n - reflectedHorizonCoefficient p c n)

/-- The coherent trace square splits into its tooth diagonal and its off-diagonal
remainder. -/
theorem coherentHorizonTraceSquare_eq_diagonal_add_off
    (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) :
    coherentHorizonTraceSquare S c = coherentDiagonal S c + coherentOffDiagonal S c := by
  unfold coherentOffDiagonal offDiagonalTraceSquare coherentDiagonal
    coherentHorizonTraceSquare
  have hsq : ∀ n, coherentHorizonCoefficient p c n ^ 2 =
      (forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 * c n ^ 2 := by
    intro n
    unfold coherentHorizonCoefficient forwardHorizonCoefficient reflectedHorizonCoefficient
    ring
  simp only [hsq]
  ring

/-- The difference trace square splits into its tooth diagonal and its off-diagonal
remainder. -/
theorem differenceTraceSquare_eq_diagonal_add_off
    (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) :
    Matrix.trace (completeHeckeOperator S (Finset.Ico 1 p)
          (fun n ↦ forwardHorizonCoefficient p c n - reflectedHorizonCoefficient p c n) *
        completeHeckeOperator S (Finset.Ico 1 p)
          (fun n ↦ forwardHorizonCoefficient p c n - reflectedHorizonCoefficient p c n)) =
      (∑ n ∈ Finset.Ico 1 p,
          (forwardHorizonAmplitude (horizonDistance p n) -
            reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
            c n ^ 2 * waveTraceProduct S n n) + differenceOffDiagonal S c := by
  unfold differenceOffDiagonal offDiagonalTraceSquare
  have hsq : ∀ n, (forwardHorizonCoefficient p c n - reflectedHorizonCoefficient p c n) ^ 2 =
      (forwardHorizonAmplitude (horizonDistance p n) -
        reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 * c n ^ 2 := by
    intro n
    unfold forwardHorizonCoefficient reflectedHorizonCoefficient
    ring
  simp only [hsq]
  ring

/-! ## The horizon excess of the lattice window -/

/-- **The horizon excess.**  The weight the coherent orientation carries above the
energy orientation: each tooth's Pólya weight damped by `1/cosh(log(P/n)/2)`, which
is `≍ 2√(n/P)` and so is carried by the teeth near the horizon. -/
def horizonExcess (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 P, toothPolyaWeight P f n / Real.cosh (horizonDistance P n / 2)

theorem horizonExcess_nonneg (P : ℕ) (f : ℝ → ℝ) : 0 ≤ horizonExcess P f := by
  unfold horizonExcess
  refine Finset.sum_nonneg fun n hn => ?_
  exact div_nonneg (toothPolyaWeight_nonneg f hn) (Real.cosh_pos _).le

/-- **The excess never exceeds the packing.**  `cosh ≥ 1` at every tooth, so the
archimedean damping `1/cosh(u/2)` is at most `1`.  This termwise bound is the finite
source of the one-eighth: with the identity below it yields
`variance ≤ 8 · polyaWeightedEnergy`. -/
theorem horizonExcess_le_packing (P : ℕ) (f : ℝ → ℝ) :
    horizonExcess P f ≤ ∑ n ∈ Finset.Ico 1 P, toothPolyaWeight P f n := by
  unfold horizonExcess
  refine Finset.sum_le_sum fun n hn => ?_
  exact div_le_self (toothPolyaWeight_nonneg f hn) (Real.one_le_cosh _)

/-- The lattice window's squared amplitude against the lattice norm is the tooth's
Pólya weight. -/
theorem latticeWindow_sq_mul_trace (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) {n : ℕ}
    (hn : n ∈ Finset.Ico 1 p) :
    latticeWindow S f n ^ 2 * waveTraceProduct S n n = toothPolyaWeight p f n := by
  have hpos : 0 < waveTraceProduct S n n := waveTraceProduct_self_pos S M hH hn
  have hnonneg : 0 ≤ toothPolyaWeight p f n / waveTraceProduct S n n :=
    div_nonneg (toothPolyaWeight_nonneg f hn) hpos.le
  have hwin : latticeWindow S f n =
      Real.sqrt (toothPolyaWeight p f n / waveTraceProduct S n n) := by
    unfold latticeWindow
    rw [if_pos hn]
  rw [hwin, Real.sq_sqrt hnonneg, div_mul_cancel₀ _ hpos.ne']

/-- **The coherent diagonal of the lattice window** is the finite Pólya packing plus
the horizon excess. -/
theorem coherentDiagonal_latticeWindow (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    coherentDiagonal S (latticeWindow S f) =
      (∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f := by
  unfold coherentDiagonal horizonExcess
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hw := latticeWindow_sq_mul_trace S M hH f hn
  have hamp := horizonAmplitude_add_sq (horizonDistance p n)
  have hcpos : (0 : ℝ) < Real.cosh (horizonDistance p n / 2) := Real.cosh_pos _
  calc
    (forwardHorizonAmplitude (horizonDistance p n) +
        reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
          latticeWindow S f n ^ 2 * waveTraceProduct S n n
        = (1 + 1 / Real.cosh (horizonDistance p n / 2)) *
            (latticeWindow S f n ^ 2 * waveTraceProduct S n n) := by
          rw [hamp]; ring
    _ = (1 + 1 / Real.cosh (horizonDistance p n / 2)) * toothPolyaWeight p f n := by rw [hw]
    _ = toothPolyaWeight p f n +
          toothPolyaWeight p f n / Real.cosh (horizonDistance p n / 2) := by
          field_simp

/-- The coherent trace square of the lattice window: the finite Pólya packing, plus the
horizon excess, plus the off-diagonal Brandt interference. -/
theorem coherentHorizonTraceSquare_latticeWindow (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    coherentHorizonTraceSquare S (latticeWindow S f) =
      (∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f +
        coherentOffDiagonal S (latticeWindow S f) := by
  rw [coherentHorizonTraceSquare_eq_diagonal_add_off,
    coherentDiagonal_latticeWindow S M hH f]

/-- **The difference diagonal of the lattice window** is the finite Pólya packing minus
the horizon excess. -/
theorem differenceDiagonal_latticeWindow (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    (∑ n ∈ Finset.Ico 1 p,
        (forwardHorizonAmplitude (horizonDistance p n) -
          reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
          latticeWindow S f n ^ 2 * waveTraceProduct S n n) =
      (∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) - horizonExcess p f := by
  unfold horizonExcess
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hw := latticeWindow_sq_mul_trace S M hH f hn
  have hamp := horizonAmplitude_sub_sq (horizonDistance p n)
  have hcpos : (0 : ℝ) < Real.cosh (horizonDistance p n / 2) := Real.cosh_pos _
  calc
    (forwardHorizonAmplitude (horizonDistance p n) -
        reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
          latticeWindow S f n ^ 2 * waveTraceProduct S n n
        = (1 - 1 / Real.cosh (horizonDistance p n / 2)) *
            (latticeWindow S f n ^ 2 * waveTraceProduct S n n) := by
          rw [hamp]; ring
    _ = (1 - 1 / Real.cosh (horizonDistance p n / 2)) * toothPolyaWeight p f n := by rw [hw]
    _ = toothPolyaWeight p f n -
          toothPolyaWeight p f n / Real.cosh (horizonDistance p n / 2) := by
          field_simp

/-! ## The exact finite identity -/

/-- **The octant defect of the lattice window, exactly.**  No limits, no arithmetic
input: the copy moment over sixteen minus four times the orientation energy is four
times the horizon excess plus twice the difference of the two off-diagonal
remainders. -/
theorem sixteenth_copyMoment_sub_four_energy
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    (1 / 16 : ℝ) * octantCopyMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p (latticeWindow S f)) (fun _ ↦ 1) -
      4 * horizonOrientationEnergy S M (latticeWindow S f) =
    4 * horizonExcess p f +
      2 * (coherentOffDiagonal S (latticeWindow S f) -
        differenceOffDiagonal S (latticeWindow S f)) := by
  have hcopy := RHClose.KreinThreeColorClose.octantCopyMoment_coherent_eq S (latticeWindow S f)
  have hsplit := horizonOrientationEnergy_eq_half_add_half S M (latticeWindow S f)
  have hcoh := coherentHorizonTraceSquare_eq_diagonal_add_off S (latticeWindow S f)
  have hdiff := differenceTraceSquare_eq_diagonal_add_off S (latticeWindow S f)
  have hcdiag := coherentDiagonal_latticeWindow S M hH f
  have hddiag := differenceDiagonal_latticeWindow S M hH f
  rw [hcopy, hsplit, hcoh, hdiff, hcdiag, hddiag]
  ring

/-! ## The necessary condition on the Pólya functionals -/

/-- **What the lattice window demands of the analytic side.**  If the two octant
limits hold for the lattice window along the tower and the two off-diagonal
remainders have a common limit, then at every window

`4 · polyaWeightedEnergy f ≤ variance f polyaMeasure`,

because the gap between them is four times a limit of nonnegative horizon excesses.
With `PolyaSpectralGap.sharpGap_iff_rh` (`variance ≤ 8 · polyaWeightedEnergy` is RH),
the window's own limits confine every window to `4E ≤ V ≤ 8E`. -/
theorem four_polyaWeightedEnergy_le_variance_of_latticeWindowLimits
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hH : ∀ k, 0 < G.height (rung k))
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : IsWindow x f)
    (hvar : Tendsto (fun k ↦ (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (latticeWindow (G.tower (rung k)) f))
        (fun _ ↦ 1)) atTop (nhds (variance f polyaMeasure)))
    (henergy : Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
        (latticeWindow (G.tower (rung k)) f)) atTop (nhds (polyaWeightedEnergy f)))
    (hoff : Tendsto (fun k ↦ coherentOffDiagonal (G.tower (rung k))
          (latticeWindow (G.tower (rung k)) f) -
        differenceOffDiagonal (G.tower (rung k)) (latticeWindow (G.tower (rung k)) f))
      atTop (nhds 0)) :
    4 * polyaWeightedEnergy f ≤ variance f polyaMeasure := by
  -- the finite identity turns the defect into `4 · horizonExcess + 2 · off`
  have hid : ∀ k, 4 * horizonExcess (G.levelPrime (rung k)) f =
      ((1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k))
            (latticeWindow (G.tower (rung k)) f))
          (fun _ ↦ 1) -
        4 * horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (latticeWindow (G.tower (rung k)) f)) -
      2 * (coherentOffDiagonal (G.tower (rung k)) (latticeWindow (G.tower (rung k)) f) -
        differenceOffDiagonal (G.tower (rung k)) (latticeWindow (G.tower (rung k)) f)) := by
    intro k
    have := sixteenth_copyMoment_sub_four_energy (G.tower (rung k)) (metric k) (hH k) f
    linarith [this]
  -- so the excesses converge to `(V − 4E)/4`
  have hlim : Tendsto (fun k ↦ 4 * horizonExcess (G.levelPrime (rung k)) f) atTop
      (nhds ((variance f polyaMeasure - 4 * polyaWeightedEnergy f) - 2 * 0)) := by
    have hbase := (hvar.sub (henergy.const_mul 4)).sub (hoff.const_mul 2)
    exact Tendsto.congr (fun k => (hid k).symm) hbase
  -- and a limit of nonnegative terms is nonnegative
  have hnn : ∀ k, 0 ≤ 4 * horizonExcess (G.levelPrime (rung k)) f := fun k => by
    have := horizonExcess_nonneg (G.levelPrime (rung k)) f
    linarith
  have hge : 0 ≤ (variance f polyaMeasure - 4 * polyaWeightedEnergy f) - 2 * 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hnn)
  linarith

/-- **The Pólya inequality from the window's own limits.**  By
`coherentHorizonTraceSquare_latticeWindow`, `variance = 4·(packing + excess + off)`;
with the packing limit and a vanishing coherent off-diagonal this makes
`lim horizonExcess = variance/4 − polyaWeightedEnergy`, and `horizonExcess_le_packing`
caps that limit by `polyaWeightedEnergy`.  Hence

`variance f polyaMeasure ≤ 8 · polyaWeightedEnergy f`,

which is RH in Pólya form (`PolyaSpectralGap.sharpGap_iff_rh`).  The one-eighth is the
`cosh ≥ 1` of the diagonal.  None of the three hypotheses is established here. -/
theorem variance_le_eight_polyaWeightedEnergy_of_latticeWindowLimits
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (hH : ∀ k, 0 < G.height (rung k))
    {f : ℝ → ℝ}
    (hvar : Tendsto (fun k ↦ (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
        (Finset.Ico 1 (G.levelPrime (rung k)))
        (coherentHorizonCoefficient (G.levelPrime (rung k))
          (latticeWindow (G.tower (rung k)) f))
        (fun _ ↦ 1)) atTop (nhds (variance f polyaMeasure)))
    (hpack : Tendsto (fun k ↦ ∑ n ∈ Finset.Ico 1 (G.levelPrime (rung k)),
        toothPolyaWeight (G.levelPrime (rung k)) f n)
      atTop (nhds (polyaWeightedEnergy f)))
    (hoffc : Tendsto (fun k ↦ coherentOffDiagonal (G.tower (rung k))
        (latticeWindow (G.tower (rung k)) f)) atTop (nhds 0)) :
    variance f polyaMeasure ≤ 8 * polyaWeightedEnergy f := by
  -- the excess is the copy moment quarter minus the packing minus the off-diagonal
  have hid : ∀ k, horizonExcess (G.levelPrime (rung k)) f =
      (1 / 4 : ℝ) * ((1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k))
            (latticeWindow (G.tower (rung k)) f))
          (fun _ ↦ 1)) -
        (∑ n ∈ Finset.Ico 1 (G.levelPrime (rung k)),
          toothPolyaWeight (G.levelPrime (rung k)) f n) -
        coherentOffDiagonal (G.tower (rung k)) (latticeWindow (G.tower (rung k)) f) := by
    intro k
    have hcopy := RHClose.KreinThreeColorClose.octantCopyMoment_coherent_eq
      (G.tower (rung k)) (latticeWindow (G.tower (rung k)) f)
    have hsq := coherentHorizonTraceSquare_latticeWindow (G.tower (rung k)) (metric k) (hH k) f
    rw [hcopy, hsq]
    ring
  -- so the excesses converge to `V/4 − E`
  have hlim : Tendsto (fun k ↦ horizonExcess (G.levelPrime (rung k)) f) atTop
      (nhds ((1 / 4 : ℝ) * variance f polyaMeasure - polyaWeightedEnergy f - 0)) := by
    have hbase := ((hvar.const_mul (1 / 4 : ℝ)).sub hpack).sub hoffc
    exact Tendsto.congr (fun k => (hid k).symm) hbase
  -- and every excess is bounded by its own packing
  have hle : (1 / 4 : ℝ) * variance f polyaMeasure - polyaWeightedEnergy f - 0 ≤
      polyaWeightedEnergy f :=
    le_of_tendsto_of_tendsto' hlim hpack (fun k => horizonExcess_le_packing _ f)
  linarith

#print axioms horizonAmplitude_mul
#print axioms horizonAmplitude_sub_sq
#print axioms coherentHorizonTraceSquare_eq_diagonal_add_off
#print axioms differenceTraceSquare_eq_diagonal_add_off
#print axioms horizonExcess_nonneg
#print axioms horizonExcess_le_packing
#print axioms latticeWindow_sq_mul_trace
#print axioms coherentDiagonal_latticeWindow
#print axioms coherentHorizonTraceSquare_latticeWindow
#print axioms differenceDiagonal_latticeWindow
#print axioms sixteenth_copyMoment_sub_four_energy
#print axioms four_polyaWeightedEnergy_le_variance_of_latticeWindowLimits
#print axioms variance_le_eight_polyaWeightedEnergy_of_latticeWindowLimits

end

end RHClose.LatticeWindowHorizonExcess
