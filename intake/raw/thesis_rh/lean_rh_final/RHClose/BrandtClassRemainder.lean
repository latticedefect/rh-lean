import RHClose.BrandtSquarefreeWindow
import RHClose.LatticeWindowHorizonExcess

/-!
# BrandtClassRemainder -- on squarefree teeth the off-diagonal is nothing but class numbers

`LatticeWindowHorizonExcess` splits a window's trace square into its tooth diagonal and the
off-diagonal remainder, and shows the octant defect is `4·horizonExcess + 2·(coherentOff −
differenceOff)`.  `BrandtSquarefreeWindow` shows the mass part of `tr(T_m T_n)` vanishes for
distinct squarefree `m`, `n`.

Put together: for a coefficient supported on squarefree teeth, the off-diagonal remainder is
EXACTLY the class-number double sum

`∑_{m} ∑_{n ≠ m} c m · c n · ∑_{d ∣ gcd(m,n)} d · classTerm p (m n / d²)`,

with no mass term anywhere.  Since `BrandtSerreTrace.abs_classTerm_le` bounds every `classTerm`
by a level-independent `classBound`, while the mass part carries the factor `(p−1)/12`, this
isolates the remaining question precisely: the whole obstruction between the lattice window and
its two limits is the class layer, i.e. the horizon region.

NOT proved here: that the class remainder tends to zero.  That is the open horizon question, and
the crude termwise bound does not give it — near the horizon `classBound (m n)` is of mass size.
-/

namespace RHClose.BrandtClassRemainder

open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.BrandtEichlerTrace
open RHClose.BrandtMassInner
open RHClose.BrandtMassLink
open RHClose.BrandtSquarefreeWindow
open RHClose.LatticeWindowHorizonExcess
open RHClose.GoldenHorizonMirrorBoost
open RHClose.OctantDoubleCopyKrein
open RHClose.GoldenHorizonTraceClose
open RHClose.LatticeWindow

noncomputable section

variable {H p : ℕ}

/-- The class-number double sum of a coefficient over distinct teeth. -/
def classRemainder (p : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ (Finset.Ico 1 p).erase m,
    c m * c n * ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classTerm p (m * n / d ^ 2)

/-- Teeth below a prime level are coprime to it. -/
theorem coprime_of_mem_Ico (S : InvolutedHeckeTower H p) {n : ℕ} (hn : n ∈ Finset.Ico 1 p) :
    Nat.Coprime n p := by
  obtain ⟨hn1, hnp⟩ := Finset.mem_Ico.mp hn
  rcases eq_level_or_coprime_of_pos_le S hn1 hnp.le with heq | hcop
  · exact absurd heq (by omega)
  · exact hcop

/-- **The off-diagonal remainder, written over distinct pairs.**  Pure algebra: no arithmetic
input, no hypothesis on the coefficient. -/
theorem offDiagonalTraceSquare_eq_sum_erase (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) :
    offDiagonalTraceSquare S c =
      ∑ m ∈ Finset.Ico 1 p, ∑ n ∈ (Finset.Ico 1 p).erase m,
        c m * c n * waveTraceProduct S m n := by
  classical
  unfold offDiagonalTraceSquare
  rw [trace_completeHeckeOperator_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← Finset.add_sum_erase _ (fun n => c m * c n * waveTraceProduct S m n) hm]
  have hdiag : c m * c m * waveTraceProduct S m m = c m ^ 2 * waveTraceProduct S m m := by
    ring
  rw [hdiag]
  ring

/-- **On squarefree teeth the off-diagonal is the class remainder.**  Every distinct pair of
squarefree teeth below the prime level has no mass term at all
(`BrandtSquarefreeWindow.waveTraceProduct_eq_class_of_squarefree`), so the whole off-diagonal is
class numbers. -/
theorem offDiagonalTraceSquare_eq_classRemainder (S : InvolutedHeckeTower H p)
    (hE : EichlerTraceTower S) (c : ℕ → ℝ)
    (hsupp : ∀ n, ¬ Squarefree n → c n = 0) :
    offDiagonalTraceSquare S c = classRemainder p c := by
  classical
  rw [offDiagonalTraceSquare_eq_sum_erase]
  unfold classRemainder
  refine Finset.sum_congr rfl fun m hm => ?_
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hnm, hnmem⟩ := Finset.mem_erase.mp hn
  by_cases hmsq : Squarefree m
  · by_cases hnsq : Squarefree n
    · have hm0 : 0 < m := (Finset.mem_Ico.mp hm).1
      have hn0 : 0 < n := (Finset.mem_Ico.mp hnmem).1
      have hmp : Nat.Coprime m p := coprime_of_mem_Ico S hm
      have hnp : Nat.Coprime n p := coprime_of_mem_Ico S hnmem
      rw [waveTraceProduct_eq_class_of_squarefree S hE hm0 hn0 hmp hnp hmsq hnsq
        (Ne.symm hnm)]
    · rw [hsupp n hnsq]; ring
  · rw [hsupp m hmsq]; ring

/-- **The octant defect on a squarefree window.**  Combining with the exact finite identity of
`LatticeWindowHorizonExcess`: once the window is supported on squarefree teeth, the only terms
beyond the horizon excess are class-number sums. -/
theorem sixteenth_copyMoment_sub_four_energy_classRemainder
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hE : EichlerTraceTower S)
    (hH : 0 < H) (f : ℝ → ℝ)
    (hsupp : ∀ n, ¬ Squarefree n → latticeWindow S f n = 0)
    (hsuppd : ∀ n, ¬ Squarefree n →
      forwardHorizonCoefficient p (latticeWindow S f) n -
        reflectedHorizonCoefficient p (latticeWindow S f) n = 0)
    (hsuppc : ∀ n, ¬ Squarefree n →
      coherentHorizonCoefficient p (latticeWindow S f) n = 0) :
    (1 / 16 : ℝ) * octantCopyMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p (latticeWindow S f)) (fun _ ↦ 1) -
      4 * horizonOrientationEnergy S M (latticeWindow S f) =
    4 * horizonExcess p f +
      2 * (classRemainder p (coherentHorizonCoefficient p (latticeWindow S f)) -
        classRemainder p (fun n ↦ forwardHorizonCoefficient p (latticeWindow S f) n -
          reflectedHorizonCoefficient p (latticeWindow S f) n)) := by
  have hbase := sixteenth_copyMoment_sub_four_energy S M hH f
  have hcoh : coherentOffDiagonal S (latticeWindow S f) =
      classRemainder p (coherentHorizonCoefficient p (latticeWindow S f)) := by
    unfold coherentOffDiagonal
    exact offDiagonalTraceSquare_eq_classRemainder S hE _ hsuppc
  have hdiff : differenceOffDiagonal S (latticeWindow S f) =
      classRemainder p (fun n ↦ forwardHorizonCoefficient p (latticeWindow S f) n -
        reflectedHorizonCoefficient p (latticeWindow S f) n) := by
    unfold differenceOffDiagonal
    exact offDiagonalTraceSquare_eq_classRemainder S hE _ hsuppd
  rw [hbase, hcoh, hdiff]

#print axioms coprime_of_mem_Ico
#print axioms offDiagonalTraceSquare_eq_sum_erase
#print axioms offDiagonalTraceSquare_eq_classRemainder
#print axioms sixteenth_copyMoment_sub_four_energy_classRemainder

end

end RHClose.BrandtClassRemainder
