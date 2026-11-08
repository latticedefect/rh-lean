import HistoryMaps
import IntegerFrame
import HistoryWitness

/-! An ordered pair of actual norm-two shell rotations and a unit sphere input.
The basis, physical scale k/12, and multiplication order are unchanged. -/
noncomputable section
namespace DesertOctavian.V202

def witnessA : ShellIndex 2 :=
  ⟨latticeVec (frameAxisCoeff 5),
    (latticeVec_mem_shell_iff _ _).mpr (latticeN_frameAxisCoeff 5)⟩

def witnessB : ShellIndex 2 :=
  ⟨history12 0, by simpa [historyNorm] using history12_mem_shell 0⟩

theorem witnessA_physical : physicalVec witnessA.val = ![0,1,0,0,0,0,0,0] := by
  change physicalVec (latticeVec (frameAxisCoeff 5)) = _
  rw [latticeVec_frameAxisCoeff]
  funext i
  fin_cases i <;> norm_num [physicalVec, castZ, frameAxis12]

theorem witnessB_physical : physicalVec witnessB.val = ![1,0,0,0,1,0,0,0] := by
  exact historyVec_physical 0

def witnessRaw : VecR := ![-5/7,0,0,2/7,0,0,0,0]

theorem witnessRaw_norm : normSq witnessRaw = 1 := by
  norm_num [witnessRaw, normSq]

def witnessY : ClockSphere := ⟨weigh witnessRaw, by
  have h := weigh_normSq witnessRaw
  rw [witnessRaw_norm] at h
  have hn : ‖weigh witnessRaw‖ = 1 := by
    nlinarith [norm_nonneg (weigh witnessRaw)]
  simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩

@[simp] theorem witnessY_unweigh : unweigh (witnessY : ClockEuclidean) = witnessRaw :=
  unweigh_weigh _

/-- This is the original D0 recovery functional at the chosen input. -/
def frameSelector (v : VecR) : ℝ := (-40/7) * v 5 + (48/7) * v 6

theorem frameSelector_eq (v : VecR) :
    frameSelector v = 8 * star v (octConj witnessRaw) 5 := by
  simp only [frameSelector, star, octConj, witnessRaw, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
  ring

theorem norm_two_pair_physical (a b : ShellIndex 2) (v : VecR) :
    leftRotate (physicalVec b.val) (leftRotate (physicalVec a.val) v) =
      (1/2 : ℝ) • star (physicalVec b.val) (star (physicalVec a.val) v) := by
  simp only [leftRotate, physicalVec_norm_shell a.property,
    physicalVec_norm_shell b.property, Nat.cast_ofNat, star_smul_right, smul_smul]
  congr 1
  rw [← inv_mul_eq_iff_eq_mul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [← mul_inv, ← pow_two, Real.sq_sqrt]

theorem witness_pair_physical :
    unweigh (V158.returnMap 2 (by omega) witnessA witnessB witnessY) =
      ![0,-5/14,2/7,0,0,-5/14,-2/7,0] := by
  rw [V158.returnMap_apply, V158.shellMap_physical, V158.shellMap_physical,
    witnessY_unweigh, norm_two_pair_physical, witnessA_physical, witnessB_physical]
  funext i
  fin_cases i <;> norm_num [star, witnessRaw]

theorem witness_pair_selector :
    frameSelector (unweigh (V158.returnMap 2 (by omega) witnessA witnessB witnessY)) =
      4/49 := by
  rw [witness_pair_physical]
  norm_num [frameSelector]

theorem frameSelector_norm_four (v : VecR) (hv : normSq v = 4) :
    frameSelector (leftRotate v witnessRaw) = 4 * v 5 := by
  norm_num [frameSelector, leftRotate, hv, star, witnessRaw]
  ring

end DesertOctavian.V202
