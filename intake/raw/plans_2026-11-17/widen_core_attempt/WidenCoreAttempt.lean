import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Theorems.Thm_RH_LevelThree_Band_Wire_pfLevel_of_le_seven_halves

namespace RH.WidenCoreAttempt

open RH.Thesis RH.Thesis.Transfer

/-- Photon-free positivity at arbitrarily large integer levels. -/
def PFCofinal : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ PFLevel (n : ℝ)

/-- `PFCofinal` gives photon-free positivity at every integer level `n ≥ 2`, by `pfLevel_mono`. -/
theorem pfLevel_of_cofinal (hX : PFCofinal) :
    ∀ n : ℕ, 2 ≤ n → PFLevel (n : ℝ) := by
  intro n hn
  obtain ⟨m, hm, hP⟩ := hX n
  exact pfLevel_mono (by exact_mod_cast (show 1 < n by omega)) (by exact_mod_cast hm) hP

/-- The door: `PFCofinal` gives the exact statement of `widen_core_ge_three`
(its hypothesis `PFLevel n` is not used). -/
theorem widen_core_ge_three_of_cofinal (hX : PFCofinal) (n : ℕ) (hn : 3 ≤ n)
    (_h : PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  have hP : PFLevel ((n : ℝ) + 1) := by
    have := pfLevel_of_cofinal hX (n + 1) (by omega)
    simpa using this
  exact (RH.Stitch.TransferStep.widen_core_iff (by omega : 2 ≤ n)).mpr hP

/-- From RH, photon-free positivity at every integer level `m ≥ 3`
(base: the sealed level `≤ 7/2`; step: the sealed widening step from RH). -/
theorem pfLevel_of_rh (hRH : _root_.RiemannHypothesis) :
    ∀ m : ℕ, 3 ≤ m → PFLevel (m : ℝ) := by
  have hstep := RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr hRH
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves (by norm_num) (by norm_num)
  | succ k hk ih =>
    have := (RH.Stitch.TransferStep.widen_core_iff (by omega : 2 ≤ k)).mp (hstep k (by omega) ih)
    simpa using this

/-- The check that `PFCofinal` is RH in disguise: both directions from sealed statements. -/
theorem cofinal_iff_riemannHypothesis : PFCofinal ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hX
    exact RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four
      (fun n hn => pfLevel_of_cofinal hX n (by omega))
  · intro hRH N
    exact ⟨N + 3, by omega, pfLevel_of_rh hRH (N + 3) (by omega)⟩

/-- The target itself is RH-strength: it gives `PFCofinal` (with the sealed `widen_core_two`
handled inside `riemannHypothesis_of_widen_core`). -/
theorem cofinal_of_target
    (hT : ∀ n : ℕ, 3 ≤ n → PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) :
    PFCofinal := by
  intro N
  refine ⟨N + 3, by omega, ?_⟩
  have key : ∀ m : ℕ, 3 ≤ m → PFLevel (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves (by norm_num) (by norm_num)
    | succ k hk ih =>
      have := (RH.Stitch.TransferStep.widen_core_iff (by omega : 2 ≤ k)).mp (hT k hk ih)
      simpa using this
  exact key (N + 3) (by omega)

end RH.WidenCoreAttempt

#print axioms RH.WidenCoreAttempt.widen_core_ge_three_of_cofinal
#print axioms RH.WidenCoreAttempt.cofinal_iff_riemannHypothesis
#print axioms RH.WidenCoreAttempt.cofinal_of_target
