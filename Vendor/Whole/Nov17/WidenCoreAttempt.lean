-- VENDORED from intake/raw/plans_2026-11-17/widen_core_attempt/WidenCoreAttempt.lean@eae8e1d3b (whole file, sealed as it is; source sha256 46c6bf67ca604c68e045bd3817ce733a7bcd97e9e958451bb73d97a608a2502f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Theorems.Thm_RH_LevelThree_Band_Wire_pfLevel_of_le_seven_halves

/-!
# The widening step from photon-free positivity at arbitrarily large levels

`PFCofinal` says that photon-free positivity `PFLevel n` holds at arbitrarily large integer levels `n`. Since
positivity passes down from a higher level to a lower one, it then holds at every integer level `n ≥ 2`
(`pfLevel_of_cofinal`), and the widening step follows at every integer level `n ≥ 3`: every window `g` at level
`n + 1` with pole moment zero has `weilForm n g ≥ 0` (`widen_core_ge_three_of_cofinal`). The Riemann hypothesis gives
photon-free positivity at every integer level `m ≥ 3` (`pfLevel_of_rh`), so `PFCofinal` is equivalent to the Riemann
hypothesis (`cofinal_iff_riemannHypothesis`), and the widening step at every level `n ≥ 3` gives `PFCofinal` back
(`cofinal_of_target`).
-/

namespace RH.WidenCoreAttempt

open RH.Thesis RH.Thesis.Transfer

/-- `PFCofinal` says that for every `N` there is an integer level `n ≥ N` at which photon-free positivity `PFLevel n`
holds. It is the input of the widening-step route. -/
def PFCofinal : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ PFLevel (n : ℝ)

/-- If `PFCofinal` holds, then photon-free positivity `PFLevel n` holds at every integer level `n ≥ 2`, because
positivity at a higher level gives it at every lower level above `1`. Part of the widening-step route. -/
theorem pfLevel_of_cofinal (hX : PFCofinal) :
    ∀ n : ℕ, 2 ≤ n → PFLevel (n : ℝ) := by
  intro n hn
  obtain ⟨m, hm, hP⟩ := hX n
  exact pfLevel_mono (by exact_mod_cast (show 1 < n by omega)) (by exact_mod_cast hm) hP

/-- If `PFCofinal` holds, then for every integer `n ≥ 3` with `PFLevel n` (a hypothesis the proof does not use),
every window `g` at level `n + 1` with `poleMoment g = 0` has `0 ≤ weilForm n g`. This is the door of the
widening-step route: its conclusion is the widening step `widen_core_ge_three`. -/
theorem widen_core_ge_three_of_cofinal (hX : PFCofinal) (n : ℕ) (hn : 3 ≤ n)
    (_h : PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  have hP : PFLevel ((n : ℝ) + 1) := by
    have := pfLevel_of_cofinal hX (n + 1) (by omega)
    simpa using this
  exact (RH.Stitch.TransferStep.widen_core_iff (by omega : 2 ≤ n)).mpr hP

/-- The Riemann hypothesis gives photon-free positivity `PFLevel m` at every integer level `m ≥ 3`, by induction on
`m`: the base is positivity at levels up to `7/2`, and each step is the widening step, which the Riemann hypothesis
gives. On the widening-step route it is the converse of `pfLevel_of_cofinal`. -/
theorem pfLevel_of_rh (hRH : _root_.RiemannHypothesis) :
    ∀ m : ℕ, 3 ≤ m → PFLevel (m : ℝ) := by
  have hstep := RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr hRH
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact RH.LevelThree.Band.Wire.pfLevel_of_le_seven_halves (by norm_num) (by norm_num)
  | succ k hk ih =>
    have := (RH.Stitch.TransferStep.widen_core_iff (by omega : 2 ≤ k)).mp (hstep k (by omega) ih)
    simpa using this

/-- `PFCofinal` holds if and only if the Riemann hypothesis holds. On the widening-step route it shows that the
route's input is the Riemann hypothesis itself. -/
theorem cofinal_iff_riemannHypothesis : PFCofinal ↔ _root_.RiemannHypothesis := by
  constructor
  · intro hX
    exact RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four
      (fun n hn => pfLevel_of_cofinal hX n (by omega))
  · intro hRH N
    exact ⟨N + 3, by omega, pfLevel_of_rh hRH (N + 3) (by omega)⟩

/-- If the widening step holds at every integer level `n ≥ 3`, that is every window `g` at level `n + 1` with
`poleMoment g = 0` has `0 ≤ weilForm n g` whenever `PFLevel n` holds, then `PFCofinal` holds. On the widening-step
route it shows that the widening step is as strong as the route's input. -/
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
