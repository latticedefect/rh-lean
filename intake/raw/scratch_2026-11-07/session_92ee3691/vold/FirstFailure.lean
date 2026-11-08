-- VENDORED from intake/raw/plans_2026-11-01/paths/FirstFailure.lean@4930be7f (whole file; commit 4930be7f, rh_of_allLevels and the first-failure form of widen_core): the module laid out at Gate A as Plans.Nov01.FirstFailure, minus the
-- declarations frozen in [], namespaces {'ConnesVS': 'RH.ConnesVS', 'Doubling': 'RH.Doubling'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit42. Do not edit; regenerate.
import Vendor.Nov01.WidenCore

/-!
# The opposite of widening: the minimal counterexample (2026-11-01)
Tom: "I think the widen core just showed us it worked", "so do the opposite of it".

Instead of building positivity upward, assume RH fails and take the FIRST integer level where photon-free positivity
breaks. `first_failure_vendored`: then some `n ≥ 2` has positivity at every level `2..n` (level 2 by the sealed base case) and a
pole-free level-`(n+1)` window `g` with `weilForm n g < 0` (the same level-`n` form; only the support grew).
`rh_of_allLevels_vendored`: positivity at every integer level gives RH. A contradiction for the first failure is still needed:
that is the widening step itself.
-/

namespace RH.Paths.FirstFailure

open RH.Thesis

/-- Positivity at every integer level gives RH (through the sealed widening theorem). -/
theorem rh_of_allLevels_vendored (h : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ)) : _root_.RiemannHypothesis := by
  refine RH.Stitch.riemannHypothesis_of_widen_core_vendored ?_
  intro n hn _ g hg hM
  have h1 := h (n + 1) (by omega) g (by exact_mod_cast hg) hM
  have := RH.Stitch.TransferStep.weilForm_succ_eq_vendored hn hg
  push_cast at h1
  rwa [this] at h1

/-- **The minimal counterexample.** If RH fails, there is a FIRST integer level `n ≥ 2` where photon-free positivity
still holds at `n` but fails at `n + 1`, witnessed by a pole-free level-`(n+1)` window on which the level-`n` form is
negative. (Level 2 holds by the sealed base case, so the first failure is a genuine widening step.) -/
theorem first_failure_vendored (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ RH.Thesis.Transfer.PFLevel (n : ℝ) ∧
      (∀ m : ℕ, 2 ≤ m → m ≤ n → RH.Thesis.Transfer.PFLevel (m : ℝ)) ∧
      ∃ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g ∧ poleMoment g = 0 ∧ weilForm (n : ℝ) g < 0 := by
  classical
  have hex : ∃ k : ℕ, 2 ≤ k ∧ ¬ RH.Thesis.Transfer.PFLevel (k : ℝ) := by
    by_contra hall
    push Not at hall
    exact hRH (rh_of_allLevels_vendored hall)
  let k := Nat.find hex
  have hk : 2 ≤ k ∧ ¬ RH.Thesis.Transfer.PFLevel (k : ℝ) := Nat.find_spec hex
  have hmin : ∀ m < k, ¬ (2 ≤ m ∧ ¬ RH.Thesis.Transfer.PFLevel (m : ℝ)) := fun m hm => Nat.find_min hex hm
  have h2 : RH.Thesis.Transfer.PFLevel ((2 : ℕ) : ℝ) := by
    intro g hg hM
    exact RH.Stitch.B2.photonFree_le_two_vendored _ (by norm_num) (by norm_num) g hg hM
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have : k = 2 := by omega
    exact hk.2 (this ▸ h2)
  refine ⟨k - 1, by omega, ?_, ?_, ?_⟩
  · have := hmin (k - 1) (by omega)
    push Not at this
    exact this (by omega)
  · intro m hm2 hmk
    have := hmin m (by omega)
    push Not at this
    exact this hm2
  · have hk' : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hfail := hk.2
    unfold RH.Thesis.Transfer.PFLevel at hfail
    push Not at hfail
    obtain ⟨g, hg, hM, hneg⟩ := hfail
    refine ⟨g, by rw [hk']; exact hg, hM, ?_⟩
    have := RH.Stitch.TransferStep.weilForm_succ_eq_vendored (n := k - 1) (by omega) (by rw [hk']; exact hg)
    rw [hk'] at this
    rw [← this]; exact hneg

end RH.Paths.FirstFailure
