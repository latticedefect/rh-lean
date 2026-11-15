-- VENDORED from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins): the module laid out at Gate A as Plans.Nov15.LevelJoins, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov13.LevinsonStep
import Vendor.Nov15.GrassmannLoops
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_two
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Connections_WidenShell_crossBound_of_posAt
import Theorems.Thm_RH_Connections_WidenShell_posAt_succ_iff_crossBound_of_shell
import Theorems.Thm_RH_Hammer_WeilCohnElkies_pfLevel_of_magicP
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_U63_LevinsonStep

-- rh-lean's own (2026-11-15; Tom: "do we wire it all in and togther", "Yes, both in order").
-- The routes that prove the widening step one level at a time, joined in Lean: Levinson's stationary form
-- (`plans_2026-11-13/levinson_step`), the shell's `CrossBound` (sealed), the level door in loop form
-- (`plans_2026-11-15/wilson_cycles/GrassmannLoops`) and the certificates (sealed), each related to the step
-- `PosAt n (n + 1)`, that is `PFLevel (n + 1)`; and one door in which every step may be taken in any of them.
-- Intake only: not built, not in the DAG.
set_option autoImplicit false

/-! ### Levinson's stationary form at one level -/

namespace RH.LevinsonStep

open RH.Thesis RH.Thesis.Transfer RH.OddPrimeTwo RH.Connections.NullWindow RH.Connections.WidenShell

/-- Stationary positivity at length `log x` gives `weilForm x g ≥ 0` on every window of level `x`.
Proof path: the Levinson route's condition at one level contains the even sector at that level, pole term included. -/
theorem weilForm_nonneg_of_statPos_vendored {x : ℝ} (hx : 1 < x) (h : StatPos (Real.log x)) {g : ℝ → ℝ}
    (hg : IsWindow x g) : 0 ≤ weilForm x g := by
  have hb : IsBump (-(Real.log x / 2)) (Real.log x / 2) g :=
    ⟨hg.smooth, fun w hw => hg.support w (by
      rcases hw with hw | hw
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hw))⟩
  have h0 := h _ ((hb.shift_vendored (Real.log x / 2)).mono_vendored (by linarith) (by linarith))
  rwa [weilS_shift_vendored hb, weilS_eq_weilForm_vendored (by linarith) hg] at h0

/-- Stationary positivity at length `log x` gives photon-free positivity at level `x`.
Proof path: the Levinson route's condition at a level implies the live path's. -/
theorem pfLevel_of_statPos_vendored {x : ℝ} (hx : 1 < x) (h : StatPos (Real.log x)) : PFLevel x :=
  fun _ hg _ => weilForm_nonneg_of_statPos_vendored hx h hg

/-- Stationary positivity at length `log x` gives odd-sector positivity at level `x`.
Proof path: the part of the Levinson condition that the live path does not ask for. -/
theorem oddPos_of_statPos_vendored {x : ℝ} (h : StatPos (Real.log x)) : OddPos x := by
  intro g hg
  have hb : IsBump (-(Real.log x / 2)) (Real.log x / 2) g :=
    ⟨hg.smooth, fun w hw => hg.support w (by
      rcases hw with hw | hw
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hw))⟩
  have h0 := h _ ((hb.shift_vendored (Real.log x / 2)).mono_vendored (by linarith) (by linarith))
  rwa [weilS_shift_vendored hb] at h0

/-- Stationary positivity at length `log x` holds iff the Weil form is nonnegative on every window of level `x` and
the odd sector is positive at level `x`.
Proof path: the Levinson condition at one level, split into the two sectors. -/
theorem statPos_iff_sectors_vendored {x : ℝ} (hx : 1 < x) :
    StatPos (Real.log x) ↔ (∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) ∧ OddPos x :=
  ⟨fun h => ⟨fun _ hg => weilForm_nonneg_of_statPos_vendored hx h hg, oddPos_of_statPos_vendored h⟩,
    fun h => statPos_of_sectors_vendored hx h.1 h.2⟩

/-- For `n ≥ 2`, `log (n + 1) − log n < log n`. Proof path: the two copies in Levinson's step from `n` to `n + 1` overlap. -/
theorem log_succ_sub_log_lt_vendored {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) < Real.log (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have h : Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) * n) := Real.log_lt_log (by linarith) (by nlinarith)
  rw [Real.log_mul hpos.ne' hpos.ne'] at h
  linarith

/-- For `n ≥ 2` with stationary positivity at `log n`: stationary positivity at `log (n + 1)` iff
`Cross (log n) (log (n + 1))`. Proof path: Levinson's step at the integer levels. -/
theorem statPos_succ_iff_cross_vendored {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ))) :
    StatPos (Real.log ((n : ℝ) + 1)) ↔ Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact statPos_iff_cross_vendored (Real.log_le_log (by linarith) (by linarith)) (log_succ_sub_log_lt_vendored hn) hL

/-- For `n ≥ 2` with stationary positivity at `log n`: `Cross (log n) (log (n + 1))` iff the Weil form is nonnegative
on every window of level `n + 1` and the odd sector is positive at level `n + 1`.
Proof path: what Levinson's cross inequality asks at step `n`, in the sectors of the next level. -/
theorem cross_iff_sectors_vendored {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ))) :
    Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1)) ↔
      (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → 0 ≤ weilForm ((n : ℝ) + 1) g) ∧ OddPos ((n : ℝ) + 1) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (statPos_succ_iff_cross_vendored hn hL).symm.trans (statPos_iff_sectors_vendored (by linarith))

/-- For `n ≥ 2`: stationary positivity at `log n` and `Cross (log n) (log (n + 1))` give `PFLevel (n + 1)`.
Proof path: Levinson's step implies the live path's level. -/
theorem pfLevel_succ_of_cross_vendored {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ)))
    (hc : Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : PFLevel ((n : ℝ) + 1) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact pfLevel_of_statPos_vendored (by linarith) ((statPos_succ_iff_cross_vendored hn hL).mpr hc)

/-- For `n ≥ 2`: stationary positivity at `log n` and `Cross (log n) (log (n + 1))` give the widening step at `n`,
`PosAt n (n + 1)`. Proof path: Levinson's step implies the conclusion of the open statement at `n`. -/
theorem posAt_succ_of_cross_vendored {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ)))
    (hc : Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : PosAt (n : ℝ) ((n : ℝ) + 1) :=
  (RH.Stitch.TransferStep.widen_core_iff hn).mpr (pfLevel_succ_of_cross_vendored hn hL hc)

/-- For `n ≥ 2`: stationary positivity at `log n` and Levinson's `Cross (log n) (log (n + 1))` give the shell's
`CrossBound n`. Proof path: the Levinson route's inequality at step `n` implies the shell route's. -/
theorem crossBound_of_cross_vendored {n : ℕ} (hn : 2 ≤ n) (hL : StatPos (Real.log (n : ℝ)))
    (hc : Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : CrossBound n :=
  crossBound_of_posAt hn (posAt_succ_of_cross_vendored hn hL hc)

end RH.LevinsonStep

/-! ### The step in the other coordinates, and a door that mixes them -/

namespace RH.Connections.Wire

open RH.Thesis RH.Thesis.Transfer RH.Connections.NullWindow RH.Connections.WidenShell RH.LevinsonStep

/-- For `n ≥ 2`: `PFLevel n`, nonnegativity on the shell windows at `n` and `CrossBound n` give `PFLevel (n + 1)`.
Proof path: the shell route's inequality at step `n` as the next level of the live path. -/
theorem pfLevel_succ_of_crossBound_vendored {n : ℕ} (hn : 2 ≤ n) (hPF : PFLevel (n : ℝ))
    (hS : ∀ e : ℝ → ℝ, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e) (hC : CrossBound n) : PFLevel ((n : ℝ) + 1) :=
  (RH.Stitch.TransferStep.widen_core_iff hn).mp ((posAt_succ_iff_crossBound_of_shell hn hPF hS).mpr hC)

/-- For `n ≥ 2`: `PFLevel (n + 1)` gives `CrossBound n`.
Proof path: any proof of the next level, in any coordinate, gives the shell route's inequality at step `n`. -/
theorem crossBound_of_pfLevel_succ_vendored {n : ℕ} (hn : 2 ≤ n) (h : PFLevel ((n : ℝ) + 1)) : CrossBound n :=
  crossBound_of_posAt hn ((RH.Stitch.TransferStep.widen_core_iff hn).mpr h)

/-- For `n ≥ 2`: far frequencies `s j > log (n + 1)` with weights `d j` and a multiple `c` of the photon kernel that
make `archKernel τ − 2 · loopKernel (n + 1) τ + Σ_j d_j cos(τ s_j) + c · photonK (log (n + 1)) τ` nonnegative for
every `τ > 0` give `CrossBound n`.
Proof path: a completion of the loop sum at level `n + 1` implies the shell route's inequality at step `n`. -/
theorem crossBound_of_loop_completion_vendored {n : ℕ} (hn : 2 ≤ n) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log ((n : ℝ) + 1) < s j) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ RH.Thesis.archKernel τ - 2 * RH.Sections.loopKernel ((n : ℝ) + 1) τ
      + ∑ j, d j * Real.cos (τ * s j) + c * RH.Hammer.WeilCohnElkies.photonK (Real.log ((n : ℝ) + 1)) τ) :
    CrossBound n := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact crossBound_of_pfLevel_succ_vendored hn (RH.Sections.pfLevel_of_loop_completion_vendored (by linarith) d s hs c h)

/-- Suppose that for every `n ≥ 3` with `PFLevel n`, one of the following holds: `CrossBound n` with nonnegativity
on the shell windows at `n`; stationary positivity at length `log (n + 1)`; a completion of the loop sum at level
`n + 1` by far frequencies and the photon kernel; a certificate `WeilMagicP (n + 1)`. Then the Riemann hypothesis holds.
Proof path: the live path with each step taken in whichever coordinate has it: shell, Levinson, loops or certificate. -/
theorem riemannHypothesis_of_mixed_steps_vendored
    (H : ∀ n : ℕ, 3 ≤ n → PFLevel (n : ℝ) →
      (CrossBound n ∧ ∀ e : ℝ → ℝ, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e) ∨
      StatPos (Real.log ((n : ℝ) + 1)) ∨
      (∃ (M : ℕ) (d s : Fin M → ℝ) (c : ℝ), (∀ j, Real.log ((n : ℝ) + 1) < s j) ∧
        ∀ τ : ℝ, 0 < τ → 0 ≤ RH.Thesis.archKernel τ - 2 * RH.Sections.loopKernel ((n : ℝ) + 1) τ
          + ∑ j, d j * Real.cos (τ * s j) + c * RH.Hammer.WeilCohnElkies.photonK (Real.log ((n : ℝ) + 1)) τ) ∨
      Nonempty (RH.Hammer.WeilCohnElkies.WeilMagicP ((n : ℝ) + 1))) :
    _root_.RiemannHypothesis := by
  refine RH.Stitch.riemannHypothesis_of_widen_core fun n hn hPF g hg hM => ?_
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have h2 : n = 2 := by omega
    subst h2
    exact RH.Stitch.TransferStep.widen_core_two g hg hM
  · have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx : (1 : ℝ) < (n : ℝ) + 1 := by linarith
    have hnext : PFLevel ((n : ℝ) + 1) := by
      rcases H n h3 hPF with ⟨hC, hS⟩ | hstat | ⟨M, d, s, c, hs, hloop⟩ | hcert
      · exact pfLevel_succ_of_crossBound_vendored hn hPF hS hC
      · exact pfLevel_of_statPos_vendored hx hstat
      · exact RH.Sections.pfLevel_of_loop_completion_vendored hx d s hs c hloop
      · exact hcert.elim fun C => RH.Hammer.WeilCohnElkies.pfLevel_of_magicP hx C
    exact (RH.Stitch.TransferStep.widen_core_iff hn).mpr hnext g hg hM

end RH.Connections.Wire

#print axioms RH.LevinsonStep.statPos_iff_sectors_vendored
#print axioms RH.LevinsonStep.cross_iff_sectors_vendored
#print axioms RH.LevinsonStep.posAt_succ_of_cross_vendored
#print axioms RH.LevinsonStep.crossBound_of_cross_vendored
#print axioms RH.Connections.Wire.pfLevel_succ_of_crossBound_vendored
#print axioms RH.Connections.Wire.crossBound_of_loop_completion_vendored
#print axioms RH.Connections.Wire.riemannHypothesis_of_mixed_steps_vendored
