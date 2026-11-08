import QuadraticBranch
import ActualGate

/-! Complete actual-shell and original-weight interfaces for the quadratic state.
The lifted state retains the literal ordered product j ⋆ (i ⋆ y). The norm-ratio
identity uses the existing almost-everywhere bridge only for positive shells. -/
namespace DesertOctavian.V131

open MeasureTheory V130
open scoped BigOperators

/-- The two actual physical shell factors act in their original nested order. -/
noncomputable def shellState {n : ℕ} (i j : ShellIndex n) (y : ClockSphere) :
    QuadraticState :=
  liftedStar (quadraticState (physicalVec j.1))
    (liftedStar (quadraticState (physicalVec i.1)) (quadraticState (unweigh y)))

theorem shellState_eq {n : ℕ} (i j : ShellIndex n) (y : ClockSphere) :
    shellState i j y = quadraticState (physicalEndpoint i j y) := by
  simp only [shellState, physicalEndpoint, quadraticState_star]

/-- The phase ratio is unchanged pointwise, including the total log convention. -/
theorem shellState_phase_ratio {n : ℕ} (t : ℝ) (i j : ShellIndex n) (y : ClockSphere) :
    statePhase t (shellState i j y) / statePhase t (quadraticState (unweigh y)) =
      coordinatePhase t (physicalEndpoint i j y) / coordinatePhase t (unweigh y) := by
  rw [shellState_eq, statePhase_eq, statePhase_eq]

/-- All ordered pairs, normalized by one inverse shell cardinality. -/
noncomputable def quadraticShellReturn (n : ℕ) (t : ℝ) : ℂ :=
  ((shell n).card : ℂ)⁻¹ *
    ∑ i : ShellIndex n, ∑ j : ShellIndex n,
      ∫ y, statePhase t (shellState i j y) /
        statePhase t (quadraticState (unweigh y)) ∂sphereMeasure

theorem quadraticShellReturn_eq_fullShellReturn (n : ℕ) (t : ℝ) :
    quadraticShellReturn n t = fullShellReturn n t := by
  simp only [quadraticShellReturn, fullShellReturn, shellState_phase_ratio]

/-- Reuse the proved almost-everywhere norm-ratio identity at positive n. -/
theorem quadraticShellReturn_eq_fullNormRatioReturn (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    quadraticShellReturn n t = fullNormRatioReturn n t := by
  rw [quadraticShellReturn_eq_fullShellReturn, fullNormRatioReturn_eq_fullShellReturn n hn]

theorem quadraticShellReturn_eq_amplitude (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    quadraticShellReturn n t =
      Complex.exp (Complex.I * ((-t * Real.log n : ℝ) : ℂ)) *
        (shellAmplitude n hn t : ℂ) := by
  rw [quadraticShellReturn_eq_fullShellReturn, fullShellReturn_eq n hn]

/-- The original finite integer cutoff, arithmetic weight and normalization. -/
noncomputable def quadraticReturnGate (X t : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    (DesertTransfer.gateWeight X n : ℂ) * quadraticShellReturn n t /
      (collisionNormalization n : ℂ)).re

theorem quadraticReturnGate_eq_actualReturnGate (X t : ℝ) :
    quadraticReturnGate X t = actualReturnGate X t := by
  unfold quadraticReturnGate actualReturnGate
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  rw [quadraticShellReturn_eq_fullNormRatioReturn n hn1]

/-- The existing amplitude remains explicit; no new amplitude bound is asserted. -/
theorem quadraticReturnGate_eq_amplitude (X t : ℝ) :
    quadraticReturnGate X t =
      ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        DesertTransfer.gateWeight X n * (actualShellAmplitude n t / collisionNormalization n) *
          Real.cos (t * Real.log n) := by
  rw [quadraticReturnGate_eq_actualReturnGate, actualReturnGate_eq]

end DesertOctavian.V131
