-- GENERATED from new-physics/brandt_bridge/BrandtBridge/DualConductor.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.F_eq_conductor_form
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['F_eq_dual_LSeries', 'conductor_algebra'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_F_eq_conductor_form.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_D_zero', 'RH_CMStrip_LSeries_dual_factor', 'RH_CMStrip_completed_dual_eq_LSeries'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Theorems.Thm_RH_CMStrip_D_zero
import Theorems.Thm_RH_CMStrip_LSeries_dual_factor
import Theorems.Thm_RH_CMStrip_completed_dual_eq_LSeries
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from DualConductor.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-- **Item 4.** `F` on `Re s < −1/2`, from the dual's Dirichlet series. -/
private theorem F_eq_dual_LSeries (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) :
    L.F s = -L.c⁻¹ * ((Real.sqrt L.q / (2 * π) : ℂ)) ^ (2 - 2 * s) * Complex.Gamma (2 - s) /
      Complex.Gamma s * LSeries L.D (2 - s) := by
  have hA : 0 < Real.sqrt L.q / (2 * π) := by
    have := Real.sqrt_pos.mpr L.q_pos
    positivity
  have hAc : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hA.ne'
  have hAs : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hAc
  have hc := L.c_ne
  have hcast : ((Real.sqrt L.q / (2 * π) : ℂ)) = (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) := by
    push_cast; rfl
  have hpow : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - 2 * s) =
      (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - s) / (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ s := by
    rw [← Complex.cpow_sub _ _ hAc]; congr 1; ring
  unfold StripLevel.F
  rw [completed_dual_eq_LSeries L hs, hcast, hpow]
  field_simp

/-- The conductor algebra: `(√q/2π)^{2−2s} · N₀^{s−2} = N₀⁻¹ · ((q/N₀)/(4π²))^{1−s}` for positive reals. -/
private lemma conductor_algebra {q : ℝ} (hq : 0 < q) {N₀ : ℕ} (hN : N₀ ≠ 0) (s : ℂ) :
    (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ^ (2 - 2 * s) * (N₀ : ℂ) ^ (-(2 - s)) =
      (N₀ : ℂ)⁻¹ * ((((q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)) ^ (1 - s) := by
  have hNr : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hpi : 0 < 2 * π := by positivity
  have hA : 0 < Real.sqrt q / (2 * π) := div_pos hsq hpi
  have hB : 0 < (q / N₀) / (4 * π ^ 2) := by positivity
  have hAc : (((Real.sqrt q / (2 * π) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hA.ne'
  have hBc : ((((q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hB.ne'
  rw [Complex.cpow_def_of_ne_zero hAc, Complex.cpow_def_of_ne_zero hBc,
    Complex.cpow_def_of_ne_zero hNc, ← Complex.ofReal_log hA.le, ← Complex.ofReal_log hB.le]
  have hinv : (N₀ : ℂ)⁻¹ = Complex.exp (-(Complex.log (N₀ : ℂ))) := by
    rw [Complex.exp_neg, Complex.exp_log hNc]
  have hlN : Complex.log (N₀ : ℂ) = ((Real.log N₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hNr.le]
  rw [hinv, ← Complex.exp_add, ← Complex.exp_add, hlN]
  congr 1
  have e1 : Real.log (Real.sqrt q / (2 * π)) = Real.log q / 2 - Real.log (2 * π) := by
    rw [Real.log_div hsq.ne' hpi.ne', Real.log_sqrt hq.le]
  have e2 : Real.log ((q / N₀) / (4 * π ^ 2)) = Real.log q - Real.log N₀ - 2 * Real.log (2 * π) := by
    have : (4 : ℝ) * π ^ 2 = (2 * π) ^ 2 := by ring
    rw [Real.log_div (by positivity) (by positivity), Real.log_div hq.ne' hNr.ne', this,
      Real.log_pow]
    push_cast; ring
  rw [e1, e2]
  push_cast
  ring

/-- **Item 6.** The conductor form: the conductor is `q/N₀`, not `q`. -/
theorem _root_.P2MW.S_RH_CMStrip_F_eq_conductor_form.solution (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) :
    L.F s = -(L.D N₀ / (L.c * N₀)) * (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) *
      (Complex.Gamma (2 - s) / Complex.Gamma s) * (1 + R L N₀ (2 - s)) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hc := L.c_ne
  have hw : 5 / 2 < (2 - s).re := by simp; linarith
  have hcast : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = ((((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)) := by
    push_cast; rfl
  have hcast2 : ((Real.sqrt L.q / (2 * π) : ℂ)) = (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [F_eq_dual_LSeries L hs hΓ, LSeries_dual_factor L N₀ hN₀ hbelow hw, hcast, hcast2]
  have key := conductor_algebra L.q_pos hN0 s
  calc _ = -L.c⁻¹ * ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - 2 * s) *
        (N₀ : ℂ) ^ (-(2 - s))) * L.D N₀ * Complex.Gamma (2 - s) / Complex.Gamma s *
        (1 + R L N₀ (2 - s)) := by ring
    _ = _ := by rw [key]; field_simp

end CMStrip

end

end RH
