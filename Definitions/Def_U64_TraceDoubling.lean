-- GENERATED definitions from intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean@465cf2bf7 (whole file; commit 465cf2bf7, plans 2026-11-15/ym krein pencil: TraceDoubling) :: YangMills.TraceDoubling.p, YangMills.TraceDoubling.q, YangMills.TraceDoubling.Δ, YangMills.TraceDoubling.Positivity
-- (intake copy intake/raw/plans_2026-11-15/ym_krein_pencil/TraceDoubling.lean; laid out at the pin as module Plans.Nov15.TraceDoubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)

/-- The defect of doubling the time period. -/
def p (n w : ℕ) : ℝ := 2 * L n w - L (2 * n) w

end

end YangMills.TraceDoubling

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)

/-- The defect of doubling the spatial period. -/
def q (n w : ℕ) : ℝ := 2 * L n w - L n (2 * w)

end

end YangMills.TraceDoubling

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)

/-- The defect of doubling both periods. Contributions to `L` proportional to the area cancel. -/
def Δ (n w : ℕ) : ℝ := 4 * L n w - L (2 * n) (2 * w)

end

end YangMills.TraceDoubling

namespace YangMills.TraceDoubling

section
variable (L : ℕ → ℕ → ℝ)

/-- **The positivity input.** Both one-direction defects are nonnegative, and each squares when its own direction
is doubled. -/
structure Positivity : Prop where
  p_nonneg : ∀ n w, 0 ≤ p L n w
  q_nonneg : ∀ n w, 0 ≤ q L n w
  p_sq : ∀ n w, p L n w ≤ 1 / 4 → p L (2 * n) w ≤ 4 * p L n w ^ 2
  q_sq : ∀ n w, q L n w ≤ 1 / 4 → q L n (2 * w) ≤ 4 * q L n w ^ 2

end

end YangMills.TraceDoubling
