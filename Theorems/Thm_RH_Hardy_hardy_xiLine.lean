-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.hardy_xiLine
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_hardy_xiLine
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

open RH.Thesis.Polya in
/-- **Hardy's theorem (1914)**: `Ξ` has real zeros beyond every bound, i.e. `ξ(½ + it) = 0` for arbitrarily
large real `t`. -/
@[blueprint "thm:rh-hardy-hardy-xiline"]
theorem hardy_xiLine (T : ℝ) : ∃ t : ℝ, T < t ∧ xiLine (t : ℂ) = 0 := by p2m_exact_reverting @P2MW.S_RH_Hardy_hardy_xiLine.solution

end

end RH.Hardy
