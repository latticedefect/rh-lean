-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.harmonic_golden_pair
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_harmonic_golden_pair
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- For $c\ge1$, $1/(c-\varphi^{-1}/2)=u+v\sqrt5$ and $1/(c+\varphi/2)=u-v\sqrt5$ with $u=(c+1/4)/D$, $v=1/(4D)$. -/
@[blueprint "thm:rh-goldendigamma-harmonic-golden-pair"]
theorem harmonic_golden_pair {c : ℝ} (hc : 1 ≤ c) :
    1 / (c - φ⁻¹ / 2) = (c + 1/4) / (c ^ 2 + c / 2 - 1 / 4) + (1 / (4 * (c ^ 2 + c / 2 - 1 / 4))) * √5 ∧
    1 / (c - (-(φ / 2))) = (c + 1/4) / (c ^ 2 + c / 2 - 1 / 4) - (1 / (4 * (c ^ 2 + c / 2 - 1 / 4))) * √5 := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_harmonic_golden_pair.solution

end

end RH.GoldenDigamma
