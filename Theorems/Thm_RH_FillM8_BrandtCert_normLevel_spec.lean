-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.normLevel_spec
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_normLevel_spec
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open RH.WeilCS RH.CascadeBridge RH.EsTower
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- For `c.Good q`, `c.normLevel` has `level = q`, `primes = {2}`, `finrank V = ssCount q`, and satisfies `HodgeHyp B H`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the normalised level keeps its level, its Hecke prime set {2}, its dimension and the Hodge hypothesis. -/
@[blueprint "thm:rh-fillm8-brandtcert-normlevel-spec"]
theorem normLevel_spec (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) :
    (c.normLevel hq hq2 hg).level = q ∧ (c.normLevel hq hq2 hg).primes = {2} ∧
    Module.finrank ℝ (c.normLevel hq hq2 hg).V = ssCount q ∧
    HodgeHyp (c.normLevel hq hq2 hg).B (c.normLevel hq hq2 hg).H := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_normLevel_spec.solution

end

end RH.FillM8.BrandtCert
