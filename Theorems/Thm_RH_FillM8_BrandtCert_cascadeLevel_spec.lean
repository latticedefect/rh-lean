-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.cascadeLevel_spec
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_cascadeLevel_spec
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- For a certificate `c` with `c.Good q`, `c.cascadeLevel` has `level = q`, `finrank V = ssCount q`, `0 < B H H`, and `HodgeHyp B H`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — a good certificate gives a cascade level at q: level q, dimension ssCount q, B H H > 0, and the Hodge hypothesis. -/
@[blueprint "thm:rh-fillm8-brandtcert-cascadelevel-spec"]
theorem cascadeLevel_spec (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) :
    (c.cascadeLevel hq hq2 hg).level = q ∧
    Module.finrank ℝ (c.cascadeLevel hq hq2 hg).V = ssCount q ∧
    0 < (c.cascadeLevel hq hq2 hg).B (c.cascadeLevel hq hq2 hg).H (c.cascadeLevel hq hq2 hg).H ∧
    HodgeHyp (c.cascadeLevel hq hq2 hg).B (c.cascadeLevel hq hq2 hg).H := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_cascadeLevel_spec.solution

end

end RH.FillM8.BrandtCert
