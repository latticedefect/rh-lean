-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.bundle
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_bundle
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- If `c.Good q`, `r.Good c`, `q` is prime and `q ≠ 2`, then `LevelBundle q` holds. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — a good certificate together with a Ramanujan certificate gives a LevelBundle at q. -/
@[blueprint "thm:rh-fillm8-brandtcert-bundle"]
theorem BrandtCert.bundle {n : ℕ} (c : BrandtCert n) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q)
    (r : RamCert n) (hr : r.Good c) : LevelBundle q := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_bundle.solution

end

end RH.FillM8
