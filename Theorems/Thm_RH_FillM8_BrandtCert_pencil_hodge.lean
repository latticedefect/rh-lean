-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.pencil_hodge
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_pencil_hodge
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- The pencil Hodge form built from a good certificate with a passing LDLᵀ certificate satisfies the Hodge index property with the constant photon. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — pencil Hodge form at the level, from a Ramanujan certificate. -/
@[blueprint "thm:rh-fillm8-brandtcert-pencil-hodge"]
theorem pencil_hodge [Nonempty (Fin n)] (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n)
    (hr : r.Good c) :
    HodgeHyp (pencilForm (c.toLevelData hq hq2 hg).m (2 * Real.sqrt 2) ((c.toLevelData hq hq2 hg).B 2))
      (fun _ => 1) := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_pencil_hodge.solution

end

end RH.FillM8.BrandtCert
