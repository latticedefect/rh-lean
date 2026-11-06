-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.ESWeilDatum.es_relation
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_ESWeilDatum_es_relation
import Definitions.Def_RH_Tower_EsTower
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs

namespace RH.EsTower.ESWeilDatum

section
open scoped RealInnerProductSpace
variable {ℓ : ℕ} (D : ESWeilDatum ℓ)

/-- For an `ESWeilDatum ℓ` `D`, `D.Fr * D.Fr - D.T * D.Fr + (ℓ : Module.End ℂ D.V) = 0`, derived from `T = Fr + Ver` and `Ver * Fr = ℓ`. Proof path: ramanujan chain (hypothesis of pencil_of_eichler) — Eichler-Shimura: Fr+Ver=T, |eig Fr|=sqrt l gives real eigenvalues |a|<=2 sqrt l -/
@[blueprint "thm:rh-estower-esweildatum-es-relation"]
theorem es_relation : D.Fr * D.Fr - D.T * D.Fr + (ℓ : Module.End ℂ D.V) = 0 := by p2m_exact_reverting @P2MW.S_RH_EsTower_ESWeilDatum_es_relation.solution

end

end RH.EsTower.ESWeilDatum
