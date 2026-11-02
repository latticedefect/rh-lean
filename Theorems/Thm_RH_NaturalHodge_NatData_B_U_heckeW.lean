-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.NatData.B_U_heckeW
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodge_NatData_B_U_heckeW
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.NaturalHodge.NatData

section
open RH.Thesis MeasureTheory
variable {C : HodgeCore} (n : NatData C)
include n

/-- **The Hecke operator is Weil-self-adjoint on windows**: for photon-free windows `g, h` of level `x` whose Hecke images
are again windows of level `x`, `B (U (T_p g)) (U h) = B (U g) (U (T_p h))`. (So the prime translation
`g(w + log p) + g(w - log p)` is self-adjoint for the polarised Weil form: naturality forces this.) -/
@[blueprint "thm:rh-naturalhodge-natdata-b-u-heckew"]
theorem B_U_heckeW {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p.Prime) {g h : ℝ → ℝ} (hg : IsWindow x g)
    (hgM : poleMoment g = 0) (hh : IsWindow x h) (hhM : poleMoment h = 0)
    (hg' : IsWindow x (heckeW p g)) (hh' : IsWindow x (heckeW p h)) :
    C.B x (C.U x (heckeW p g)) (C.U x h) = C.B x (C.U x g) (C.U x (heckeW p h)) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodge_NatData_B_U_heckeW.solution

end

end RH.NaturalHodge.NatData
