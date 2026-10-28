-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.PhotonRenorm.quad_ne_zero as RH.PhotonRenorm.quad_ne_zero (proof cut at `:=`, `by sorry`); `@[blueprint "thm:photonrenorm-quad-ne-zero"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRenorm_quad_ne_zero
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology

namespace PhotonRenorm

/-- A quadratic `1 − a T + p T²` with `a² ≤ 4p` has no root with `p |T|² < 1`. -/
@[blueprint "thm:photonrenorm-quad-ne-zero"]
theorem quad_ne_zero {a p : ℝ} (_hp : 0 < p) (ha : a ^ 2 ≤ 4 * p) {T : ℂ}
    (hT : p * ‖T‖ ^ 2 < 1) : 1 - (a : ℂ) * T + (p : ℂ) * T ^ 2 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_PhotonRenorm_quad_ne_zero.solution

end PhotonRenorm

end

end RH
