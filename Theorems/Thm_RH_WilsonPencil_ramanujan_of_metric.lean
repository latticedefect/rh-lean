-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.WilsonPencil.ramanujan_of_metric as RH.WilsonPencil.ramanujan_of_metric (proof cut at `:=`, `by sorry`); `@[blueprint "thm:wilsonpencil-ramanujan-of-metric"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WilsonPencil_ramanujan_of_metric
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace RH

noncomputable section
open Complex

namespace WilsonPencil
open PhotonRenorm

/-- **The QED metric's positivity is Ramanujan at 2**, so the site is zero-free on `Re s > ½`. -/
@[blueprint "thm:wilsonpencil-ramanujan-of-metric"]
theorem ramanujan_of_metric {l : ℝ} (h : 0 ≤ (M l).det) {s : ℂ} (hs : 1 / 2 < s.re) :
    heckePoly l 2 s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_WilsonPencil_ramanujan_of_metric.solution

end WilsonPencil

end

end RH
