-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd :: OAI.Bridge.WilsonPencil.ramanujan_of_metric
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_WilsonPencil_ramanujan_of_metric.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_PhotonRenorm_heckePoly_ne_zero', 'RH_WilsonPencil_det_metric'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_WilsonPencil_Pencil
import Theorems.Thm_RH_PhotonRenorm_heckePoly_ne_zero
import Theorems.Thm_RH_WilsonPencil_det_metric
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open Complex

namespace WilsonPencil
open PhotonRenorm

/-- **The QED metric's positivity is Ramanujan at 2**, so the site is zero-free on `Re s > ½`. -/
theorem _root_.P2MW.S_RH_WilsonPencil_ramanujan_of_metric.solution {l : ℝ} (h : 0 ≤ (M l).det) {s : ℂ} (hs : 1 / 2 < s.re) :
    heckePoly l 2 s ≠ 0 := by
  rw [det_metric] at h
  exact heckePoly_ne_zero (by norm_num) (by push_cast; linarith) hs

end WilsonPencil

end

end RH
