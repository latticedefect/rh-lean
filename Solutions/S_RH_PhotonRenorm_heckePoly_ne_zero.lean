-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd :: OAI.Bridge.PhotonRenorm.heckePoly_ne_zero
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_PhotonRenorm_heckePoly_ne_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_PhotonRenorm_quad_ne_zero'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Theorems.Thm_RH_PhotonRenorm_quad_ne_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology

namespace PhotonRenorm

/-- **Ramanujan local factors are zero-free on `Re s > ½`.** -/
theorem _root_.P2MW.S_RH_PhotonRenorm_heckePoly_ne_zero.solution {a : ℝ} {p : ℕ} (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) {s : ℂ}
    (hs : 1 / 2 < s.re) : heckePoly a p s ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (zero_lt_one.trans hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  apply quad_ne_zero hp0 ha
  rw [Complex.norm_natCast_cpow_of_pos (zero_lt_one.trans hp), Complex.neg_re,
    ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  have : (p : ℝ) * (p : ℝ) ^ (-s.re * ((2 : ℕ) : ℝ)) = (p : ℝ) ^ (1 - 2 * s.re) := by
    rw [Real.rpow_sub hp0, Real.rpow_one]
    rw [show -s.re * ((2 : ℕ) : ℝ) = -(2 * s.re) by push_cast; ring, Real.rpow_neg hp0.le]
    rw [div_eq_mul_inv]
  rw [this]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)

end PhotonRenorm

end

end RH
