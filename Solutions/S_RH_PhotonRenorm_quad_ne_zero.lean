-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd :: OAI.Bridge.PhotonRenorm.quad_ne_zero
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_PhotonRenorm_quad_ne_zero.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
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

/-- A quadratic `1 − a T + p T²` with `a² ≤ 4p` has no root with `p |T|² < 1`. -/
theorem _root_.P2MW.S_RH_PhotonRenorm_quad_ne_zero.solution {a p : ℝ} (_hp : 0 < p) (ha : a ^ 2 ≤ 4 * p) {T : ℂ}
    (hT : p * ‖T‖ ^ 2 < 1) : 1 - (a : ℂ) * T + (p : ℂ) * T ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, pow_two, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.zero_im] at hre him
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hT
  set x := T.re
  set y := T.im
  have him' : y * (2 * p * x - a) = 0 := by linarith
  rcases mul_eq_zero.mp him' with hy | hx
  · rw [hy] at hre hT
    have h1 : a * x = 1 + p * x ^ 2 := by nlinarith
    have h2 : (a * x) ^ 2 ≤ 4 * p * x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg (1 - p * x ^ 2)]
  · have : a = 2 * p * x := by linarith
    subst this
    nlinarith

end PhotonRenorm

end

end RH
