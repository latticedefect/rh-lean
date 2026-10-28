-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd :: OAI.Bridge.LeeYangPrimes.site_eq_heckePoly
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_LeeYangPrimes_site_eq_heckePoly.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_LeeYangPrimes_Sites
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.Real.Sqrt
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
open Filter Topology Complex

namespace LeeYangPrimes
open PhotonRenorm

/-- **The site polynomial at `z_p = p^{½−s}` is the local Hecke polynomial.** -/
theorem _root_.P2MW.S_RH_LeeYangPrimes_site_eq_heckePoly.solution (a : ℝ) {p : ℕ} (hp : 0 < p) (s : ℂ) :
    1 - ((a / Real.sqrt p : ℝ) : ℂ) * fugacity p s + fugacity p s ^ 2 = heckePoly a p s := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsq : (((Real.sqrt p : ℝ)) : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast,
      Complex.ofReal_cpow hpr.le]
    norm_num
  have hz : fugacity p s = ((Real.sqrt p : ℝ) : ℂ) * (p : ℂ) ^ (-s) := by
    rw [fugacity, hsq, ← Complex.cpow_add _ _ hp0]
    ring_nf
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpr).ne'
  have hs2 : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpr.le]; norm_cast
  unfold heckePoly
  rw [hz]
  push_cast
  field_simp
  rw [hs2]
  ring

end LeeYangPrimes

end

end RH
